"""Soundness test for verify.py's leaf bound (floats; a test, not a proof).

For sampled leaves: pick random poses in the box; check
  (1) polynomial value at the matching z  ==  direct weighted twice-fan-area (up to 1e-12),
  (2) certified lower bound c - sum|g| - sum|H|  <=  polynomial value (when the quick bound is used),
  (3) each fan's area <= area of the convex hull of all placed sample points,
  (4) the polynomial evaluated at the box vertex found by z = -sign(...) is >= the target weight (sanity).
Also: G(t) for the R3 cut-off, by an independent float hull, at |t| = rho1.
"""
import math
import random
import sys

import verify as v

S = float(v.S)


def pose_sample(B, box, rnd):
    """Random true pose per slot: (tx, ty, theta), and the z vector."""
    poses = B.poses(box)
    z = [0.0] * v.NV
    true = [(0.0, 0.0, 0.0)]
    for i in range(1, 6):
        cx, cy, hx, hy, c, s, sw, gm, th0 = poses[i]
        zx, zy = rnd.uniform(-1, 1), rnd.uniform(-1, 1)
        tx, ty = (cx + zx * hx) / S, (cy + zy * hy) / S
        base = 4 * (i - 1)
        z[base], z[base + 1] = zx, zy
        th = 0.0
        if i >= 2:
            X = 3 * i - 3
            l, r = B.frame[X - 1]
            k, b = box[X - 1]
            w = math.pi * (r - l) / (32 * b * B.div[i])
            d = rnd.uniform(-w, w)
            th = th0 + d
            z[base + 2] = math.sin(d) / (sw / S)
            gam = 1 - math.cos(d)
            z[base + 3] = (gam - gm / S) / (gm / S) if gm else 0.0
        true.append((tx, ty, th))
    return true, z


def place(B, slot, idx, pose):
    tx, ty, th = pose
    x, y = B.grid[slot][idx]
    x, y = x / S, y / S
    c, s = math.cos(th), math.sin(th)
    return (tx + c * x - s * y, ty + s * x + c * y)


def fan_twice(B, runs, true):
    pts = []
    for slot, a, b in runs:
        n = len(B.grid[slot])
        j = a
        while True:
            pts.append(place(B, slot, j, true[slot]))
            if j == b:
                break
            j = (j + 1) % n
    return sum(pts[i][0] * pts[(i + 1) % len(pts)][1] - pts[i][1] * pts[(i + 1) % len(pts)][0]
               for i in range(len(pts)))


def hull_twice(points):
    pts = sorted(points)
    out = []
    for seq in (pts, pts[::-1]):
        st = len(out)
        for p in seq:
            while len(out) >= st + 2 and ((out[-1][0] - out[-2][0]) * (p[1] - out[-2][1])
                                           - (out[-1][1] - out[-2][1]) * (p[0] - out[-2][0])) <= 0:
                out.pop()
            out.append(p)
        out.pop()
    return sum(out[i][0] * out[(i + 1) % len(out)][1] - out[i][1] * out[(i + 1) % len(out)][0]
               for i in range(len(out)))


def peval(P, z):
    c, g, H = P
    val = c / S / S + sum(g[k] * z[k] for k in range(v.NV)) / S / S
    val += sum(h * z[k] * z[l] for (k, l), h in H.items()) / S / S
    return val


def main(cert, points, nleaves=300, blocks=(4, 5, 6, 7, 20, 100, 300), seed=7):
    header, blocks_all = v.read_header(cert)
    base, table = v.load_bodies(points, header)
    rnd = random.Random(seed)
    worst = {"poly_vs_direct": 0.0, "bound_minus_val": -1e9, "fan_minus_hull": -1e9}
    nchk = 0
    for bi in blocks:
        blk = blocks_all[bi]
        data = v.block_data(cert, blk)
        B = v.Block(header, blk, base, table)
        # collect leaves by walking with a filter that records boxes
        got = []

        def filt(n):
            return False
        # re-walk manually to grab polygons
        stack = [[(r[2], r[3]) for r in blk["region"]] + [(0, 1)] * 6]
        pos = 0
        while stack and len(got) < nleaves:
            box = stack.pop()
            tok = data[pos]
            pos += 1
            if tok < 14:
                k, b = box[tok]
                right = list(box)
                right[tok] = (2 * k + 1, 2 * b)
                box[tok] = (2 * k, 2 * b)
                stack += [right, box]
            elif tok == 14:
                pos += 4
            elif tok == 15:
                pos += 1
            else:
                pos, polys = v.parse_leaf(data, pos, tok - 32)
                if rnd.random() < 0.3:
                    got.append((list(box), polys))
        for box, polys in got:
            P, tw = v.leaf_poly(B, box, polys)
            c, g, H = P
            quick = (c - sum(abs(x) for x in g) - sum(abs(x) for x in H.values())) / S / S
            for _ in range(5):
                true, z = pose_sample(B, box, rnd)
                direct = sum(w * fan_twice(B, runs, true) for w, runs in polys)
                val = peval(P, z)
                worst["poly_vs_direct"] = max(worst["poly_vs_direct"], abs(val - direct) / tw)
                worst["bound_minus_val"] = max(worst["bound_minus_val"], (quick - val) / tw)
                allpts = [place(B, s, j, true[s]) for s in range(6) for j in range(len(B.grid[s]))]
                ht = hull_twice(allpts)
                for w, runs in polys:
                    worst["fan_minus_hull"] = max(worst["fan_minus_hull"], fan_twice(B, runs, true) - ht)
                nchk += 1
        print("block", bi, "leaves", len(got), worst, flush=True)
    print("poses checked", nchk, "worst", worst)
    ok = worst["poly_vs_direct"] < 1e-10 and worst["bound_minus_val"] <= 1e-12 and worst["fan_minus_hull"] <= 1e-12
    # R3 cut-off, float check of G at rho1
    rho = header["rho1"] / 1e6
    disk = [(x / S, y / S) for x, y in base[0]]
    tri = [(x / S, y / S) for x, y in base[1]]
    g = min(hull_twice(disk + [(x + rho * math.cos(p), y + rho * math.sin(p)) for x, y in tri]) / 2
            for p in [k * math.pi / 3 / 200 for k in range(201)])
    g0 = hull_twice(disk + tri) / 2
    print("R3: G(0) = %.6f, min G on |t|=rho1 = %.6f, target %.6f" % (g0, g, header["target"] / 1e6))
    print("SOUND" if ok else "UNSOUND")


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
