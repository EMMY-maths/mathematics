"""Independent verifier for H8C-1 certificates (Lebesgue universal cover, lower bound).

Written from the mathematics; it does not import or copy the authors' verifiers. The certificate file and the
point lists (points.json, dumped from the authors' body builders) are treated as untrusted data.

THEOREM CHECKED. Let F = {D, R3, R5, R7} + the bodies of the certificate table. If every check passes, every
planar convex set containing a congruent copy (reflections allowed) of each body of F has area > target/10^6.
Each body has diameter <= 1, so this bounds Lebesgue's universal-cover constant.

BODIES.
  D  = disc of diameter 1 centred at 0.  R_n (n odd) = Reuleaux n-gon of width 1: intersection of the unit discs
  centred at its vertices v_k = r_n e(2k pi/n), r_n = 1/(2cos(pi/2n)). R_n is invariant under rotation by
  2pi/n and under the reflection y -> -y, and contains the disc of radius 1 - r_n about 0.
  Their integer sample points p (units 1/S, S = 2^64) need not lie in the true body; we check exactly that
  lam*p lies in it, lam = 1 - 2^-56, so every sample point is within EPS = 2^-56 of the true body.
  P/H bodies ARE conv(points): checked exactly to be mirror symmetric in x -> -x, strictly convex, of diameter
  <= 1, and to contain the disc of radius 0.46 about 0.

REDUCTION OF ISOMETRIES. Every body B has a reflection symmetry, so a reflected copy of B is a rotated copy.
  Translate/rotate so D is at 0 and R3 at angle 0 (R3 angle is mod 2pi/3). Rotating everything by 2pi/3 keeps
  R3 and D and moves the R5 angle by 2pi/3; with its own period 2pi/5 the R5 angle is fixed mod 2pi/15 (gcd).
  The reflection y -> -y maps R_n at angle a to R_n at angle -a and a P/H body (mirror x->-x) at angle a to
  angle pi - a; so the R5 angle can be put in [0, pi/15]. All other angles run over one period:
  2pi/n for R_n, 2pi for P/H. Translations: R3 square |t|_inf <= L1, R5 <= 0.15, R7 <= 0.10, table body lim/100;
  outside these the cut-offs below apply.

CUT-OFFS. (K1) If B contains the disc of radius s <= 1/2 about its origin, conv(D u (t+B)) contains the
  stadium of the two radius-s discs: area >= pi s^2 + 2 s|t|. (K2, R3) G(t) = area conv(D u (t+R3)) is convex in
  t and invariant under the 6 symmetries of R3 fixing D, so G(0) <= G(t) and G is nondecreasing on rays; it is
  enough to bound G on |t| = rho1, for angles in [0, pi/3]. For t on the circle and a grid point t',
  conv(D u (t'+R3)) is inside conv(D u (t+R3)) + [0, t'-t], so G(t) >= G(t') - |t'-t| diam, diam <= 1.15.

LEAVES (fan lemma). If V_0..V_{m-1} have positive consecutive brackets [V_r, V_{r+1}] and wind once about 0,
  any convex K containing 0 and the V_r has area >= (1/2) sum of brackets. The polygon's vertices are placed
  sample points, within EPS of the placed true bodies, so K = hull(true bodies) + EPS*disc works and
  area(hull) >= fan - 5 EPS - pi EPS^2 (perimeter <= pi*diam, diam < 0.5+0.29+0.54 < 1.4). Over a box, write
  R(th0+d) q = q' - gam q' + s J q', q' = R(th0) q, s = sin d in [-w, w], gam = 1 - cos d in [0, w^2/2], and
  treat s, gam as independent variables (a relaxation). Twice the fan area is then a polynomial of degree 2
  with no squared variable in (dx_i, dy_i, s_i, gam_i): affine in each variable, so its minimum over the box is
  at a vertex. We bound that minimum by sign branching. Several fans with weights: the hull area is at least
  their weighted mean, so the weighted sum of polynomials is bounded jointly.
  Internal brackets of a run: [t+Rp, t+Rq] >= [p,q] - |t||q-p| > 0 when the body's edge lines are farther than
  max|t| from its origin (checked per body and slot). Join brackets: proved > 0 on the box with the same
  polynomial bound. Winding: constant on the box (all brackets positive), computed at the box centre.

ROUNDING. Vectors are integers in units 1/S. cos/sin of box centres come from mpmath interval arithmetic
  (error < 1 unit); translation centres, rotated points and the scaled direction vectors are floored (< 1 unit
  each, at most 4 units per vector component). A bracket of two computed vectors (norm < 0.9 S) then differs from
  the exact one by < 2*0.9*S*8 + 64 < 16 S units of 1/S^2; a fan has at most 64 joins * 25 bracket terms plus
  64 runs * 9 terms < 2200 terms, so the polynomial coefficients carry total error < 2200*16 S < 2^16 S <= 2^-48
  S^2. RESERVE = 2^-45 S^2 per fan covers this plus 2(5 EPS + pi EPS^2) < 2^-52 S^2.
"""
import hashlib
import json
import lzma
import math
import os
import random
import struct
import sys
import time
from fractions import Fraction as Fr
from math import isqrt

import mpmath
from mpmath import iv

iv.prec = 160
mpmath.mp.prec = 160

S = 1 << 64
S2 = S * S
RESERVE = S2 >> 45          # per fan, units 1/S^2 (twice-area units)
JRES = S2 >> 45             # margin for join brackets
LAM_NUM, LAM_DEN = (1 << 56) - 1, 1 << 56     # lam = 1 - 2^-56
PI_UP = Fr(355, 113)        # > pi
PI_LO = Fr(314159, 100000)  # < pi
BASE_LIM = (None, 7, 15, 10)   # hundredths, slots 1..3
BASE_DIV = (None, None, 30, 7)
BASE_N = (0, 3, 5, 7)

# ------------------------------------------------------------------------------------------------ helpers


class Reject(Exception):
    pass


def need(ok, what):
    if not ok:
        raise Reject(what)


def cross(a, b):
    return a[0] * b[1] - a[1] * b[0]


def ivfloor(x):
    """Floor of an interval that is narrow: must not straddle an integer boundary too widely."""
    lo = int(mpmath.floor(mpmath.mpf(x.a)))
    hi = int(mpmath.floor(mpmath.mpf(x.b)))
    need(hi - lo <= 1, "interval too wide")
    return lo


def r_n_iv(n):
    return 1 / (2 * iv.cos(iv.pi / (2 * n)))


# ------------------------------------------------------------------------------------------------ bodies


def check_true_disc(pts):
    """lam*p inside the closed disc of radius 1/2, exactly."""
    for x, y in pts:
        need(4 * LAM_NUM ** 2 * (x * x + y * y) <= LAM_DEN ** 2 * S2, "disc point outside D")


def check_true_reuleaux(pts, n):
    """lam*p inside R_n = intersection of unit discs at v_k, interval arithmetic."""
    r = r_n_iv(n)
    verts = [(r * iv.cos(2 * k * iv.pi / n) * S, r * iv.sin(2 * k * iv.pi / n) * S) for k in range(n)]
    lam = iv.mpf(LAM_NUM) / LAM_DEN
    for x, y in pts:
        px, py = lam * x, lam * y
        for vx, vy in verts:
            d2 = (px - vx) ** 2 + (py - vy) ** 2
            need(mpmath.mpf(d2.b) <= S2, "sample point of R%d not within EPS of the true body" % n)


def edge_clearance_ok(pts, h_num, h_den):
    """All consecutive brackets > 0, one turn, and every edge line at distance > h from the origin."""
    m = len(pts)
    turns = 0
    for j in range(m):
        p, q = pts[j], pts[(j + 1) % m]
        c = cross(p, q)
        if c <= 0:
            return False
        dx, dy = q[0] - p[0], q[1] - p[1]
        if c * c * h_den * h_den <= h_num * h_num * S2 * (dx * dx + dy * dy):
            return False
        turns += p[1] < 0 <= q[1]
    return turns == 1


def check_polygon_body(pts):
    """P/H body = conv(pts): mirror symmetric, strictly convex CCW, diameter <= 1, contains disc r = 0.46."""
    m = len(pts)
    need(m <= 1536 and m >= 6, "bad size")
    pts = [tuple(p) for p in pts]
    need(set((-x, y) for x, y in pts) == set(pts) and len(set(pts)) == m, "not mirror symmetric")
    for j in range(m):
        a, b, c = pts[j], pts[(j + 1) % m], pts[(j + 2) % m]
        need((b[0] - a[0]) * (c[1] - b[1]) - (b[1] - a[1]) * (c[0] - b[0]) > 0, "not strictly convex")
    need(edge_clearance_ok(pts, 46, 100), "disc 0.46 not inside")   # origin inside + edge lines >= 0.46
    for i in range(m):
        x, y = pts[i]
        for j in range(i + 1, m):
            u, v = pts[j]
            need((x - u) ** 2 + (y - v) ** 2 <= S2, "diameter > 1")


def inradius_lower(n):
    """Rational s <= 1 - r_n (true inradius of R_n), in thousandths, rounded down."""
    s = 1 - r_n_iv(n)
    return Fr(int(mpmath.floor(mpmath.mpf(s.a) * 1000)), 1000)


def stadium_ok(s, L, target):
    return PI_LO * s * s + 2 * s * L > Fr(target, 10 ** 6)


def load_bodies(points_file, header):
    d = json.load(open(points_file))
    base = [[tuple(p) for p in g] for g in d["base"]]
    need([len(g) for g in base] == [1536, 192, 320, 448], "base point counts")
    check_true_disc(base[0])
    for i in (1, 2, 3):
        check_true_reuleaux(base[i], BASE_N[i])
    need(len(d["bodies"]) == len(header["bodies"]), "body table length")
    table = []
    for ent, spec in zip(d["bodies"], header["bodies"]):
        need(ent["spec"] == spec, "points.json does not match header")
        pts = [tuple(p) for p in ent["pts"]]
        fam, div, lim = spec["fam"], spec["div"], spec["lim"]
        if fam == "R":
            n = spec["n"]
            need(n % 2 == 1 and n >= 3 and div == n, "R body")
            check_true_reuleaux(pts, n)
            s = inradius_lower(n)
        else:
            need(div == 1, "P/H div must be 1 (full period)")
            check_polygon_body(pts)
            s = Fr(46, 100)
        need(1 <= lim <= 20, "lim range")
        table.append({"pts": pts, "div": div, "lim": lim, "s": s, "label": ent["label"]})
    return base, table


def body_cutoffs(base, table, header):
    target = header["target"]
    for i in (2, 3):
        need(stadium_ok(inradius_lower(BASE_N[i]), Fr(BASE_LIM[i], 100), target), "stadium cut-off R%d" % BASE_N[i])
    for b in table:
        need(stadium_ok(b["s"], Fr(b["lim"], 100), target), "stadium cut-off " + b["label"])


def clearance_checks(base, table, L1):
    """Internal run brackets positive: edge lines of each body's sample polygon farther than max|t| in its slot.
    |t| <= sqrt(2) * (square half side); sqrt(2) < 1.4143."""
    need(edge_clearance_ok(base[0], 1, 3), "D clearance")     # D is fixed at 0, any positive clearance works
    for i, L in ((1, L1), (2, Fr(15, 100)), (3, Fr(10, 100))):
        h = Fr(14143, 10000) * L
        need(edge_clearance_ok(base[i], h.numerator, h.denominator), "clearance R%d" % BASE_N[i])
    for b in table:
        h = Fr(14143, 10000) * Fr(b["lim"], 100)
        need(edge_clearance_ok(b["pts"], h.numerator, h.denominator), "clearance " + b["label"])


# ------------------------------------------------------------------------------------------------ R3 cut-off

def hull(points):
    pts = sorted(set(points))
    out = []
    for seq in (pts, pts[::-1]):
        start = len(out)
        for p in seq:
            while len(out) >= start + 2 and cross((out[-1][0] - out[-2][0], out[-1][1] - out[-2][1]),
                                                  (p[0] - out[-2][0], p[1] - out[-2][1])) <= 0:
                out.pop()
            out.append(p)
        out.pop()
    return out


def r3_cutoff(base, rho1, L1, target, ndir=4096):
    """G(t) > target for all |t| = rho1 (hence all |t| >= rho1)."""
    need(Fr(rho1, 10 ** 6) <= L1, "rho1 > L1")
    need(Fr(rho1, 10 ** 6) <= Fr(726, 10000), "diam bound 1.15 = 0.5 + rho1 + 1/sqrt(3) needs rho1 <= 0.0726")
    rho = Fr(rho1, 10 ** 6)
    disk, tri = base[0], base[1]
    dphi = iv.pi / (3 * ndir)
    # |t - t'| <= rho*dphi/2 (arc) + 2/S (rounding of t'); loss = 1.15 * that, in twice-area units
    gap = iv.mpf(rho.numerator) / rho.denominator * dphi / 2 + iv.mpf(2) / S
    loss2 = 2 * 1.15 * gap
    eps = iv.mpf(2) ** -56
    corr2 = 2 * (4 * eps + iv.pi * eps * eps)
    worst = None
    for k in range(ndir + 1):
        phi = k * dphi
        tx = ivfloor(iv.cos(phi) * rho.numerator * S / rho.denominator)
        ty = ivfloor(iv.sin(phi) * rho.numerator * S / rho.denominator)
        poly = hull(disk + [(x + tx, y + ty) for x, y in tri])
        twice = sum(cross(poly[j], poly[(j + 1) % len(poly)]) for j in range(len(poly)))
        val = iv.mpf(twice) / S2 - loss2 - corr2 - iv.mpf(2 * target) / 10 ** 6
        need(mpmath.mpf(val.a) > 0, "R3 cut-off fails in direction %d" % k)
        worst = mpmath.mpf(val.a) if worst is None else min(worst, mpmath.mpf(val.a))
    return float(worst) / 2


# ------------------------------------------------------------------------------------------------ certificate


def read_header(path):
    with open(path, "rb") as f:
        need(f.read(8) == b"H8CERT1\n", "magic")
        H, = struct.unpack("<I", f.read(4))
        header = json.loads(f.read(H))
        N = header["blocks"]
        table = f.read(76 * N)
        start = 12 + H + 76 * N
    blocks = []
    off = start
    for i in range(N):
        e = table[76 * i: 76 * i + 76]
        c4, c5 = struct.unpack_from("<HH", e, 0)
        reg = []
        for j in range(8):
            l, r, ex, k = struct.unpack_from("<bbBI", e, 4 + 7 * j)
            need(0 <= ex <= 31 and 0 <= k < (1 << ex) and l < r, "region entry")
            reg.append((l, r, k, 1 << ex))
        zlen, rlen = struct.unpack_from("<QQ", e, 60)
        blocks.append({"c4": c4, "c5": c5, "region": reg, "off": off, "zlen": zlen, "rlen": rlen})
        off += zlen
    size = os.path.getsize(path)
    need(off + 8 == size, "file length")
    with open(path, "rb") as f:
        f.seek(off)
        need(f.read(8) == b"H8CFIN1\n", "end mark")
    return header, blocks


def uint(l, r, k, b):
    """Exact u-interval of a coordinate."""
    return Fr(l * b + (r - l) * k, 32 * b), Fr(l * b + (r - l) * (k + 1), 32 * b)


def check_roots(header, blocks):
    """Root regions lie in the base domain, are pairwise interior-disjoint, and their volumes add up to the domain
    volume; closed boxes then cover the closed domain (the uncovered part would be open and of measure 0)."""
    ext = Fr(header["ext1"], 8192)
    dom = [(-ext, 1 + ext)] * 2 + [(Fr(0), Fr(1))] * 6
    R = header["roots"]
    need(1 <= R <= len(blocks), "roots")
    for b in blocks:
        need(b["c4"] != b["c5"] and b["c4"] < len(header["bodies"]) and b["c5"] < len(header["bodies"]), "pair")
        for (lo, hi), reg in zip(dom, b["region"]):
            a, c = uint(*reg)
            need(lo <= a and c <= hi, "block region outside domain")
    boxes = [[uint(*reg) for reg in blocks[i]["region"]] for i in range(R)]
    vol = Fr(0)
    for bx in boxes:
        v = Fr(1)
        for a, c in bx:
            v *= c - a
        vol += v
    dv = Fr(1)
    for a, c in dom:
        dv *= c - a
    need(vol == dv, "root volumes do not add up to the domain")
    for i in range(R):
        for j in range(i):
            need(any(min(p[1], q[1]) <= max(p[0], q[0]) for p, q in zip(boxes[i], boxes[j])), "roots overlap")


class Block:
    """Per-block geometry: slots 0..5 = D, R3, R5, R7, body c4, body c5."""

    def __init__(self, header, blk, base, table):
        b4, b5 = table[blk["c4"]], table[blk["c5"]]
        self.grid = [base[0], base[1], base[2], base[3], b4["pts"], b5["pts"]]
        self.lim = [None, BASE_LIM[1], BASE_LIM[2], BASE_LIM[3], b4["lim"], b5["lim"]]
        self.div = [None, None, BASE_DIV[2], BASE_DIV[3], b4["div"], b5["div"]]
        self.frame = [(r[0], r[1]) for r in blk["region"]] + [(0, 32)] * 6
        self.prefix = []
        for g in self.grid:
            p = [0]
            for j in range(len(g)):
                p.append(p[-1] + cross(g[j], g[(j + 1) % len(g)]))
            self.prefix.append(p)
        self.target = header["target"]
        self.rho1 = header["rho1"]
        self.cache = {}

    def trans(self, coord, lim, k, b):
        """Centre (floor, units 1/S) and half width (ceil) of a translation coordinate."""
        l, r = self.frame[coord]
        num = lim * (2 * l * b + (r - l) * (2 * k + 1) - 32 * b) * S
        den = 3200 * b
        hw = -((-lim * (r - l) * S) // (3200 * b))
        return num // den, hw

    def angle(self, coord, div, k, b):
        key = (coord, div, k, b)
        v = self.cache.get(key)
        if v is None:
            l, r = self.frame[coord]
            # theta0 = 2 pi u_c / div, u_c = (2 l b + (r-l)(2k+1)) / (64 b)
            th = iv.pi * (2 * l * b + (r - l) * (2 * k + 1)) / (32 * b * div)
            c, s = ivfloor(iv.cos(th) * S), ivfloor(iv.sin(th) * S)
            w = Fr(r - l, 32 * b * div) * PI_UP * S
            w = -((-w.numerator) // w.denominator)
            sw = min(w, S)
            g = -((-w * w) // (2 * S))
            gm = -((-g) // 2)          # gam' in [-gm, gm] about gm (covers [0, g])
            v = (c, s, sw, gm, float(th.mid))
            self.cache[key] = v
        return v

    def poses(self, box):
        """Per slot: (cx, cy, hx, hy, cos0, sin0, sw, gm, theta_float)."""
        out = [(0, 0, 0, 0, S, 0, 0, 0, 0.0)]
        for i in range(1, 6):
            X = 3 * i - 3
            lim = self.lim[i]
            cx, hx = self.trans(X, lim, *box[X])
            cy, hy = self.trans(X + 1, lim, *box[X + 1])
            if i >= 2:
                c, s, sw, gm, th = self.angle(X - 1, self.div[i], *box[X - 1])
            else:
                c, s, sw, gm, th = S, 0, 0, 0, 0.0
            out.append((cx, cy, hx, hy, c, s, sw, gm, th))
        return out


NV = 20   # 4 variables per slot 1..5: dx, dy, s, gam'


def vertex(pose, slot, q):
    """A (centre vertex) and list of (var, U) with V = A + sum z_var U_var, z in [-1, 1]."""
    cx, cy, hx, hy, c, s, sw, gm, _ = pose
    qx = (c * q[0] - s * q[1]) // S
    qy = (s * q[0] + c * q[1]) // S
    if slot == 0:
        return (q[0], q[1]), ()
    us = []
    base = 4 * (slot - 1)
    us.append((base, (hx, 0)))
    us.append((base + 1, (0, hy)))
    if slot >= 2:
        us.append((base + 2, ((-sw * qy) // S, (sw * qx) // S)))
        gx, gy = (gm * qx) // S, (gm * qy) // S
        us.append((base + 3, (-gx, -gy)))
        A = (cx + qx - gx, cy + qy - gy)
    else:
        A = (cx + qx, cy + qy)
    return A, us


def add_bracket(P, A, Ua, B, Ub, wt):
    """P += wt * [A + sum z U, B + sum z U'] (different bodies or constant vectors)."""
    P[0] += wt * cross(A, B)
    g, H = P[1], P[2]
    for k, u in Ua:
        g[k] += wt * cross(u, B)
    for l, u in Ub:
        g[l] += wt * cross(A, u)
    for k, u in Ua:
        for l, v in Ub:
            key = (k, l) if k < l else (l, k)
            H[key] = H.get(key, 0) + wt * cross(u, v)


def chord(P, pose, slot, a_idx, b_idx, q_a, q_b, wt, internal):
    """Brackets from point a to point b of the same body: rotation-invariant part + [t, R(q_b - q_a)].
    internal=True: the rotation-invariant part is the prefix sum (all edges); else the single bracket [q_a, q_b]."""
    d = (q_b[0] - q_a[0], q_b[1] - q_a[1])
    if slot == 0:
        return
    cx, cy, hx, hy, c, s, sw, gm, _ = pose
    dx = (c * d[0] - s * d[1]) // S
    dy = (s * d[0] + c * d[1]) // S
    base = 4 * (slot - 1)
    # R d = (1 - gm) d' + z_s sw J d' - z_g gm d'
    Dv = (dx - (gm * dx) // S, dy - (gm * dy) // S) if slot >= 2 else (dx, dy)
    Ud = []
    if slot >= 2:
        Ud.append((base + 2, ((-sw * dy) // S, (sw * dx) // S)))
        Ud.append((base + 3, (-(gm * dx) // S, -(gm * dy) // S)))
    T = (cx, cy)
    Ut = [(base, (hx, 0)), (base + 1, (0, hy))]
    # [T + Ut, Dv + Ud]: products only between translation vars and angle vars (distinct variables)
    P[0] += wt * cross(T, Dv)
    g, H = P[1], P[2]
    for k, u in Ut:
        g[k] += wt * cross(u, Dv)
    for l, u in Ud:
        g[l] += wt * cross(T, u)
    for k, u in Ut:
        for l, v in Ud:
            H[(k, l)] = H.get((k, l), 0) + wt * cross(u, v)


def poly_min_positive(c, g, H, budget=20000):
    """True if c + sum g_k z_k + sum H_kl z_k z_l > 0 for all z in [-1,1]^n (no squared terms).
    Returns True (proved), False (a vertex with value <= 0 found: relaxed bound fails), None (budget hit)."""
    g = dict((k, v) for k, v in enumerate(g) if v) if isinstance(g, list) else dict(g)
    H = dict((k, v) for k, v in H.items() if v)
    adj = {}
    for (k, l), v in H.items():
        adj.setdefault(k, {})[l] = v
        adj.setdefault(l, {})[k] = v
    vars_ = set(g) | set(adj)
    count = [0]

    def rec(c, g, adj, vars_):
        count[0] += 1
        if count[0] > budget:
            return None
        sg = sum(abs(g.get(k, 0)) for k in vars_)
        sh = sum(abs(v) for k in vars_ for l, v in adj.get(k, {}).items() if l in vars_ and k < l)
        if c - sg - sh > 0:
            return True
        if not vars_:
            return False
        # a cheap vertex: z = -sign(g)
        k = max(vars_, key=lambda k: abs(g.get(k, 0)) + sum(abs(v) for l, v in adj.get(k, {}).items() if l in vars_))
        rest = vars_ - {k}
        res = True
        order = (-1, 1) if g.get(k, 0) >= 0 else (1, -1)
        for sgn in order:
            g2 = dict(g)
            c2 = c + sgn * g2.pop(k, 0)
            for l, v in adj.get(k, {}).items():
                if l in rest:
                    g2[l] = g2.get(l, 0) + sgn * v
            r = rec(c2, g2, adj, rest)
            if r is not True:
                return r
        return res

    return rec(c, g, adj, vars_)


def parse_leaf(data, pos, n):
    polys = []
    for _ in range(n):
        k = data[pos]
        pos += 1
        need(2 <= k <= 64, "run count")
        w = 1
        if n > 1:
            w, = struct.unpack_from("<I", data, pos)
            pos += 4
        need(w > 0, "weight")
        runs = []
        for _ in range(k):
            code, end = struct.unpack_from("<HH", data, pos)
            pos += 4
            runs.append((code >> 11, code & 2047, end))
        polys.append((w, runs))
    return pos, polys


def skip_leaf(data, pos, n):
    for _ in range(n):
        k = data[pos]
        pos += 1 + (4 if n > 1 else 0) + 4 * k
    return pos


def leaf_poly(B, box, polys):
    """Build the weighted polynomial and check joins/winding. Returns (c, g, H, total_weight) or raises."""
    poses = B.poses(box)
    vcache = {}

    def vx(slot, idx):
        key = (slot, idx)
        v = vcache.get(key)
        if v is None:
            v = vertex(poses[slot], slot, B.grid[slot][idx])
            vcache[key] = v
        return v

    P = [0, [0] * NV, {}]
    tw = 0
    for w, runs in polys:
        tw += w
        m = len(runs)
        for slot, a, b in runs:
            need(slot <= 5 and a < len(B.grid[slot]) and b < len(B.grid[slot]), "run index")
        angle_total = 0.0
        for r in range(m):
            slot, a, b = runs[r]
            g = B.grid[slot]
            pf = B.prefix[slot]
            inner = pf[b] - pf[a] if b >= a else pf[-1] - pf[a] + pf[b]
            P[0] += w * inner
            chord(P, poses[slot], slot, a, b, g[a], g[b], w, True)
            # join: from (slot, b) to next run start
            s2, a2, _ = runs[(r + 1) % m]
            A1, U1 = vx(slot, b)
            A2, U2 = vx(s2, a2)
            J = [0, [0] * NV, {}]
            if s2 == slot:
                J[0] += cross(g[b], B.grid[s2][a2])
                chord(J, poses[slot], slot, b, a2, g[b], B.grid[s2][a2], 1, False)
            else:
                add_bracket(J, A1, U1, A2, U2, 1)
            if J[0] - JRES - sum(map(abs, J[1])) - sum(map(abs, J[2].values())) <= 0:
                need(poly_min_positive(J[0] - JRES, J[1], J[2]) is True, "join bracket not proved positive")
            P[0] += w * J[0]
            for k in range(NV):
                P[1][k] += w * J[1][k]
            for key, v in J[2].items():
                P[2][key] = P[2].get(key, 0) + w * v
            # winding at the box centre (floats; exact winding is an integer, errors ~1e-15)
            va = A1
            vb = A2
            angle_total += math.atan2(float(cross(va, vb)), float(va[0] * vb[0] + va[1] * vb[1]))
            if a != b:
                p0, p1 = vx(slot, a)[0], vx(slot, b)[0]
                span = (math.atan2(p1[1], p1[0]) - math.atan2(p0[1], p0[0])) % (2 * math.pi)
                need(1e-9 < span < 2 * math.pi - 1e-9, "run span ambiguous")
                angle_total += span
        wind = angle_total / (2 * math.pi)
        need(abs(wind - 1) < 0.25, "fan does not wind once")
    return P, tw


def check_leaf(B, box, polys, depth=0, maxdepth=6, stats=None):
    """Prove weighted fan bound > target on box; bisect the box if the relaxed bound does not decide."""
    P, tw = leaf_poly(B, box, polys)
    c = P[0] - tw * (RESERVE + (2 * B.target * S2 + 999999) // 10 ** 6)
    ok = poly_min_positive(c, P[1], P[2])
    if ok is True:
        return True
    if depth >= maxdepth:
        return ok
    if stats is not None:
        stats["split"] = stats.get("split", 0) + 1
    # bisect the coordinate with the largest linear influence
    j = max(range(14), key=lambda j: box_width_weight(B, box, j))
    k, b = box[j]
    lo, hi = list(box), list(box)
    lo[j], hi[j] = (2 * k, 2 * b), (2 * k + 1, 2 * b)
    for sub in (lo, hi):
        r = check_leaf(B, sub, polys, depth + 1, maxdepth, stats)
        if r is not True:
            return r
    return True


def box_width_weight(B, box, j):
    k, b = box[j]
    l, r = B.frame[j]
    width = (r - l) / (32.0 * b)
    if j % 3 == 2:
        return width * 2 * math.pi / B.div[(j + 4) // 3] * 0.55
    slot = j // 3 + 1
    return width * 2 * B.lim[slot] / 100.0


def cut_ok(B, box, slot):
    """Translation rectangle of the slot in the box avoids the open disc of radius rho."""
    X = 3 * slot - 3
    lim = BASE_LIM[1] if slot == 1 else B.lim[slot]
    rho = Fr(B.rho1, 10 ** 6) if slot == 1 else Fr(B.lim[slot], 100)
    m2 = 0
    for j in (X, X + 1):
        l, r = B.frame[j]
        k, b = box[j]
        u0, u1 = uint(l, r, k, b)
        t0, t1 = lim * (2 * u0 - 1) / 100, lim * (2 * u1 - 1) / 100
        m = 0 if t0 <= 0 <= t1 else min(abs(t0), abs(t1))
        m2 += m * m
    return m2 >= rho * rho


def walk_block(index, header, blk, blocks, data, B, leaf_filter=None, stats=None, fault=None, emit=None):
    """Traverse the tree: structure checks always; polygon leaves checked when leaf_filter(leaf_no) is true."""
    N = len(blocks)
    stack = [[(r[2], r[3]) for r in blk["region"]] + [(0, 1)] * 6]
    pos = 0
    leaf_no = 0
    st = stats if stats is not None else {}
    while stack:
        box = stack.pop()
        tok = data[pos]
        pos += 1
        if tok < 14:
            k, b = box[tok]
            need(b < (1 << 32), "split too deep")
            right = list(box)
            right[tok] = (2 * k + 1, 2 * b)
            box[tok] = (2 * k, 2 * b)
            stack.append(right)
            stack.append(box)
        elif tok == 14:
            j, = struct.unpack_from("<I", data, pos)
            pos += 4
            need(index < j < N, "link index")
            for coord in range(8):
                l, r = B.frame[coord]
                a, c = uint(l, r, *box[coord])
                dl, dr, dk, db = blocks[j]["region"][coord]
                a2, c2 = uint(dl, dr, dk, db)
                need(a2 <= a and c <= c2, "link box not inside destination region (block %d -> %d)" % (index, j))
            st["links"] = st.get("links", 0) + 1
        elif tok == 15:
            slot = data[pos]
            pos += 1
            need(1 <= slot <= 5, "cut-off slot")
            need(cut_ok(B, box, slot), "cut-off leaf fails")
            st["cuts"] = st.get("cuts", 0) + 1
        elif 33 <= tok <= 96:
            n = tok - 32
            start = pos
            leaf_no += 1
            if emit is not None:
                pos = skip_leaf(data, pos, n)
                emit(leaf_no, start, box, n, data[start:pos])
                continue
            pos, polys = parse_leaf(data, pos, n)
            if fault is not None and fault[0] == "witness" and leaf_no == fault[1]:
                # corrupt: replace each run by a single point (degenerate fan, area ~ far below target)
                polys = [(w, [(s, a, a) for s, a, _ in runs]) for w, runs in polys]
            if fault is not None and fault[0] == "target" and leaf_no == fault[1]:
                B.target, saved = fault[2], B.target
            if leaf_filter is None or leaf_filter(leaf_no):
                try:
                    r = check_leaf(B, box, polys, stats=st)
                except Reject as e:
                    r = str(e)
                if fault is not None and fault[0] == "target" and leaf_no == fault[1]:
                    B.target = saved
                if r is not True:
                    raise Reject("leaf not proved: block %d leaf %d offset %d box %s (%s)" % (index, leaf_no, start, box, r))
                st["checked"] = st.get("checked", 0) + 1
            elif fault is not None and fault[0] == "target" and leaf_no == fault[1]:
                B.target = saved
        else:
            raise Reject("bad token %d" % tok)
    need(pos == len(data), "tree not consumed exactly")
    st["leaves"] = st.get("leaves", 0) + leaf_no
    return st


def block_data(path, blk):
    with open(path, "rb") as f:
        f.seek(blk["off"])
        raw = f.read(blk["zlen"])
    data = lzma.decompress(raw, format=lzma.FORMAT_XZ)
    need(len(data) == blk["rlen"], "rlen")
    return data


# ------------------------------------------------------------------------------------------------ driver

CTX = {}


def init_worker(path, points, test_target=0):
    header, blocks = read_header(path)
    if test_target:
        header["target"] = test_target  # planted fault for testing the pool path only
    base, table = load_bodies(points, header) if "bodies" not in CTX else (CTX["base"], CTX["table"])
    CTX.update(path=path, header=header, blocks=blocks, base=base, table=table)


def run_block(args):
    index, mode, frac, seed = args
    header, blocks = CTX["header"], CTX["blocks"]
    blk = blocks[index]
    t0 = time.time()
    try:
        data = block_data(CTX["path"], blk)
        B = Block(header, blk, CTX["base"], CTX["table"])
        if mode == "full":
            filt = None
        elif mode == "struct":
            filt = lambda n: False
        else:
            rnd = random.Random(seed * 1000003 + index)
            filt = lambda n: rnd.random() < frac
        st = walk_block(index, header, blk, blocks, data, B, filt)
        return index, "ok", st, time.time() - t0
    except Reject as e:
        return index, "REJECT", str(e), time.time() - t0


WB = {}


def check_batch(job):
    """Worker: check a batch of raw polygon leaves of one block."""
    index, items = job
    B = WB.get(index)
    if B is None:
        WB.clear()
        B = Block(CTX["header"], CTX["blocks"][index], CTX["base"], CTX["table"])
        WB[index] = B
    bad = []
    st = {}
    for leaf_no, start, box, n, raw in items:
        try:
            _, polys = parse_leaf(raw, 0, n)
            r = check_leaf(B, box, polys, stats=st)
        except Reject as e:
            r = str(e)
        if r is not True:
            bad.append("block %d leaf %d offset %d box %s (%s)" % (index, leaf_no, start, box, r))
    return index, len(items), bad, st


def full_run(a, header, blocks, todo, logf):
    from multiprocessing import Pool
    t0 = time.time()
    pend = []
    done_leaves = [0]
    bad = []
    tot = {}
    per_block_left = {}
    failed = set()
    with Pool(a.procs, initializer=init_worker, initargs=(a.cert, a.points, a.test_target)) as pool:
        def drain(limit):
            while len(pend) > limit:
                r = pend.pop(0).get()
                index, cnt, b, st = r
                done_leaves[0] += cnt
                bad.extend(b)
                for k, val in st.items():
                    tot[k] = tot.get(k, 0) + val
                per_block_left[index] -= 1
                if b:
                    failed.add(index)
                if per_block_left[index] == 0 and logf and index not in failed:  # never mark a failed block done
                    logf.write("%d ok leafcheck\n" % index)
                    logf.flush()
                for line in b:
                    print("FAIL", line, flush=True)
        for index in todo:
            blk = blocks[index]
            data = block_data(a.cert, blk)
            B = Block(header, blk, CTX_BASE[0], CTX_BASE[1])
            batch = []
            per_block_left[index] = 1     # sentinel until traversal ends

            def emit(leaf_no, start, box, n, raw):
                batch.append((leaf_no, start, list(box), n, raw))
                if len(batch) >= 500:
                    per_block_left[index] += 1
                    pend.append(pool.apply_async(check_batch, ((index, list(batch)),)))
                    batch.clear()
                    drain(4 * a.procs)
            try:
                st = walk_block(index, header, blk, blocks, data, B, emit=emit)
            except Reject as e:
                failed.add(index)
                bad.append("block %d structure: %s" % (index, e))
                print("FAIL block %d structure: %s" % (index, e), flush=True)
                st = {}
            del data
            per_block_left[index] += 1
            pend.append(pool.apply_async(check_batch, ((index, list(batch)),)))
            per_block_left[index] -= 1    # remove sentinel
            for k, val in st.items():
                tot["struct_" + k] = tot.get("struct_" + k, 0) + val
            print("block %d traversed: %s; leaves checked so far %d; %.0fs" % (index, json.dumps(st), done_leaves[0],
                  time.time() - t0), flush=True)
        drain(0)
    return tot, bad


CTX_BASE = [None, None]


def main():
    import argparse
    from multiprocessing import Pool
    ap = argparse.ArgumentParser()
    ap.add_argument("cert")
    ap.add_argument("--points", required=True)
    ap.add_argument("--mode", choices=["full", "struct", "sample"], default="sample")
    ap.add_argument("--frac", type=float, default=1e-4)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--procs", type=int, default=8)
    ap.add_argument("--blocks", default="")
    ap.add_argument("--log", default="")
    ap.add_argument("--test-target", type=int, default=0, help="planted fault: raise the target (testing only)")
    ap.add_argument("--skip-bodies", action="store_true")
    a = ap.parse_args()
    t0 = time.time()
    header, blocks = read_header(a.cert)
    print("target", header["target"], "blocks", len(blocks), "roots", header["roots"], flush=True)
    L1 = Fr(7, 100) * (4096 + header["ext1"]) / 4096
    need(0 <= header["ext1"] <= 512, "ext1")
    check_roots(header, blocks)
    print("roots tile the base domain", flush=True)
    base, table = load_bodies(a.points, header)
    body_cutoffs(base, table, header)
    clearance_checks(base, table, L1)
    print("bodies, stadium cut-offs and clearances ok (%.0fs)" % (time.time() - t0), flush=True)
    if not a.skip_bodies:
        m = r3_cutoff(base, header["rho1"], L1, header["target"])
        print("R3 cut-off at rho1 ok, min excess %.3e (%.0fs)" % (m, time.time() - t0), flush=True)
    idx = list(range(len(blocks))) if not a.blocks else [int(x) for x in a.blocks.split(",")]
    done = set()
    if a.log and os.path.exists(a.log):
        for line in open(a.log):
            p = line.split()
            if len(p) > 1 and p[1] == "ok":
                done.add(int(p[0]))
    todo = [i for i in idx if i not in done]
    todo.sort(key=lambda i: -blocks[i]["rlen"])
    if a.mode == "full":
        CTX_BASE[0], CTX_BASE[1] = base, table
        logf = open(a.log, "a") if a.log else None
        tot, bad = full_run(a, header, blocks, todo, logf)
        print("totals", json.dumps(tot), "time %.0fs" % (time.time() - t0))
        if bad:
            print("REJECTED: %d leaves not proved" % len(bad))
            sys.exit(1)
        print("ACCEPTED (full mode) target %d/10^6: all blocks, all polygon leaves" % header["target"])
        return
    bad = []
    tot = {}
    logf = open(a.log, "a") if a.log else None
    with Pool(a.procs, initializer=init_worker, initargs=(a.cert, a.points)) as pool:
        for index, status, st, dt in pool.imap_unordered(run_block, [(i, a.mode, a.frac, a.seed) for i in todo]):
            line = "%d %s %s %.1f" % (index, status, json.dumps(st), dt)
            print(line, flush=True)
            if logf:
                logf.write(line + "\n")
                logf.flush()
            if status != "ok":
                bad.append(line)
            else:
                for k, v in st.items():
                    tot[k] = tot.get(k, 0) + v
    print("totals", json.dumps(tot), "time %.0fs" % (time.time() - t0))
    if bad:
        print("REJECTED:", *bad, sep="\n")
        sys.exit(1)
    print("ACCEPTED (%s mode) target %d/10^6" % (a.mode, header["target"]))


if __name__ == "__main__":
    main()
