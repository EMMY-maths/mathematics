"""Planted faults: each must be rejected by verify.py's checks (in-memory edits; the certificate file is untouched)."""
import copy
import struct
import sys

import verify as v

CERT, PTS = sys.argv[1], sys.argv[2]
header, blocks = v.read_header(CERT)
base, table = v.load_bodies(PTS, header)
results = []


def expect_reject(name, fn):
    try:
        fn()
        results.append((name, "ACCEPTED (fault NOT caught)"))
    except v.Reject as e:
        results.append((name, "rejected: " + str(e)[:160]))


def walk(index, data=None, **kw):
    blk = blocks[index]
    data = data if data is not None else v.block_data(CERT, blk)
    B = v.Block(header, blk, base, table)
    return v.walk_block(index, header, blk, blocks, data, B, **kw)


# 0. control: the unmodified block passes
print("control block 4:", walk(4))

# 1. corrupt one cell's bound: witnesses of leaf 10 of block 4 collapsed to single points
expect_reject("corrupt witnesses, block 4 leaf 10", lambda: walk(4, fault=("witness", 10)))

# 2. raise the target of the tightest leaf of block 4 just above a weighted fan value it actually attains
import random
import test_soundness as ts
B4 = v.Block(header, blocks[4], base, table)
leaves = []
v.walk_block(4, header, blocks[4], blocks, v.block_data(CERT, blocks[4]), B4,
             emit=lambda no, st, box, n, raw: leaves.append((no, list(box), v.parse_leaf(raw, 0, n)[1])))
best = None
for no, box, polys in leaves:
    P, tw = v.leaf_poly(B4, box, polys)
    q = (P[0] - sum(map(abs, P[1])) - sum(map(abs, P[2].values()))) / tw / float(v.S2) / 2
    if best is None or q < best[0]:
        best = (q, no, box, polys)
q, no, box, polys = best
rnd = random.Random(3)
fanmin = min(sum(w * ts.fan_twice(B4, runs, ts.pose_sample(B4, box, rnd)[0]) for w, runs in polys) /
             sum(w for w, _ in polys) / 2 for _ in range(200))
tgt = int(fanmin * 1e6) + 1
print("tightest leaf", no, "quick bound %.7f, sampled fan min %.7f, planted target %d" % (q, fanmin, tgt))
expect_reject("target %d/10^6 for block 4 leaf %d (above an attained fan value)" % (tgt, no),
              lambda: walk(4, fault=("target", no, tgt)))
expect_reject("control: same leaf, target %d (must PASS, so 'rejected' here is bad)" % (int(q * 1e6) - 1),
              lambda: (walk(4, fault=("target", no, int(q * 1e6) - 1)), (_ for _ in ()).throw(v.Reject("passed as expected")))[1])


# 3. delete one cell: drop root block 5 (index 5 < roots) from the root tiling
def drop_root():
    h2 = dict(header)
    b2 = blocks[:5] + blocks[6:]
    h2["roots"] = header["roots"] - 1
    v.check_roots(h2, b2)


expect_reject("delete root cell 5", drop_root)


# 4. shrink one root region by half in coordinate 2
def shrink_root():
    b2 = copy.deepcopy(blocks)
    l, r, k, b = b2[0]["region"][2]
    b2[0]["region"][2] = (l, r, 2 * k, 2 * b)
    v.check_roots(header, b2)


expect_reject("shrink root 0 in coord 2", shrink_root)


# 5. delete one cell inside a tree: replace (split j, leaf A, leaf B) by leaf A alone (A must then cover A u B)
def find_merge(data):
    """Return byte positions of the first split whose two children are both polygon leaves."""
    stack = [None]
    pos = 0
    events = []
    while pos < len(data):
        tok = data[pos]
        if tok < 14:
            events.append(("s", pos))
            pos += 1
        elif tok == 14:
            events.append(("o", pos))
            pos += 5
        elif tok == 15:
            events.append(("o", pos))
            pos += 2
        else:
            end = v.skip_leaf(data, pos + 1, tok - 32)
            events.append(("l", pos, end))
            pos = end
    for i in range(len(events) - 2):
        if events[i][0] == "s" and events[i + 1][0] == "l" and events[i + 2][0] == "l":
            return events[i][1], events[i + 1], events[i + 2]
    return None


data4 = v.block_data(CERT, blocks[4])
sp, la, lb = find_merge(data4)
merged = data4[:sp] + data4[la[1]:la[2]] + data4[lb[2]:]
expect_reject("merge split at byte %d (cell deleted, sibling stretched)" % sp, lambda: walk(4, data=merged))

# 6. delete one cell's bytes outright (tree no longer consumed exactly)
deleted = data4[:lb[1]] + data4[lb[2]:]
expect_reject("delete leaf bytes at %d" % lb[1], lambda: walk(4, data=deleted))


# 7. point one link at a block whose region does not contain the box
def bad_link():
    for idx in (3,):
        if True:
            d = v.block_data(CERT, blocks[idx])
            p = d.find(bytes([14]))
            # scan properly for a link token
            pos = 0
            while pos < len(d):
                t = d[pos]
                if t < 14:
                    pos += 1
                elif t == 14:
                    j, = struct.unpack_from("<I", d, pos + 1)
                    for j2 in range(len(blocks) - 1, idx, -1):
                        if j2 != j:
                            dd = d[:pos + 1] + struct.pack("<I", j2) + d[pos + 5:]
                            try:
                                walk(idx, data=dd, leaf_filter=lambda n: False)
                            except v.Reject as e:
                                if "link" in str(e):
                                    raise
                            break
                    return
                elif t == 15:
                    pos += 2
                else:
                    pos = v.skip_leaf(d, pos + 1, t - 32)
    raise RuntimeError("no link found")


expect_reject("retarget one link", bad_link)

for name, r in results:
    print("%-55s %s" % (name, r))
print("ALL FAULTS CAUGHT" if all(r.startswith("rejected") for _, r in results) else "SOME FAULT NOT CAUGHT")
