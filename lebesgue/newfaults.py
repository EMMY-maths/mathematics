"""Fault classes the published faults.py does not cover: bodies, cut-offs, cut-off leaves, links, tokens.

Needs only header.json and points.json, not the 1.25 GB certificate.
"""
import copy
import json
import math
import os
import random
import struct
import sys

R = os.path.dirname(os.path.abspath(__file__)) + '/'
sys.path.insert(0, R)
import verify as v

H = json.load(open(R + 'header.json'))
D = json.load(open(R + 'points.json'))
L1 = v.Fr(7, 100) * (4096 + H['ext1']) / 4096
TMP = '/tmp/points-mutated.json'
E = 1e-12
results = []


def run(name, f, want_reject=True):
    try:
        f()
        got, msg = False, 'accepted'
    except v.Reject as e:
        got, msg = True, 'rejected: ' + str(e)[:90]
    results.append(got == want_reject)
    print('OK ' if got == want_reject else 'BAD', name, '|', msg, flush=True)


def bodies(points_mut=None, header_mut=None):
    d, h = copy.deepcopy(D), copy.deepcopy(H)
    if points_mut:
        points_mut(d)
    if header_mut:
        header_mut(h, d)
    with open(TMP, 'w') as f:
        json.dump(d, f)
    b, t = v.load_bodies(TMP, h)
    v.body_cutoffs(b, t, h)
    v.clearance_checks(b, t, L1)
    return b, t


def grow(pts):
    return [[x + int(x * E), y + int(y * E)] for x, y in pts]


def rot(pts, a=1e-9):
    return [[int(x - a * y), int(y + a * x)] for x, y in pts]


def on_base(i, f):
    def m(d):
        d['base'][i] = f(d['base'][i])
    return m


def on_table(i, f):
    def m(d):
        d['bodies'][i]['pts'] = f(d['bodies'][i]['pts'])
    return m


iP = [i for i, s in enumerate(H['bodies']) if s['fam'] != 'R'][0]
iR = [i for i, s in enumerate(H['bodies']) if s['fam'] == 'R'][0]


def small_lim(h, d):
    for o in (h['bodies'][iP], d['bodies'][iP]['spec']):
        o['lim'] = 15


def half_period(h, d):
    for o in (h['bodies'][iR], d['bodies'][iR]['spec']):
        o['div'] *= 2


run('control: true bodies', bodies, False)
for i, n in enumerate(['D', 'R3', 'R5', 'R7']):
    run(n + ' grown by 1e-12', lambda: bodies(on_base(i, grow)))
    if i:
        run(n + ' rotated by 1e-9', lambda: bodies(on_base(i, rot)))
run('table R body grown', lambda: bodies(on_table(iR, grow)))
run('table P body grown', lambda: bodies(on_table(iP, grow)))
run('table P body rotated', lambda: bodies(on_table(iP, rot)))
run('table P body, one point moved one unit', lambda: bodies(on_table(iP, lambda p: [[p[0][0] + 1, p[0][1]]] + p[1:])))
run('table P body, order reversed', lambda: bodies(on_table(iP, lambda p: p[::-1])))
run('table P body, translation range too small', lambda: bodies(None, small_lim))
run('table R body, rotation period halved', lambda: bodies(None, half_period))

base, table = bodies()
run('control: R3 cut-off at the true radius', lambda: v.r3_cutoff(base, H['rho1'], L1, H['target'], 512), False)
run('R3 cut-off, radius 5% smaller', lambda: v.r3_cutoff(base, int(H['rho1'] * .95), L1, H['target'], 512))

blk = {'c4': iR, 'c5': iP, 'region': [(0, 32, 0, 1)] * 8}
B = v.Block(H, blk, base, table)


def walk(data, index=0):
    return v.walk_block(index, H, blk, [blk, blk], data, B)


def link(j):
    return bytes([14]) + struct.pack('<I', j)


for s in range(1, 6):
    run('cut-off leaf on the whole square, slot %d' % s, lambda: walk(bytes([15, s])))
run('control: link to an equal region', lambda: walk(link(1)), False)
run('link to itself', lambda: walk(link(0)))
run('link backwards', lambda: walk(link(0), 1))
run('link past the end', lambda: walk(link(2)))
run('extra byte after the tree', lambda: walk(link(1) + b'\x00'))
run('unknown token', lambda: walk(bytes([16])))

rnd = random.Random(3)
n = cut = bad = 0
for _ in range(200000):
    s = rnd.randint(1, 5)
    X = 3 * s - 3
    b = 1 << rnd.randint(0, 6)
    box = [(0, 1)] * 14
    box[X], box[X + 1] = (rnd.randrange(b), b), (rnd.randrange(b), b)
    L = B.lim[s] / 100
    rho = H['rho1'] / 1e6 if s == 1 else L
    sides = [(L * (2 * box[j][0] / b - 1), L * (2 * (box[j][0] + 1) / b - 1)) for j in (X, X + 1)]
    near = math.hypot(*[0 if p <= 0 <= q else min(abs(p), abs(q)) for p, q in sides])
    if abs(near - rho) < 1e-9:
        continue
    r = v.cut_ok(B, box, s)
    n, cut, bad = n + 1, cut + r, bad + (r != (near > rho))
print('cut_ok against a separate formula: %d boxes, %d cut, %d disagree' % (n, cut, bad))
results.append(bad == 0 and cut > 0)
print('ALL NEW FAULTS CAUGHT' if all(results) else 'SOMETHING SLIPPED THROUGH')
