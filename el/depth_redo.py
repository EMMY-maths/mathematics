"""Redo of the EL depth test with all 219 trees for primes 3..1380, unfinished runs treated as lower bounds.
Run from el/: python -X utf8 depth_redo.py"""
import re, math, random
from sympy import primerange

levels, finished = {}, set()
for name in ['depth-run.txt', 'depth-run2.txt']:
    for line in open(name, encoding='utf8'):
        m = re.match(r'(\d+) depth (\d+) members (\d+)', line)
        if m:
            p, d, k = map(int, m.groups()); levels.setdefault(p, {})[d] = k
        m = re.match(r'(\d+) DONE', line)
        if m: finished.add(int(m.group(1)))
for name, p in [('out/levels-83.txt', 83), ('out/levels-127.txt', 127), ('out/levels-397.txt', 397)]:
    for line in open(name, encoding='utf8'):
        m = re.match(r'depth (\d+) members (\d+)', line)
        if m:
            d, k = map(int, m.groups()); levels.setdefault(p, {})[d] = k
        if line.startswith('DONE'): finished.add(p)

primes = list(primerange(3, 1381))
depth = {p: max(levels[p]) for p in primes}
print('trees', len(primes), 'unfinished (depth is a lower bound):', [(p, depth[p]) for p in primes if p not in finished])
print('published: J_397 dies out at level 1815 (Carofiglio-Cherubini-Gambini 2025)')
print('deepest:', sorted(((depth[p], p) for p in primes), reverse=True)[:9])

steps = []
for p in primes:
    lv = levels[p]
    for d in sorted(lv):
        if d + 1 in lv: steps.append((lv[d], lv[d + 1]))
        elif p in finished: steps.append((lv[d], 0))
mean = sum(s[1] for s in steps) / sum(s[0] for s in steps)
var = sum((b - mean * a) ** 2 / a for a, b in steps) / len(steps)
print(f'pooled children per member {mean:.4f}, variance per member {var:.2f}, from {len(steps)} generation steps')

def poisson_tail(lam, k): return 1 - sum(math.exp(-lam) * lam ** i / math.factorial(i) for i in range(k))
for n in (100, 140, 300):
    obs = sum(depth[p] >= n for p in primes)
    for s2 in (round(var, 2), 2.7, 3.1):
        q = 2 / (s2 * n)  # Kolmogorov: P(critical tree from one member survives n levels) ~ 2/(sigma^2 n)
        exp = sum(1 - (1 - q) ** levels[p][1] for p in primes)
        print(f'depth >= {n}: observed at least {obs}; critical model, sigma^2 = {s2}: expected {exp:.2f}; '
              f'Poisson P(>= {obs}) = {poisson_tail(exp, obs):.4f}')

# check of the Kolmogorov formula itself on a paired model: each member has (p-1)/2 mirror pairs, each pair
# present with probability 1/(p-1), giving 2 children (mean exactly 1, variance about 2).
random.seed(1)
def survives(p, n):
    z = 1
    for _ in range(n - 1):
        z = 2 * sum(random.random() < 1 / (p - 1) for _ in range(z * ((p - 1) // 2)))
        if z == 0: return False
        if z > 2000: return True
    return True
trials = 20000
frac = sum(survives(31, 100) for _ in range(trials)) / trials
print(f'simulation p = 31, paired model: P(one member reaches depth 100) = {frac:.4f}; formula 2/(sigma^2 n) with sigma^2 = 2: 0.0100')
