"""Run el.J over primes in [A, B]; one line per prime to stdout. usage: sweep.py A B MAXNODES"""
import sys
sys.path.insert(0, "/w")
from el import J
from sympy import primerange
a, b, mx = map(int, sys.argv[1:4])
for p in primerange(a, b + 1):
    j, members, checked = J(p, mx)
    print(p, "INCOMPLETE" if j is None else len(j), len(members), checked, flush=True)
