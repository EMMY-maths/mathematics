# Exact alternating families via the parent rule A_(pn+r) = A_n/p + (p-integral), so members' parents are members.
import sys
from fractions import Fraction
def run(p, cap):
    A=[Fraction(0)]; members=[]; frontier=[0]; tests=0
    while frontier:
        nxt=[]
        for m in frontier:
            for r in range(p):
                n=p*m+r
                if n==0: continue
                if n>cap: return None
                while len(A)<=n: k=len(A); A.append(A[-1]+Fraction((-1)**(k+1),k))
                tests+=1
                if A[n].numerator%p==0: members.append(n); nxt.append(n)
        frontier=nxt
    return sorted(members), tests
for p in map(int, sys.argv[1:]):
    print(p, run(p, 60000), flush=True)
