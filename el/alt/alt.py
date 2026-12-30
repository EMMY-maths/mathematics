from fractions import Fraction
N=4000
A=Fraction(0); res={p:[] for p in (3,5,7,11,13)}
for n in range(1,N+1):
    A+= Fraction((-1)**(n+1),n)
    for p in res:
        if A.numerator % p==0: res[p].append(n)
for p,v in res.items(): print(p,len(v),v[:40])
