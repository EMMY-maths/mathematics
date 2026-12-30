\\ Are f_d' and f_e' coprime over Q for 1 < d < e <= 40? (f_d = (x+1)...(x+d))
F = vector(40, d, deriv(prod(k=1, d, x+k)));
bad = 0; for(e=3, 40, for(d=2, e-1, g = gcd(F[d], F[e]); if(poldegree(g) > 0, bad++; print("common factor d=", d, " e=", e, ": ", g))));
print("pairs with a common factor: ", bad);
\\ largest prime factor sizes of a few resultants
for(e=3, 8, for(d=2, e-1, r = polresultant(F[d], F[e]); print(d, " ", e, " ", factor(abs(r))[,1]~)));
