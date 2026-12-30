# primes A..B one by one with levels.py, 20 min each; one summary line per prime in /res/levels-range.txt
for p in $(python3 -c "from sympy import primerange; print(*primerange($1,$2))"); do
  timeout 1200 python -I /w/levels.py $p 100000 60 > /tmp/l.txt 2>&1
  echo "$p $(tail -n 1 /tmp/l.txt)" >> /res/levels-range.txt
done
