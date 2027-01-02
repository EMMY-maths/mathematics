#!/bin/sh
# Published misere values: Wikipedia Cram table (Schneider 2009; Lemoine-Viennot 2010).
# usage: tests.sh BINARY
B=${1:-./mcram}; pass=0; fail=0
check() { out=$(timeout 120 $B $1 $2 10 24 | grep RESULT | awk '{print $5}'); [ -z "$out" ] && out=TIMEOUT
  if [ "$out" = "$3" ]; then pass=$((pass+1)); r=ok; else fail=$((fail+1)); r=FAIL; fi; echo "$1x$2 expect $3 got $out $r"; }
n=1; for v in 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1; do check 3 $n $v; n=$((n+1)); done
check 4 4 0; check 4 5 0; check 4 6 0; check 4 7 1; check 4 8 1; check 4 9 1
check 5 5 2; check 5 6 1; check 5 7 1; check 6 6 1
echo "PASS $pass FAIL $fail"
