#!/bin/sh
# Check every Lean file in lean/ and el/lean/ and record, for each: Lean's real exit code, the first errors,
# and every `#print axioms` line. Run from inside a google-deepmind/formal-conjectures checkout at commit
# 017f9f77ee753c7a00de0171c9f73a19832b4e89 (lean-toolchain: leanprover/lean4:v4.36.0; Mathlib as pinned there),
# after `lake exe cache get`:
#   sh check-all.sh /path/to/this/repo > /path/to/this/repo/lean/check-result.txt
# Pass rule: a good file exits 0 and lists only propext, Classical.choice, Quot.sound; a Bad file exits non-zero.
R=${1:?repo path}
echo "formal-conjectures $(git rev-parse HEAD 2>/dev/null); $(cat lean-toolchain)"
for f in "$R"/lean/*.lean "$R"/el/lean/*.lean; do
  case "$f" in */three_body.lean) continue;; esac   # a fragment used by build_three.py, not a standalone file
  echo; echo "== ${f#$R/}"
  lake env lean "$f" > /tmp/lean-out 2>&1; e=$?
  grep -E ': error' /tmp/lean-out | sed "s|$R/||" | cut -c1-200 | head -3
  grep -E 'depends on axioms|does not depend on any axioms' /tmp/lean-out
  echo "exit $e"
done
