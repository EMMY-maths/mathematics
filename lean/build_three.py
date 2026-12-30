# Builds ELThree.lean: Wolstenholme (fahad-96, Apache-2.0, inlined) + ELSmall core + three_body.lean.
import sys
from gen_small import HEAD
# Sources: git clone https://github.com/fahad-96/wolstenholme-zolotarev ext/wolstenholme (commit bec02d3023b5ebb2e6c1aaed75c5c72a2e594a90).
W = "ext/wolstenholme/Wolstenholme/"
out = ["import Mathlib\n", "-- Modified (Apache-2.0 section 4b): the five Wolstenholme files below are inlined with their\n-- module, import and public-section lines removed. Their proofs are otherwise unchanged.\n-- \"LICENSE\" in the inlined headers means lean/LICENSE-wolstenholme-Apache-2.0 here; source:\n-- github.com/fahad-96/wolstenholme-zolotarev, commit bec02d3023b5ebb2e6c1aaed75c5c72a2e594a90.\n"]
for f in ["Basic", "PowerSums", "Harmonic", "Binomial", "Main"]:
    for line in open(W + f + ".lean", encoding="utf-8"):
        if line.startswith(("module", "public import", "import", "public section")):
            continue
        out.append(line)
core = HEAD[HEAD.index("open Finset"):]
body = open("three_body.lean", encoding="utf-8").read()
if len(sys.argv) > 2:  # must-fail control: weaken p >= 5 to p >= 3 in the main theorem
    body = body.replace("theorem el_three {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)", "theorem el_three {p : ℕ} (hp : p.Prime) (h5 : 3 ≤ p)")
open(sys.argv[1], "w", encoding="utf-8").write("".join(out) + "\n" + core + body + "\nend ELSmall\n")
