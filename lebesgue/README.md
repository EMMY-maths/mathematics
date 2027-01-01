# Lebesgue's universal cover: an independent check of the 0.8385 lower bound

Lebesgue's universal covering problem asks for the smallest area of a convex set that contains a congruent copy
(reflections allowed) of every planar set of diameter 1. The best known upper bound is about 0.84408. Lower bounds
come from finite families of test bodies: every convex set holding a copy of each body has area at least the bound.

## What we checked

R. Blanco Gomez posted a computer certificate for the lower bound 0.8385 on 27 Dec 2026
(Zenodo record 25687152, doi:10.5281/zenodo.25687152, MIT licence; not refereed). It builds on T. Correia's 0.8382
certificate (doi:10.5281/zenodo.25420203). The result is theirs. Our contribution is a second, independent verifier.

[verify.py](verify.py) was written from the certificate's format and lemma documents, not from the authors' code.
It uses exact integers and rationals for the structure, the cell tiling and the leaf bounds, and mpmath interval
arithmetic for cos, sin and the test bodies. Its docstring states the theorem it checks and the reductions it uses.

The only use of the authors' code: [tools/dump_points.py](tools/dump_points.py) ran their body builders (offline)
to dump the integer sample points in [points.json](points.json). verify.py treats those points as untrusted and
checks that each, shrunk by 1 - 2^-56, lies in the true body. [header.json](header.json) is the certificate's
header (body table, target). Both files come from MIT-licensed material, copyright their authors.

## Result (1 Jan 2027)

Computed, not a formal proof. The full run accepts the certificate at target 838500/10^6:
all 564 blocks, all 59,356,789 polygon leaves (7,836,849 + 51,519,940), 516,928 links.
Outputs: [runs/full-part1.out](runs/full-part1.out) and [runs/full.out](runs/full.out) (about 2.7 hours in total).

## Can the check fail?

- [faults.py](faults.py) plants 7 faults in memory (corrupted witness, target raised above an attained value on the
  tightest leaf, root deleted, root shrunk, split merged, leaf bytes deleted, link retargeted). All 7 are rejected and
  the control passes: [runs/faults.out](runs/faults.out).
- The parallel path with a raised target on block 4 rejects 252 of 600 leaves and names each:
  [runs/fault-pool.out](runs/fault-pool.out).
- [test_soundness.py](test_soundness.py) compares the certified leaf bound with direct floating-point fan areas at
  9,345 random poses, and re-checks the R3 cut-off by an independent hull: [runs/test_soundness.out](runs/test_soundness.out).

## Not checked

- The fan lemma, the reduction of isometries and the cut-off arguments are pen-and-paper mathematics (standard facts,
  listed in verify.py), not machine-checked.
- Winding is checked in floating point at box centres only. The rounding budget is argued, not proved formally.
- The authors' own verifiers were not run.

## Rerun

Download `dominio_838500.h8c` (1,250,252,161 bytes) from the Zenodo record and check its SHA-256 against their
SHA256SUMS. Then

    python verify.py dominio_838500.h8c --points points.json --mode full --procs 4
    python faults.py dominio_838500.h8c points.json
    python test_soundness.py dominio_838500.h8c points.json

Python 3.12 with mpmath.
