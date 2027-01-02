# EMMY: Exploring Maths, Mistakes and Yields

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25875699.svg)](https://doi.org/10.5281/zenodo.25875699)

Archived on Zenodo. Cite all versions with DOI 10.5281/zenodo.25875699 (always the latest release);
single releases: v1.0.0 (1 Jan 2027) is 10.5281/zenodo.25875700, v1.1.0 (1 Jan 2027) is 10.5281/zenodo.25884541.

EMMY is an open notebook of attempts on open problems in mathematics (mostly number theory so far), done with AI help and
checked by computer where possible. It is named after Emmy Noether. It keeps the failures as well
as the results: dead ends, refuted ideas and wrong proofs that a checker rejected are kept here.

## Start here

- [FINDINGS.md](FINDINGS.md): every result in one table, each labelled Proved (Lean), Proved (written,
  AI-checked), Computed, Heuristic, Known or May be new. Read this first.
- [el/DEAD-ENDS.md](el/DEAD-ENDS.md) and the Dead ends section of
  [iterated-harmonic/README.md](iterated-harmonic/README.md#dead-ends): what failed and why.

## What is here

- [el/](el/): the Eswarathasan-Levine conjecture. For every prime p, only finitely many n should have p
  dividing the numerator of the harmonic number H_n = 1 + 1/2 + ... + 1/n. Open since 1991.
  Scripts, their outputs ([el/out/README.md](el/out/README.md) says which script made each file),
  literature notes (the LIT-*.md files, with credit to what is already known) and
  [el/NOTES.md](el/NOTES.md), the rough working notes. [el/twins/](el/twins/): the shifted-sum families.
  [el/p1381/](el/p1381/): the tree of p = 1381, with predictions written before the checks.
- [lean/](lean/): Lean 4 proofs, each with a "Bad" copy altered so that the same proof must fail.
  [lean/README.md](lean/README.md) lists what each file proves, how to check them, and the results.
- [iterated-harmonic/](iterated-harmonic/): started 30 Dec 2026. The iterated harmonic numbers conjecture
  (Ash, Ash, Ash and Plaza, arXiv 2303.02832): DeepMind's Lean statement of it (unchanged), a reduction for
  j = 2, a computed range with no integer values below 1.89 x 10^23, and
  [iterated-harmonic/long-window/](iterated-harmonic/long-window/): a longer window (checked in Lean) and a density
  condition that would settle j = 2.
- [lebesgue/](lebesgue/): an independent verifier for a published computer certificate of the lower bound
  0.8385 in Lebesgue's universal covering problem, with planted-fault tests.
- [cram/](cram/): misère Cram, a domino-placing game where the last player to move loses. Values not found in
  the literature: 5x8 = 3, 6x7 = 0 and 4x10 = 1 (two separately written solvers agree) and 4x11 = 1 (one solver).

Rough material is marked as such: NOTES.md files are working notes, and
[el/out/explainer.html](el/out/explainer.html) is a plain-language snapshot from 27 Dec 2026 whose labels
were partly corrected later. FINDINGS.md is the authoritative record.

## Words used

- J_p: the set of n with p dividing the numerator of H_n. The conjecture says J_p is finite.
- Family tree: the members of J_p, arranged so that each n has parent floor(n/p). The parent of a member is
  always a member (Eswarathasan-Levine 1991), so J_p is finite exactly when this tree dies out.
- Twin family: the same tree for a shifted sum (see [el/twins/](el/twins/)).
- Lean: a program that checks every step of a proof. `sorry` in Lean marks a gap; none of the good files has one.

## Status

Nothing here is claimed as a discovery. "May be new" means "not found in the sources checked".
A Lean proof checks only the statement written in it; read the statement before trusting the claim.

## How it is made

Most of the code, notes and proofs were written by AI models, directed by a human. That person has no
formal training in mathematics and does not review the mathematics. They take part through conversation:
ideas, questions, brainstorming and pointers to things worth a look. No person has checked the proofs; the
checks are the Lean proof checker, independent scripts and AI reviews, as each file says. Papers are not
stored here, because of copyright; the references point to the publisher or arXiv.

Models used:
- Claude Opus 5.5 and 5.6 (Anthropic): most code, notes, Lean proofs and write-ups.
- Claude Fable 5.2 (Anthropic): one of the two AI reviews of 28 Dec 2026, and some brainstorming.
- GPT-6.3 Astra (OpenAI): the other 28 Dec review, and the first draft of the 3/5 fibre argument.
- Gemini 3.5 Flash (Google): one review of this repository before it was made public.

## Run it yourself

Python 3.12 with sympy (1.14), mpmath (1.3) and numpy (2.5); `el/bigtable.py` also needs numba.
`iterated-harmonic/big.c` needs a C compiler with 80-bit long double (gcc on x86_64). Each script's first
lines say how to run it. The Lean files need the formal-conjectures project; see
[lean/README.md](lean/README.md#check-them-yourself).

## Reuse

Free to reuse, with credit. Programs and Lean files are under the MIT licence (`LICENSE`). Notes and
other writing are under Creative Commons Attribution 4.0 International (`LICENSE-docs`). Please credit
"EMMY" with a link to https://github.com/EMMY-maths/mathematics.

Two exceptions keep their own Apache-2.0 licence:
- `lean/LICENSE-wolstenholme-Apache-2.0` covers the Wolstenholme code it came with, including the copies
  inlined in `lean/ELThree.lean` and `lean/ELThreeBad.lean`.
- `iterated-harmonic/formal/` is an unchanged copy of a file from google-deepmind/formal-conjectures, under
  that project's licence (included there).

Short quotations from papers remain their authors' own.
