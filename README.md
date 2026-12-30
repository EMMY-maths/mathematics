# EMMY: Exploring Maths, Mistakes and Yields

EMMY is an open notebook of attempts on open problems in number theory, done with AI help and
checked by computer where possible. It is named after Emmy Noether. It keeps the failures as well
as the results: dead ends, refuted ideas and wrong proofs that a checker rejected are kept here.

## What is here

- `el/`: the Eswarathasan-Levine conjecture. For every prime p, only finitely many n should have p
  dividing the numerator of the harmonic number H_n = 1 + 1/2 + ... + 1/n. Open since 1991.
  Scripts, their outputs, literature notes (with credit to what is already known) and `DEAD-ENDS.md`.
- `lean/`: Lean 4 proofs of small steps, each paired with a deliberately broken "Bad" file that the
  checker must reject. `LICENSE-wolstenholme-Apache-2.0` covers the Wolstenholme code it sits beside.
- `FINDINGS.md`: every result in one table, each labelled proved, computed, known or may be new.
- `el/NOTES.md`: rough working notes, in our own words. `el/twins/`: the shifted-sum families.
- `lean/README.md`: what each Lean file proves, its wrong copy, and its result file.
- `iterated-harmonic/`: started 30 Dec 2026. The iterated harmonic numbers conjecture (Ash, Ash, Ash and
  Plaza, arXiv 2303.02832), DeepMind's Lean statement of it, sources and a first exact scan.

## Status

Nothing here is claimed as a discovery. "May be new" means "not found in the sources checked".
A Lean proof checks only the statement written in it; read the statement before trusting the claim.

## How it is made

Most of the code, notes and proofs were written by AI models (named in the notes where they
contributed), directed by a human. That person has no formal training in mathematics and does
not review the mathematics. They take part through conversation: ideas, questions, brainstorming
and pointers to things worth a look. No person has checked the proofs; the checks are the Lean
proof checker, independent scripts and AI reviews, as each file says. Papers are not stored here, because of copyright;
the references point to the publisher or arXiv.

## Reuse

Free to reuse, with credit. Programs and Lean files are under the MIT licence (`LICENSE`). Notes and
other writing are under Creative Commons Attribution 4.0 International (`LICENSE-docs`). Please credit
"EMMY" with a link to https://github.com/EMMY-maths/mathematics.

`lean/LICENSE-wolstenholme-Apache-2.0` still covers the Wolstenholme code it came with, including the
copies inlined in `lean/ELThree.lean` and `lean/ELThreeBad.lean`. Short quotations from papers remain
their authors' own.
