# V38 report: Diophantine geometry, Pell, quadratic reciprocity, Gaussian/Eisenstein splitting

Status: complete and sealed in scratch on 2026-12-27. No commit, push or PR.

## Lean (v4.37.1, Init only, no external packages)
- 352 theorems: Arithmetic 54, QuadraticReciprocity 51, ContinuedFractions 60, Pell 75, GaussianEisenstein 77, Certificates 19, Suite 4, Mutants1-6 12.
- `lake build --wfail` from an empty `.lake`: exit 0, 0 warnings.
- `leanchecker --fresh -v DiophantineReciprocity`: exit 0 (55 s).
- Axioms: 40 theorems use none; the rest only propext, Classical.choice, Quot.sound. No sorryAx, ofReduceBool or trustCompiler.
- Coverage of `PrintAxioms.lean` checked against the Lean environment: every source theorem present, no axiom or opaque declared.

## Pillars
1. Matrix law, determinant, gap, coprimality, brackets, second-kind and first-kind best approximation, mediant barrier, palindromes; kernel table for d < 200.
2. Composition, group laws, growth, structure of all positive and negative solutions, both obstructions, least solutions for all 17 d. d = 61 positive minimality is proved by squaring, after a scan of 3804 values.
3. Fermat, Wilson, Euler, Gauss, both supplementary laws, full reciprocity, symbol of -3.
4. Division with N(r) <= N(b)/2 and <= 3N(b)/4, units, splitting iff laws, full two-square and Loeschian criteria, 4^a(8b+7).
5. Eight certificate kinds, 30 fault codes, `check_sound`.

## Corrections to the brief
- q_{n+1} > q_n fails at n = 0 when a_1 = 1. Proved: >= always, strict from q_1.
- "Closer implies s > q_n" fails at n = 0 (x = 2/3, 1/1 vs 0/1). Proved: 2s > q_{n+1} always, s > q_n if q_n < q_{n+1}.
- Perfect-square Pell claim fails for d = 0. Proved for m != 0.
- The two negative-Pell obstructions are not complete: d = 34 passes both and is proved unsolvable.

## Parity
- Stored: 143 (83 accepted, 60 refused), all 30 fault codes.
- Mutants: 1200 distinct, 82 accepted, 29 of 30 codes (`evenPrime` only in the stored suite).
- Kernel and Python agree on 1343/1343 including fault code. One altered verdict breaks the build (tested).

## Python
- Three modes byte-identical, stdout SHA-256 `6e865f5b788ed127a8dbac736f891198fd10d1e16c08c2b265c9b936dd77ffa1`.
- AST scan: 0 asserts, 0 floats, 0 eval/exec, 0 shadowed loop variables.

## Packaging
- apros gate (`--dupes --strict`): README 0/0, FINDINGS 0/0.
- SHA256SUMS: 29 files, verified, digest `bd11d2b5c5ee47ba6e412a44d7d88c1dbf55d5e909aa3b17231a43afcd8a9fa0`.
- `.lake`, `__pycache__`, host paths, internal IDs, em dashes: none.

## Not proved (stated in FINDINGS)
Pell existence for every nonsquare d (only d < 200), palindromic period for every d (only d < 200), converse of the three-square theorem (Python to 2000).
