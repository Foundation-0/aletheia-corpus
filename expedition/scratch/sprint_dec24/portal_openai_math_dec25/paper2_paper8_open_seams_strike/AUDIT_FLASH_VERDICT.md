# Independent Cross-Family Adversarial Audit — Verdict

**Target:** `deliverable/` (P2/P8 open seams strike, OpenAI Dec-25 papers 2 & 8)
**Auditor role:** independent cross-family mathematical & formal-verification audit, zero trust of prior claims. All checks executed directly; all scratch work done in `/tmp` and deleted before exit.

## Top-line verdict: `PASS_WITH_MINOR_FIXES`

Every integrity, parity, kernel-replay, and independent-mathematics check passes. No blockers. Two minor hygiene fixes are required in `PAPER2_PAPER8_SEAMS_REPORT.md` before shipping to `Foundation-0/math0`: absolute `[REDACTED_SECRET:unix_home_path]/...` paths leak at lines 423 and 425, plus internal codenames (`Why-Peel`, `Cross-Family Audit`, `SiliQuant`, `Weft`) that need `apros` review.

## Check table

| # | Check | Result | Evidence |
|---|-------|--------|----------|
| 1 | `sha256sum -c SHA256SUMS` | **PASS 12/12** | All 12 listed files `OK`, exit 0 |
| 2 | Bare `assert` in `verify_p2_p8_seams.py` / `extract.py` | **PASS (0 found)** | `grep -n 'assert'` returns zero matches in both files; verifier additionally self-audits its own AST for `ast.Assert` (`exact syntax` check) |
| 3 | 3-mode Python parity | **PASS** | `python3 -I -B`, `-I -O -B`, `-I -B -W error`: all exit 0, empty stderr, outputs byte-identical (sha256 `012d01c7...` each) and identical to sealed `receipt.json`; full `./check.sh` exit 0 including TeX source extraction (`Both full TeX digests and every extract match`) |
| 4 | Lean hygiene scan | **PASS** | Zero `sorry`/`axiom`/`admit`/`native_decide`/`unsafe`/`implemented_by` declarations; only matches are 24 `#print axioms` audit commands. No vacuous theorems: all 24 theorems have nontrivial hypotheses/conclusions over generic rings (`CommRing`, `OrderedRing`, arbitrary-depth `Cube n`) |
| 5 | Lean fresh kernel replay | **PASS** | `./replay_lean.sh` exit 0 on Lean 4.37.1: all 24 declarations depend only on `propext`, `Classical.choice`, `Quot.sound` (some on subsets); `leanchecker --fresh -v` exit 0; output byte-identical to sealed `lean_replay.txt` |
| 6 | Independent math spot-check (P8 units) | **PASS** | Fresh brute force over `(Z/2^m)[U]/(U^d)`, m,d in {1,2,3}: fiber sizes of `(a,b) -> (a+b, a-b)` on ordered unit pairs match report formulas exactly. At m=d=2: **32 of 64** ordered unit pairs lift, each with exactly **4** preimages; `(1,1+U)` fails, `(1,1+2U)` lifts with 4 preimages — both report examples confirmed |
| 7 | Independent math spot-check (P8 sign words) | **PASS** | Fresh direct Walsh-matrix arithmetic (own O(N^2) matmul, exact ints), k=2,3,4 (N=4,8,16), all 2^N words each: lifts = exactly **2N** (8/16/32); lift iff exponent affine iff normalized coboundary `sigma_f == 0` (zero mismatches); F_2-rank of `f -> sigma_f` = **N-k-1** (1/4/11); syndrome classes = 2^(N-k-1), every class exactly 2N words. Report examples confirmed: N=4 `(1,1,1,-1)` fails the square XOR; N=8 exponent `x1*x2` has even parity but does not lift |
| 8 | Independent math spot-check (P2 triangle) | **PASS** | Exact rational arithmetic, fresh implementations: (a) `det M = m + 2abc` on 200 random rationals; (b) third-difference identity `alt(corner) = u*s*r + w*v*t` on 200 random rationals; (c) `\|T\| <= 2abc` and normalized twist gap in `[-4,0]` in 300 exact conjugate-orbit Gaussian-rational packet models, with T attaining both signs; (d) two-label toy: `a=b=(1,2)` with `c=(1,2)` vs `(2,1)` — identical mass, energy, support, but M-T = **1/4 vs -1/4** (confirms "equal masses and roots allow different values"); (e) endpoint arithmetic `\|T\|<=2abc => -(2abc+T)/(abc) in [-4,0]` |
| 9 | Receipt internal consistency | **PASS** | `sum(checks.values()) = 959306 = total` field; `tampered_rejected` = exactly **37** negative controls; `source_lines_sha256` matches SHA256SUMS entry; status PASS |
| 10 | Law-4 scope honesty / overclaiming | **PASS** | Verdict labels are scoped and honest: P2 `THEOREM_PROVED` explicitly "relative to the paper's inputs"; P8 generator gluing kept as `GENUINE_OBSTRUCTION` (not claimed solved); report §6 explicitly delineates machine-checked vs written-proof scope; no claim that finite models construct arithmetic frames |
| 11 | Hygiene: em-dashes (U+2014) in user-facing markdown | **PASS** | Zero occurrences in `README.md`, `FINDINGS.md`, `PAPER2_PAPER8_SEAMS_REPORT.md` |
| 12 | Hygiene: internal ID leaks | **MINOR FIX** | No `Track S*`/`LPI-*`/`SOP-*` anywhere. **But** `PAPER2_PAPER8_SEAMS_REPORT.md:423` and `:425` contain absolute paths `[REDACTED_SECRET:unix_home_path]/Projects/siliquant/...` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/siliconcordat-weft/...`. Additionally internal codenames appear: `Why-Peel 1–4`/`5–8` (lines 50, 271, 340, 423), `Cross-Family Audit:168–175` (line 50), `SiliQuant`/`Weft` (lines 423, 425) |

## Blockers

None.

## Minor fixes required before shipping to `Foundation-0/math0`

1. **`PAPER2_PAPER8_SEAMS_REPORT.md:423`** — remove/replace the absolute path `[REDACTED_SECRET:unix_home_path]/Projects/siliquant/studies/expedition-wht8-frobenius-bridge/wht8_frobenius_bridge_oracle.py` (machine-specific absolute path in user-facing markdown).
2. **`PAPER2_PAPER8_SEAMS_REPORT.md:425`** — remove/replace `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/siliconcordat-weft/src/weft/tangent.py`.
3. **Internal codenames** — `Why-Peel`, `Cross-Family Audit`, `SiliQuant`, `Weft` references (report lines 50, 271, 340, 423, 425) should get an `apros` cleanup pass: either expand to publicly describable references or strip, since these are internal study/project names not resolvable by an external reader.
4. After any edit, regenerate `SHA256SUMS` (the manifest covers every file) and re-run `./check.sh` and `./replay_lean.sh` to re-seal.

## Notes on scope (not defects)

- The P2 analytic content (Theorem 1 twist/slot formulas, Theorem 2 sharp range `(-4λabc, 0)`, guard-forces-S=0 via acyclicity, endpoint sharpness via zeta zeros) is a **written proof relative to P2's stated inputs**, honestly labeled as such in report §6 and FINDINGS.md. The machine-checked core (Lean + Python) covers the algebraic identities, finite models, and counts, all of which independently reproduced under audit. The strictness/sharpness arguments (compactness, Fröhlich–Queyrut root numbers, Bui–Conrey–Young) are external mathematical inputs and were not independently re-proven here; the audit verified their arithmetic consequences (bound chain, endpoint arithmetic, toy-model realization of both signs) exactly.
- The 3-mode parity, fresh Lean replay, and source-extraction digest checks all reproduce the sealed artifacts byte-for-byte, so the seal is internally consistent and currently valid.
