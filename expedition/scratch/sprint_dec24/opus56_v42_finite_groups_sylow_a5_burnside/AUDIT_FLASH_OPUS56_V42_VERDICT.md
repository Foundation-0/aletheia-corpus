# Blinded 7-Gate Audit Verdict: Finite Groups, Sylow, A_5, Burnside Package

## VERDICT: PASS

All seven gates were executed independently on a clean temporary copy of the
package. The read-only original was never mutated (post-audit `sha256sum -c`
on the original exits 0; no `.lake/` or `__pycache__/` was ever created in it).
All work ran in a staging copy under `$HOME/.cache/aletheia-snaps/v42_audit/`,
which was removed cleanly after the audit (confirmed absent).

Environment: `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""` throughout.

## Gate Table

| # | Gate | Result | Evidence |
|---|------|--------|----------|
| 1 | Integrity & Hygiene | PASS | `sha256sum -c SHA256SUMS` exit 0, all 43 listed files OK; 0 missing, 0 untracked (the only unlisted file is `SHA256SUMS` itself, which cannot self-reference); 0 `.lake/`, 0 `__pycache__/`, 0 `.pyc`, 0 `.log`; 0 host paths; 0 internal track/SOP/audit IDs; 0 em/en dashes; 0 prohibited product or tool names (word-boundary grep); `lean-toolchain` = `leanprover/lean4:v4.37.1`; `lake-manifest.json` has `"packages": []` |
| 2 | Clean Build & Kernel Check | PASS | `lake build --wfail` from scratch (`.lake` removed first): exit 0, 59 jobs, 0 errors, 0 warnings; `lake env leanchecker --fresh -v FiniteGroupsSylow`: exit 0 ("replaying FiniteGroupsSylow with --fresh") |
| 3 | Axiom & Vacuity | PASS | `lake env lean AxiomAudit.lean` output byte-identical to `axiom_audit.txt` (diff empty, exit 0); totals: 531 public theorems (506 theorems, 25 proof fields), 79 axiom-free, 1973 constants scanned, 0 forbidden axioms, 0 axiom/unsafe/external declarations, 4 compiled helpers; grep across all `.lean`: 0 `sorry`/`admit`/`native_decide`/`unsafe`/`implemented_by`/`extern`/`sorryAx` (only audit-script comments mention these words); key signatures inspected (Lagrange, Cayley, 3 isomorphism theorems, correspondence, orbit-stabilizer, Burnside, class equation, Cauchy, Sylow I/II/III, `simple_A5`, `not_simple_below_60`, `minimal_nonsolvable`, `minimal_simple_nonabelian`, `minimal_lagrangeConverse_failure`, `not_isomorphic_Q8_D4`, `check_sound`, `counting_needed`): all carry genuine, non-vacuous hypotheses and substantive conclusions |
| 4 | Negative Controls | PASS | `lake env lean NegativeControls.lean`: exit 0 with 0 bytes stdout and 0 bytes stderr, meaning every `#guard_msgs` block produced exactly its documented error. The 10 false claims are refused for genuine mathematical reasons (kernel `decide` refutes the false proposition, or a hypothesis proof such as `60 < 60` fails), not by trivial type mismatch; the positive controls (`reason8`, `true1`) confirm the checker accepts the true variants |
| 5 | Python Verifier & Tamper | PASS | `src/`: stdlib-only imports (`json`, `sys`, `itertools`, `math`, `pathlib`), 0 bare `assert`, 0 float literals, 0 shadowed nested loop variables (AST-verified). All 3 modes (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) exit 0 with empty stderr and byte-identical stdout, matching `verifier_receipt.txt` exactly. `lake env lean PrintVerdicts.lean` output byte-identical to `lean_verdicts.txt` (1495 lines): exact 1495/1495 parity across all 48 fault codes. 4 fresh independent mutations on an extra copy, all rejected with exit 1: (a) flipped multiplication-table entry in an accepted kind-1 certificate ("row 375: recorded 0, computed 11"); (b) altered stored necklace count in a kind-5 certificate ("row 1377: recorded 0, computed 51"); (c) dropped one parity row from `lean_verdicts.txt` ("row counts differ"); (d) altered Sylow count in a kind-6 certificate ("Lean rows differ: Parity/Part2.lean") |
| 6 | Prose & External Writing | PASS | `python3 -I -B .../verify_apros_gate.py README.md FINDINGS.md --dupes --strict`: PASS both files, 0 failures, 0 warnings. README/FINDINGS claims independently recomputed and confirmed: 41 composite orders below 60; A_5 class partition 1+15+20+12+12 = 60 with no proper non-trivial divisor-summing sub-union containing 1 (only 1 and 60 occur); every proper divisor of every n < 12 is 1 or a prime power (Sylow I suffices below 12); an exact Python mirror of the `sylowTest` definition reproduces "fails for 30 and 56 only" among the 41 composite orders, with 40 and 42 settling directly |
| 7 | Defect Classification | PASS | No defects found. Counts below. |

## Defect Counts

| Class | Count |
|-------|-------|
| R1_critical | 0 |
| R2_major | 0 |
| R3_minor | 0 |

Informational observations (not defects): (1) `SHA256SUMS` does not list itself,
which is unavoidable self-reference and standard practice; (2) `leanchecker`
must be invoked through `lake env` to locate build artifacts, exactly as the
package README documents; invoking the bare binary outside `lake env` fails to
find oleans, which is an invocation-environment matter, not a package defect.

## Required Hashes (SHA-256)

- `SHA256SUMS`: `4f928c396d689716e3c6bc6e50c95c207a8fb10d77ba5b0b19ef9ee5ccc20a6b`
- `verifier_receipt.txt`: `b6117fab852a9ba94343eabc09739755e57263d24bcab31745178f66a0ccc71f`
- `lean_verdicts.txt`: `9646e992201cb85e47fbfdaa6935c104aa866e1981ab63ff0623e699eff3dde1`
- `axiom_audit.txt`: `a16f034471b502d25bcaae0affabe4893f84b02faedd0fdff219fbfa67449751`

## Cleanup Confirmation

The staging directory `$HOME/.cache/aletheia-snaps/v42_audit/` (including the
deliverable copy and the mutation copy) was removed with `chmod -R u+w` followed
by `rm -rf`; post-cleanup check confirms the path no longer exists. The
read-only original `deliverable/` was verified unmutated after all runs
(`sha256sum -c SHA256SUMS` exit 0, no build artifacts present).
