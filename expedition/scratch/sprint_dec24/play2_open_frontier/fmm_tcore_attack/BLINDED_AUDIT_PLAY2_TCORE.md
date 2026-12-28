# Blinded 7-Gate Audit — Rank 17 of the Fixed `⟨4,4,4⟩` Remainder Core `T_core`

## VERDICT: PASS

R1 (leak/secret/host-path/internal-ID scan) = 0 hits. R2 (independent mathematical
verification) = 0 discrepancies. All 7 gates passed. `deliverable/` remained
read-only throughout: `sha256sum -c SHA256SUMS` reported 27/27 OK before and after
every run, with zero `__pycache__`, `.pyc`, or symlink artifacts created.

| Gate | Result | Evidence |
|---|---|---|
| 1 — Manifest & file hygiene | PASS | 27/27 SHA256 OK (before and after); 27 files = 27 manifest entries (1:1 census); 0 `__pycache__`/`.pyc`/symlinks; 0 weight files; 0 bare `assert` in any Python file |
| 2 — Leak/secret/host-path scan (R1) | PASS | 0 hits across every file for all 24 patterns (`/home/`, `shahid`, `hf_`, `ghp_`, `sk-`, `AIza`, em/en dashes, `Track S`, `EXP-Q`, `KG-`, `SOP-`, `CS-`, `AUDIT-`, `LPI-`, `PLAY1/2/3`, `ASTRA`, `OPUS`, `CODEX`, `CLAUDE`, `sprint_dec24`, `expedition`, `open_frontier`, `../`) — re-run after all executions, still 0 |
| 3 — Prose gate (apros) | PASS | `verify_apros_gate.py --dupes --strict` on `README.md` + `RESULTS.md`: `PASS` both, `0 failure(s), 0 warning(s)` |
| 4 — Zero-shared-code independent verification (R2) | PASS | From-scratch verifier (no imports from `deliverable/src` or `tests`): 45/45 checks PASS (a, b, d) + 11/11 orbit cross-checks PASS (c); details below |
| 5 — Code security & R4 parity | PASS | `tests/verify.py` ends `PASS` (rc=0) in all 3 modes: `-I -B`, `-I -O -B`, `-I -B -W error`, with `PYTHONDONTWRITEBYTECODE=1`; zero asserts exist, so `-O` disables no check; no `__pycache__` created; SHA256 re-verified unchanged |
| 6 — Honest scope | PASS | `RESULTS.md` states the minimum 49 holds *with those 32 products fixed* and that "other choices of the fixed products and unrestricted 4×4 multiplication are outside this lower bound"; "equality over the rationals remains open"; `README.md` scopes the claim to "the remainder after fixing 32 products" |
| 7 — Cleanup & re-verify | PASS | `/tmp/audit_tcore/` deleted; final `sha256sum -c SHA256SUMS`: 27/27 OK, 0 failures |

## Gate 4 detail — independent verification performed (zero shared code)

All checks below were recomputed from raw inputs (`q444.json` reference scheme,
`data/*.json|txt`) by an independently written verifier sharing no code with the
package.

**(a) Exact `T_A` / `T_B` and Smith normal forms.** Rebuilt `T_⟨4,4,4⟩` from the
definition (1 at each `(4i+j, 4j+k, 4k+i)`), split the 48 scheme terms into 32
integral (ternary) + 16 dyadic by denominators, and confirmed
`T_B = T_⟨4,4,4⟩ − T_A` equals the sum of the 16 dyadic outer products exactly
(Brent identity), is integral, and has exactly 1,212 nonzero ambient entries.
`core.json` matches `T_B` restricted through the `structure.json` row selectors on
all 512 entries (170 nonzeros). Exact integer SNF computed from scratch for all
three core flattenings (8×64): diagonal `(1^8)` in every mode. All three ambient
`T_B` flattenings (16×256) have rank exactly 8 over `ℚ` and contain the core
flattening as an exact submatrix (hence a unit 8×8 minor), which forces SNF
`(1^8, 0^8)` — confirming `R_ℤ(T_B) = R_ℤ(T_core)`.

**(b) Witnesses.** `integer17.txt`: 17 lines × 24 exact integers, max |entry| = 2,
no zero blocks; the 17 outer products sum **bit-exact** to `core.json` (512/512
entries). Embedded through the three 16×8 integer matrices, they sum bit-exact to
`T_B` on all 4,096 ambient entries (max |entry| = 2 after embedding), and
`T_A + embedded17 = T_⟨4,4,4⟩` exactly — i.e. 32 + 17 = **49 integer products**
for the full formula with `A` fixed. `ternary18.txt` (18 terms, entries in
{0,±1}) also sums bit-exact to the core; `binary17.txt` equals `integer17` mod 2
and sums to the core mod 2.

**(c) Soundness of the `R_𝔽₂(T_core) ≥ 17` proof.**
- *Contraction census (independent):* all 255 nonzero contractions in each of the
  3 modes over `𝔽₂` recomputed; rank histogram `{4:81, 5:6, 6:96, 8:72}` (rank 7
  absent) in every mode, matching `RESULTS.md`; minimum contraction rank 4.
- *Weight-domination argument (reviewed):* the inequality `|w(x)| ≥ r(x)` is sound
  (each active product contributes at most one rank-1 term to `M(x)`), and the
  case split (some `x` with `|w(x)| = 4`, forcing `r(x) = 4` and a minimal
  4-term factorization, vs. all weights ≥ 5) is exhaustive given `r(x) ≥ 4`.
- *Factorization count (independent):* for each of the 81 rank-4 directions `x`,
  enumerated all 4-subsets of the 15 nonzero column-space vectors: exactly 840
  span (unordered minimal factorizations), total 81 × 840 = **68,040**; for a
  sample `x`, all 840 bases were confirmed to determine unique right vectors
  reconstructing `M(x)`.
- *Orbit reduction (independent, exhaustive differential):* all 357
  representatives in `orbits.json` validated (rank-4 `x`, 4 pairs XORing exactly
  to `M(x)`); all 357 `flags.json` complements validated (7 vectors completing
  `x` to a basis of `𝔽₂⁸`); the 6 symmetry actions in `actions.json` re-derived
  independently (`x → xU`, left mask `→ a·V^{-T}`, right mask `→ bW`, matrices
  inverted over `𝔽₂` from scratch) and a from-scratch BFS confirmed every
  reached node is a valid factorization, the 357 orbits are **disjoint**, and
  their union covers exactly **68,040** distinct `(x, factorization)` pairs — no
  missed symmetry case, no overlap, no off-by-one in the cover count.
- *Support tests (`restrict.cpp` → 30 survivors → `weights.cpp`):* code read line
  by line (bound tables, hyperplane-sum compatibility intervals, 32 bit-pattern
  enumeration per basis vector, prefix-count checkpoints `1, 9, 95, 442, 30378,
  973866, 0`, and the final `12 7` row searches returning 0 for all 30 survivors
  plus the `16 8` weight-≥5 search). These searches were executed and passed
  inside the deliverable's own `tests/verify.py` in all three R4 modes
  ("Binary exclusion passed for minimum weight 4 and for weights at least 5");
  the intersection-search internals of `weights.cpp` were code-reviewed and
  executed but not re-implemented from scratch (time budget), as permitted by the
  audit scope (one clean differential verification of the orbit/support test,
  which the exhaustive orbit BFS above provides).

**(d) Structural spot-checks (independent).** First coordinate slice has rank
exactly 4 over `ℚ` in all three modes. `det0/1/2.json` have exactly 4,542 /
4,566 / 4,689 monomials and each recorded octic polynomial matches a directly
computed `det(Σ xᵢSᵢ)` at 3 random integer points per mode. The dyadic upper
bound was verified directly: the 16 dyadic terms projected through the selectors
sum to the core over `ℚ` (so `R_ℚ(T_core) ≤ 16`), with `QP = I` confirmed in all
modes. `𝔽₃` rank bounds and irreducibility were exercised by the deliverable's own
suite (all passed in 3 modes) and code-reviewed; the `𝔽₂` census underlying the
`𝔽₃` table's minimum-rank-4 claim was independently confirmed.

## Gate 5 detail

`tests/verify.py` imports nothing from `src/` (confirmed by reading it; it uses
only stdlib + two self-compiled C++ checks in an auto-cleaned temp dir *beside*
the package, never inside `deliverable/`). All three R4 modes printed `PASS`
with exit code 0, including scheme/Smith/witness checks, slice censuses,
commutator/Koszul bounds, nuclei/derivation algebra, octic polynomials and
irreducibility, subset censuses (q444: 1, q245: 1, q347: 1023), and the full
binary exclusion. The code contains zero `assert` statements (all checks raise
via `check`/`require`), so `-O` removes nothing — R4 parity is structural, not
assumed. Post-run hygiene: 0 `__pycache__`/`.pyc`, SHA256 27/27 OK.

## Gate 6 detail

`RESULTS.md` headline: "the least integer length **with those 32 products fixed**
is 49. Other choices of the fixed products and unrestricted 4×4 multiplication are
outside this lower bound", plus "Equality over the rationals remains open" and the
`ℚ`/dyadic/`𝔽₃` row of the table showing lower bound 14 (not 17). `README.md`
scopes its claim to "the remainder after fixing 32 products of the supplied 4×4
multiplication formula". Unrestricted integer rank of `⟨4,4,4⟩` is correctly
presented as open.

## Remediation

None required. No gate failed; R1 = 0 and R2 = 0.
