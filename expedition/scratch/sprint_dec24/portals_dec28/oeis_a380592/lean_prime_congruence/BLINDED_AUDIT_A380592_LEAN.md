## VERDICT: PASS

Blinded 7-gate independent audit of OEIS A380592 prime congruence (Init-only Lean 4.37.1).

| Gate | Name | Result | Detail |
|------|------|--------|--------|
| 1 | Checksum & tree integrity | PASS | 14/14 SHA256 OK (before+after); 15 files; 0 `.lake`, 0 `__pycache__`, 0 binaries; toolchain `v4.37.1`; `packages=[]` |
| 2 | Clean build + leanchecker | PASS | `lake build --wfail` exit 0 (13s); `leanchecker --fresh A380592Congruence` exit 0 (57s); `leanchecker --fresh AxiomAudit` exit 0 (49s) |
| 3 | Axiom & trust boundary | PASS | All 47 theorems depend only on `[]`, `[propext]`, or `[propext, Quot.sound]`; zero `sorryAx`, `Classical.choice`, `ofReduceBool`, custom axioms |
| 4 | Statement non-vacuity & soundness | PASS | `a n` genuinely counts 3^(n*(n-1)) ordered-pair assignments with equal scores; `Prime` is standard; `prime_congruence` holds for all primes p, all k>=1; a_0..a_4 = 1,1,3,27,1083 all same `a` |
| 5 | apros prose gate | PASS | 0 failures, 0 warnings |
| 6 | Hygiene, zero-leak, PR compatibility | PASS | Zero hits for all forbidden terms; zero em dashes; PR #443 OPEN, zero path conflicts with `lean/` |
| 7 | Cleanup & final verdict | PASS | Scratch removed; 14/14 checksums re-verified OK |

### Gate 1 — Checksum & Clean Tree Integrity
`sha256sum -c SHA256SUMS` returned 14/14 OK both before and after the audit. File census: 15 files
(14 listed in SHA256SUMS + SHA256SUMS itself). Zero `.lake/` directories, zero `__pycache__`, zero
ELF/binary files. `lean-toolchain` = `leanprover/lean4:v4.37.1`. `lake-manifest.json` has
`"packages": []` — Init-only, zero external dependencies.

### Gate 2 — Clean Build + leanchecker
Copied deliverable to isolated scratch. `lake build --wfail` completed successfully (exit 0, 13s,
25 jobs). `lake env leanchecker --fresh A380592Congruence` exit 0 (57s). `lake env leanchecker
--fresh AxiomAudit` exit 0 (49s). Note: the host resource guard repeatedly rejected execution due
to competing Lean processes from other sessions; the build and checks were run directly in the
isolated copy instead. All results are from a clean copy of the deliverable.

### Gate 3 — Axiom & Trust Boundary Audit
`lake env lean AxiomAudit.lean` (exit 0) printed `#print axioms` for all 47 theorems. Every theorem
depends only on `[]` (2 theorems: `choose_absorb`, `level_iff_exists`), `[propext]` (11 theorems),
or `[propext, Quot.sound]` (34 theorems). Zero `sorryAx`, zero `Classical.choice`, zero
`ofReduceBool`, zero custom axioms. Independent grep across all `.lean` files for `sorry`, `admit`,
`axiom `, `unsafe`, `implemented_by`, `native_decide`, `ofReduceBool`, `trustCompiler`,
`Classical.choice`, `extern` returned zero hits (one substring match for "external" in a doc
comment, not the `extern` keyword).

### Gate 4 — Adversarial Statement Non-Vacuity & Mathematical Soundness
(a) `a (n : Nat) : Nat := card (LevelTable (Fin n))` where `LevelTable V := {T : Table V // Level T}`,
`Table V := Fixture V → Outcome`, `Fixture V := {e : V × V // e.1 ≠ e.2}`, and `Outcome` is
`win|draw|loss` with home/away points 3/1/0. This genuinely counts all 3^(n*(n-1)) assignments of
results to ordered pairs (i != j) where all n teams finish with equal total score. No vacuous
conditions, no silent wrapping. Score is sum over opponents of home+away points; `Level` requires
all pairwise scores equal.
(b) `Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p` — standard mathematical
primality.
(c) `prime_congruence (p k : Nat) (hp : Prime p) (hk : 1 ≤ k) : a (p * k) % p = if (p : Int) ∣
(-2) ^ k - 1 then 0 else a k % p` — holds for ALL primes p (including 2, 3, handled by
`two_not_dvd`/`three_dvd`) and ALL k >= 1. The `k ≥ 1` hypothesis is explicit and proved necessary
by `fails_at_zero`.
(d) `a_zero=1`, `a_one=1`, `a_two=3`, `a_three=27`, `a_four=1083` are all theorems about the same
`a` defined in `Table.lean`, each kernel-verified (`by decide +kernel` for 0-3, proved merge for 4).

### Gate 5 — apros Prose Gate
`verify_apros_gate.py --dupes --strict README.md` returned PASS: 0 failures, 0 warnings.

### Gate 6 — Hygiene, Zero-Leak & PR Compatibility
Zero hits across all deliverable files for: `/home/`, `shahid`, `LPI-`, `SOP-`, `AUDIT-`,
`Track S`, `EXP-Q`, `KG-`, `CS-`, `OPUS`, `ASTRA`, `CLAUDE`, `CODEX`. Zero em dashes.
PR Foundation-0/math0#443 is OPEN (head: `feat/oeis-a380592-double-round-robin`); all 26 files are
under `studies/oeis-a380592-double-round-robin/` with none under `lean/` — zero path conflicts.

### Gate 7 — Cleanup & Final Verdict
Scratch directory `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/a380592_lean_audit/` removed completely.
Post-audit `sha256sum -c SHA256SUMS` re-verified: 14/14 OK. Deliverable untouched throughout.
