# Blinded Independent Read-Only Sharpness Audit — General-q Projective Incidence & Matroid Representability (`Foundation-0/math0`, `palomar/q-incidence-matroid`)

- **Date (UTC):** 2026-12-15
- **Auditor:** EU independent read-only peer (`vibe` / `mistral-large-4-0`, `--thinking low`, `--read-only`, `read_file` only, zero bash, blinded prompt with zero model/vendor/tier/CLI names)
- **Target Snapshot:** Clean read-only snapshot of `Foundation-0/math0` branch `palomar/q-incidence-matroid` (`studies/general-q-incidence-spectral-matroid-certs/`, 21 theorems in `Challenge.lean` / `Solution.lean`, pure-Init Lean `v4.36.0`)
- **Elapsed:** `67.8s` (`rc=0`)
- **Verdict:** `PASS_WITH_MINOR_NOTES` (0 blocking issues)
- **Post-Audit Disposition:** Minor Note 1 (`README.md` parenthetical claiming pairwise projective distinctness of `p, q, r` beyond `p, q, r ≠ ⟨0,0,0⟩`) fixed immediately before commit/push; Minor Note 2 (`oddPrimeExclusion` proving the stronger modulus `n + 3 ≥ 3` exclusion) already honestly disclosed in `README.md` & `formalization.yaml` while preserving the original declaration name from `Foundation-0/math0#101`; Minor Note 3 (`887` non-`.injEq` zero-axiom declarations / `9` unused compiler-synthesised `*.injEq` lemmas) verified dynamically by `scripts/check.sh` Step 4.

---

All 14 files read. Here is the audit report.

---

# Audit Report: `general-q-incidence-spectral-matroid-certs`

## 1. Vacuous binders & hidden traps

All 21 theorems in `Challenge.lean` (lines 187–290) and all definitions (lines 19–184) were checked individually:

- **`HasGram`** (Challenge.lean:53-54) carries the index guard `i < n` — the unbounded-index vacuity is fixed; vacuous only in the standard `n = 0` case.
- **`Indicator`** (line 58) also guards `i < n`. **`Six`/`Bases`/`Hexagon`** are `Prop` structures over `det`/`Invertible` — no degenerate quantification. **`Realizes`** (line 166) quantifies over an explicit `Seven R`, so its hypotheses are satisfiable only with a genuine 7-tuple.
- **`Laws`** (lines 61-86) is a full commutative-unital-ring class plus the `lift : Int → R` homomorphism; **`FieldUnits`** (line 113) requires `1 ≠ 0`; **`KernelAt`** (line 120) correctly handles `p = 0` (char 0). No unintended typeclass assumptions — only the explicitly listed `[Add/Mul/Neg/OfNat]` instances.
- Each theorem's hypotheses are consistent: `generalMixing`/`projectiveModes` are instantiated by the `HasGram 7 N 2 1` Fano witness (`NonVacuity.lean:34-130`); `pappus`/`nonPappus` hypotheses are instantiated by the integer hexagon (`NonVacuity.lean:540-560`). `directSumObstruction`, `charZeroExclusion`, `oddPrimeExclusion` derive `False` from jointly unsatisfiable hypotheses — that is the intended content, not vacuity.

**No vacuity or hidden-trap issues found.**

## 2. Non-vacuity & sharpness witnesses

- `Cert.fanoPlaneGramWitness` (Challenge.lean:166-170): explicit `fanoMat` 7×7 {0,1} matrix with full kernel-checked `HasGram`/`3-regularity`/`{0,1}` proofs (`NonVacuity.lean:34-160`), plus three boundary identities, all arithmetically correct (`geo q 1 = 1`; `geo (-1) 3 = 1`; `geo 0 2 = 1`).
- `Cert.matroidFieldWitnesses` (Challenge.lean:243-249): concrete `F2`/`F3` inductives with complete `Laws`/`FieldUnits`/`KernelAt` instances (`NonVacuity.lean:164-520`), and the second conjunct's `w.a ≠ 0 ∧ Six … ∧ det p q r = 0` over `F3` genuinely demonstrates the 28-basis guards are necessary.
- `Cert.pappusNonvacuity` (Challenge.lean:281-290): integer hexagon with all seven minors ±1 (witnesses `⟨-1, rfl⟩`/`⟨1, rfl⟩` in `NonVacuity.lean:553-555`), nonzero `p,q,r`, plus the 8-equation/`det p q r ≠ 0` counterexample showing the minor guards cannot be dropped.

All three witnesses are genuine and match the strength claimed.

## 3. Prose-to-statement fidelity & novelty disclosure

- All 21 `alignment.statements` entries in `formalization.yaml` correspond one-to-one to Lean statements; `status.scope` and `fidelity.divergences` honestly disclose the abstract-`HasGram` (no general PG(t+1,q) construction), pure-`Init` ring interface, missing rank-6 direct-sum type, and the `propext` comparator workaround. Novelty is explicitly disclaimed ("no claim of mathematical priority").
- **Minor mismatch:** study `README.md:63` says the Pappus witness has "nonzero (and pairwise projectively distinct) intersection points p, q, r", but the formal statement (Challenge.lean:284-286) requires only `p,q,r ≠ ⟨0,0,0⟩` — pairwise projective distinctness is not stated or proved.
- "887 kernel declarations / 9 injEq lemmas" (README.md:76, formalization.yaml scope) are dynamic counts not statically verifiable in a read-only audit; they are plausible but unverified here.

## 4. Pure-Init review surface & parity

- `Challenge.lean`: 296 lines ≤ 300, 12 129 bytes ≤ 32 KiB, zero `import` lines, `module` header present. Definition block (lines 1–188) is textually identical to `QIncidenceMatroid/Defs.lean` (188 lines). All 21 theorem signatures in `Challenge.lean` match `Solution.lean` verbatim, each delegating to `QIncidenceMatroid.Proofs.*_proof`.

## 5. Soundness & hygiene

- `sorry` appears only as the 21 `:= by sorry` in `Challenge.lean`; `native_decide`, `axiom`, `set_option`, `opaque`, `unsafe` absent from all read `.lean` files (proofs use `decide +kernel` kernel reduction, which is sound). Every `.lean` file read begins with the `module` header after the license comment.

## 6. Verification script & CI contracts

- `scripts/check.sh` derives the expected theorem count dynamically from `comparator.json` (no hardcoded 21), enforces the ≤300-line/≤32 KiB surface, byte-compares the `Defs.lean` prefix, checks 4-file name alignment, runs `#print axioms` (requiring literal `[]`) plus an in-Lean kernel-environment parity and zero-axiom traversal, `leanchecker --fresh`, 3-mode Python and C11 (O3 + ASan/UBSan) verification. No path mismatches.
- `.github/workflows/ci.yml` and `palomar-preflight.yml` use consistent paths: `project_path`, `comparator_config_path`, `formalization_metadata_path` all point at `studies/general-q-incidence-spectral-matroid-certs/...`. No gaps found in kernel/axiom/Python/C11 coverage.

## 7. Licensing & metadata cleanliness

- Apache-2.0 stated consistently (root `README.md:15`, study `README.md:81`, `formalization.yaml` `license: "Apache-2.0"`); copyright headers on every `.lean` file; no host paths or stray internal IDs; citations (Oxley 2011, Alon–Chung 1988, Haemers 1995, Dembowski 1968, Richter-Gebert 2011) are accurate classical references; the `PalomarSubmission@e54accd4` / commit `d8058dd8…` references are public registry/commit identifiers, properly disclosed as provenance.

---

## Blocking Issues

None.

## Minor / Polish Notes

1. Study `README.md:63` overclaims "pairwise projectively distinct" for the `pappusNonvacuity` witness; the Lean statement only proves nonzero `p,q,r` (Challenge.lean:284-286).
2. `oddPrimeExclusion` actually excludes all integer moduli `n+3 ≥ 3`, not only odd primes — disclosed in prose but the theorem name is narrower than its content.
3. The "887 kernel declarations / 9 injEq" counts are unverifiable without executing Lean; all other counts (21 theorems, 296 lines, 12 KiB) check out statically.

**VERDICT: PASS_WITH_MINOR_NOTES**
