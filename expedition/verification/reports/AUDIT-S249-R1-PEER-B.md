# Round-1 Blinded Audit Report — Pi-Dichotomy Verification Bundle

**Scope:** all 12 files read in full (including the truncated tail of `ChebyshevObstruction.lean`, lines 1342–1576). No files modified.

## VERDICT: **PASS**

## SEVERITY_COUNTS: Critical 0 | High 0 | Medium 1 | Low 3

---

## Criterion 1 — Lean 4.36.0 Constructive Integrity & Non-Vacuity: PASS

- `lake-manifest.json` has `"packages": []` — zero Mathlib/external deps; pure `Init` confirmed by imports (only intra-project).
- No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler` anywhere in the seven `.lean` files (only inside doc comments). `by decide` is kernel-checked `Decidable` reduction, not `native_decide` — legitimate.
- `VerifyAxioms.lean` contains exactly **128 `#print axioms` entries**, matching the receipt's "128 audited theorems" (53 Chebyshev + 39 Polytopes + 23 RootSystems + 11 Leech + 2 Universal = 128).
- Non-vacuity: `UniversalTheorem.lean:82-101` (`nonvacuity_pi_dichotomy`) exhibits both true and false instances of every predicate; no `False → P` degenerate signatures found. All major theorems carry real hypotheses (`hd : d ≥ 2`, `hq : q > 0`, coprimality guards, etc.).
- **Finding 1 (Medium):** `VerifyAxioms.lean:3` header claims "EVERY exported theorem" is audited, but numerous public helper theorems are unprinted (e.g., `ZPhi.add_comm`/`mul_assoc`/`ext` at `ChebyshevObstruction.lean`, `ZPhiSqrt2.mul_comm`/`mul_assoc`/`one_mul`, `ZSqrt2.mul_comm`/`conj_add`/`conj_sub`/`conj_mul`). All are exported (`theorem`, not `private`). The 128-count claim is accurate for the printed set but the "EVERY" overclaim is inaccurate.

## Criterion 2 — Mathematical Exactness: PASS

- `ChebyshevObstruction.lean`: homogenized `chebHom` recurrence, `chebHom_double`/`chebHom_even_eq`, complete deg-1 (`niven_rat_iff`, `p ∈ {-2..2}`) and deg-2 (`niven_sq_rat_iff`, `t² ∈ {0..4}`) Niven iff theorems all correctly stated and proved; rational-square trap `not_piRationalSq_between_consec_ints` (line ~399) implements `k·q < p < (k+1)·q`; `ZPhi` norm `a²+ab−b²` verified against instances (80, 1, −11); `ZPhiSqrt2` reciprocal norm obstruction sound; ordered `ZSqrt2` Galois escape with certified witnesses `monicDeg2Witness = ⟨-1,1⟩` (conj −1−√2 < −2) and `monicDeg4Witness = ⟨3,−1⟩` (conj 3+√2 > 4) — both correct.
- `Polytopes.lean`: d≥3 classification (`{β₄, γ₄, D₄}` on S³ only, 0/5 Platonic, 0 families d≥5), Cuboctahedron A₃ Class I, V₁₂₀ Class II, V₆₀₀/V₇₂₀ Class III with `v720CovRecip_norm = 151` (prime) — all consistent. Covering radii for I/D/V₁₂₀/V₆₀₀/V₇₂₀ are encapsulated as algebraic constants (`icosaDodCovAlpha`, `h4CovAlpha`, `v600PackAlpha`, `v720CovRecip`), not derived in Lean — but the Python verifier derives each from explicit vertex geometry, so the bundle as a whole is grounded.
- `RootSystems.lean`: ADE set `{A₂,A₃,D₄,A₇,D₈,E₈}` Class I; E₆ 3/2, E₇ 4/3 Class II; E₈ deep `t²=2` vs shallow `t=3/2` split; alcove formula `t_cov² = min_k 2m_k²/(A⁻¹)_{kk}` realized via `rfl`-certified Bool checks of explicit Cartan inverses — kernel-computed, exact.
- `LeechDecoupling.lean` / `UniversalTheorem.lean`: Euclidean deep hole `R_cov=√2, π/4` vs spherical shell trap `1 < t² ≤ 3/2 < 2`; degree-9 certificate `f(t)=(2t−1)(20t⁴+12t³−t²−t)²` with `E[f]=5/4368>0` proved in exact integer arithmetic (`certPoly_sphere_expectation_pos`); facet-norm rationality is honestly scoped as a hypothesis of `leech_spherical_cov_pi_defect`, and Class IV emptiness is explicitly scope-limited in the receipt (§1 item 5).

## Criterion 3 — Python Verifier Rigor: PASS

- Pure `Fraction`/`int` arithmetic plus exact `Q5`, `Q25`, `ZSqrt2` classes; self-AST audit (`audit_self_ast`) enforces 0 floats, 0 bare `assert`, 0 `ast.Div`; all checks route through `check_cond` with named codes.
- All 10 R5 controls invoke real verifiers (exact Cartan inversion, norm computation, Galois escape iteration, design-cert evaluation, axiom-output parser) — no synthetic early rejections.
- Explicit `196,560` Leech shell enumeration, `720`-vertex V₇₂₀ bisect_V_E check (1+5 active), E₆/E₇/E₈ explicit root counts (72/126/240) all present; `--static-lean` honestly reports `static_only` / `external_cli_gates_required`.

## Criterion 4 — Prior-Art & Hygiene: PASS (with Low findings)

- N0/N1/N2 tags and all named citations (Niven, Lehmer, Kronecker, Coxeter, Conway–Sloane, Conway–Parker–Sloane, Bannai–Bannai, Fazekas–Levenshtein, Dutour Sikirić–Schürmann–Vallentin) present with honest scope boundaries.
- **Finding 2 (Low):** internal tracking ID `track-s249` appears in `verify_pi_dichotomy.py:6` docstring and `PI_DICHOTOMY_RECEIPT.md:1`.
- **Finding 3 (Low):** no `LICENSE`, `ATTRIBUTION.md`, or SPDX headers in any file.
- **Finding 4 (Low):** receipt §4 claims live `lake build` "14 jobs, 0 warnings" — not re-executed in this audit (no shell execution permitted); treated as unverified-but-uncontradicted.

---

## PROMOTE_TO_F0_AND_UPSTREAM: **YES**
