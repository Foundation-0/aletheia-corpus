# Round-1 Blinded Audit Report — Strike-1 Verification Bundle

**Scope:** static full read of all 12 files (Lean 4.36.0, pure `Init`, `lake-manifest.json` `"packages": []` confirmed — zero Mathlib). No files modified; no Lean/Python execution performed in this round (no toolchain available), so verdicts rest on line-by-line inspection.

## VERDICT: **PASS**

## SEVERITY_COUNTS: Critical 0 | High 0 | Medium 1 | Low 3

---

### Criterion 1 — Constructive Integrity & Non-Vacuity: PASS
- Forbidden-token sweep over all 8 Lean files: zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`extern`/`Classical.choice`/`Lean.ofReduceBool`/`Lean.trustCompiler`. All `by_cases`/`if` uses are on decidable `Int`/`Nat` propositions; `decide` is kernel-checked, not in the forbidden list.
- All headline theorem signatures inspected: none vacuous or degenerate (`v720_global_covering_bound_exact` has genuine `nonneg` hypotheses and a disjunctive conclusion; `cauchy_born_zener_eq_one_iff` has `beta ≤ alpha`; obstruction theorems are universally quantified over `q ≥ 1`, `s : Int`).
- **Finding 1 (Medium):** `VerifyAxioms.lean:13-130` prints exactly 113 theorems (I counted: 25 + 27 + 16 + 29 + 16 = 113, matching the receipt), but the receipt (`STRIKE1_RECEIPT.md:14`) claims a "744/744" exhaustive `Lean.collectAxioms` sweep. That sweep is **not present in the bundle**; only the 113 prints are reproducible here. Theorems outside the dependency cone of the 113 are covered only transitively or not at all by in-repo artifacts. Auditability gap, not a soundness hole.

### Criterion 2 — Mathematical Exactness: PASS
- `ZPhi.lean`: full ordered-ring structure for `Z[φ]` and `Z[φ,√2]` (`nonneg_total`, `nonneg_antisymm`, `mul_eq_zero` via norm/conjugate, `two_mul_sq_ne_sq` by mod-2 descent) — all proved, no gaps spotted.
- Part A: 120 vertices (8+16+96), `2I` transitivity via 120-word table, NN bound `≤ 2φ`, kissing 12, `C₅(φ)=-2` vs `C₁₀(φ)=2`, tetra-cell `cos²=(2+3φ)/8` with global Voronoi optimality over all 120 vertices by `decide`, `4y²+2y−11=0`, mod-2 `F₄`-field obstruction, general Gauss-lemma theorem, V600 dual `4y²−2y−11=0`, π/6 duality as an exact algebraic identity. All exact in `Z[φ]`.
- Part B: all-`n` iff-equivalences, quartic decomposition, `D_n` moments `α=4(n−1)`, `β=4`, `A=2/(n−2)=1 iff n=4`; V120 (240/80), 2E₈ (576/192) with analytical spinor odd-moment proof; concrete Golay `G₂₄` → 4096-codeword tree, λ₁=253/λ₂=77 transported by `shift11` to all 24/276 reps, Leech 196,560 = 1,104+97,152+98,304 with α=967,680=3·322,560. Statement-level claims match proofs (odd-moment vanishing for Λ₂₄ is docstring-only, not in the theorem statement — no overclaim).
- Part C: H₄ roots/Cartan, 600-vertex V600, ray Voronoi optimality, 4×4 `M⁽⁰⁾` and 6×6 `M⁽³⁾` entrywise `≥ 0` in `Z[φ,√2]` tight at `W1`, global bound `cos²=(96+121φ+(57+86φ)√2)/604`, quartic `151t⁴+582t³+89t²−1822t−1759=0`, `ψ₁₅₁` with `22·103≡1`. Both §3 scope boundaries (Niven bridge; `Z[φ,√2]` cone vs real cone + Python-side H₄ invariance) are honestly disclosed.

### Criterion 3 — Python Verifier Rigor: PASS
- All checks in exact `int`/`Fraction`/`QPhi`/`QPhiS2`; no bare `assert` (single `require()` gate). **Finding 2 (Low):** one float-based display check remains — `verify_strike1.py:832-833` (`math.degrees(math.acos(math.sqrt(c720_sq.to_float())))` with 1e-12 tolerance); disclosed in receipt §3, verification itself is exact (`C_v720_cos_sq_exact` at :830 is exact).
- All 6 R5 controls are genuine domain inputs hitting real verifiers (D₈/D₃ shells → isotropy validator; monic packing poly → integrality checker; reflected exterior H₄ point → cone bound; +1/604 over-tightening → certificate entry; corrupted Golay row → code validator). No synthetic early rejections.
- 196,560 Leech count verified analytically per shape (I re-derived: 23,552+518,144+425,984=967,680 ✓). `verify_strike1.py` performs no Lean static/live check — it is a genuinely independent oracle, as claimed.

### Criterion 4 — Prior-Art & Hygiene: PASS with findings
- Citations present and correctly scoped (Coxeter, Conway–Sloane, Lehmer, Niven, Conway–Jones, Zener, DGS, Venkov, Bannai–Bannai); N0/N1/N1+/N2-candidate tags honest.
- **Finding 3 (Low):** internal tracking IDs in `STRIKE1_RECEIPT.md:4` (`track-s244-lattice-isotropy-v120-pi-defect/`) and `:68,70` (`track-s224-silistack-600cell-lean`); `STRIKE-1` naming throughout. No `[REDACTED_SECRET:unix_home_path]` or `$HOME` paths in any file content.
- **Finding 4 (Low):** no `LICENSE`, `ATTRIBUTION.md`, or SPDX headers anywhere in the bundle.

---

**PROMOTE_TO_F0_AND_UPSTREAM: YES**
