# FINDINGS — LPI-174 Unilateral Case-4 Möbius Wall Breakthrough & Staged `math0` PR

- **Verdict:** **PASS (BREAKTHROUGH + PR STAGED LOCALLY, NOT PUSHED)** — 4-round live Neon (local) ↔ GPT-6.3 Astra (Codex Cloud thread `6b26eec4-d734-83ea-a39f-3af38fa0416d`) ping-pong broke the unilateral Case-4 Möbius wall (`φ_u(x) = (x+u)/(x+1)`, `u ∉ {0,1}`) via 3 unconditional, uniform-in-`u` pillars bypassing single-place `SlopeClustering`.
- **New Formalized Claims (`UnilateralMobiusCase4.lean`, 21 public theorems, 4,137L, direct over `lsernau/abc-lean` `6b1a33c1`):**
  1. *Any field `K` (`case4_reversed_incidence_injective`, `case4_two_curves_vieta_and_card_le_two`):* Reversed-Cartesian incidences `y(u x + s) = t(x + s)` satisfy `#X * #B * #C ≤ #inc` and exact Vieta multiplicity `s₁ * s₂ = u * x₁ * x₂` (`≤ 2` curves per pair).
  2. *Pillar 1 — Every linearly ordered field `K` (`case4_ordered_unilateral_five_fourths`, `case4_ordered_unilateral_hfold_bootstrap`):* Zero-calculus branch monotonicity gives `n³ / (8(√(2n)+1)) ≤ |A'A'||Y'Y'|`, `(1/24) n^(5/2) ≤ |A'A'||Y'Y'|`, `(1/5) n^(5/4) ≤ max(|A'A'|,|Y'Y'|)`, and uniform-`u`, uniform-`h` (`∀ h ≥ 2`) `(1/400) n^(3 - 2^{-(h-1)}) ≤ |(A')^h||(Y')^h|`, `(1/20) n^(3/2 - 2^{-h}) ≤ max(|(A')^h|,|(Y')^h|)`.
  3. *Pillar 2 — `ℂ` & every number field `K` (`case4_complex_unilateral_thirteen_twelfths`, `case4_numberField_unilateral_thirteen_twelfths`):* Cleared-denominator Möbius pullbacks are exact `ℝ³` affine halfspaces (dual VC-dim `≤ 3`); Sauer–Shelah + recursive nearest-pair insertion (`cut_ordering_variation_le`, zero planar topology) give `(1/30) n^(13/6) / √(log(2n)) ≤ |A'A'||Y'Y'|` and `(1/6) n^(13/12) / (log(2n))^(1/4) ≤ max(|A'A'|,|Y'Y'|)` uniformly in `u` and `[K:ℚ]`.
  4. *Pillar 3 — All number fields, bounded-rank subgroups (`hyperelliptic_isGeneralType_of_separable`, `uniform_hyperelliptic_point_count`, `case4_bounded_rank_quadratic_expansion`, `case4_bounded_rank_multiplicative_energy`, `case4_minus_one_double_exceptional_fiber`):* Direct 3-chart regular-differential `IsGeneralType` for separable deg-5/6 `y² = f(x)` + `Theorems.bombieri_lang_uniform_count` yields `#A'*#B' ≤ e*min(#A',#B') + C*|φ_u(A')*φ_u(B')|` and `E_×(φ_u(A')) ≤ (C+e)*(#A')²` (`C = 5^r₁ 2^r₂ ack 9 (max 6 [K:ℚ] + 1)`, `e = 1 + 1_{u=-1}`), sharp at `u = -1` via `A_N = {±2^i, ±2^{-i}}` (`#A_N = 4N`, both `t ∈ {1,-1}` fibers of size `4N`).
  5. *Honest boundary:* Unrestricted unilateral Case-4 `max(|AA|, |φ_u(A)φ_u(A)|) ≥ c|A|^{2-ε}` over arbitrary sets remains open.
- **Lean 4.36.0 + `leanchecker -v` Receipt (in-place on staged PR):**
  - 4/4 modules (`SharpIteratedExpansion` 9 thms, `StratifiedSubspaceDescent` 15 thms, `MobiusCrossRatioRigidity` 11 thms, `UnilateralMobiusCase4` 21 thms = **56/56 public theorems**, 6,263L total) PASS `lean -DwarningAsError=true` (0 warnings, default heartbeats) and `leanchecker -v`.
  - `#print axioms` 56/56 `⊆ [propext, Classical.choice, Quot.sound]`; 0 forbidden tokens (`sorry|admit|axiom|native_decide|unsafe`, incl. comments).
- **3× R4 Oracle Receipt (`oracle.py`):** Byte-identical PASS under `-I -B`, `-I -O -B`, `-I -B -W error`: `ORACLE_PASS module1=328 module2=84 module3=192 module4=98 total=702`; AST check: 0 bare asserts, 0 floats.
- **Staged `Foundation-0/math0` PR (LOCAL ONLY, NOT PUSHED):**
  - Repo: `/tmp/pr_math0_mobius_subspace` | Branch: `feat/sharp-iterated-expansion-stratified-subspace-descent` | Commit: `d4cba1b88ccef9415b35c938dc52e85910da4d93` (`Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`)
  - Dir: `studies/sharp-expansion-subspace-descent/` (8 files, 0 `.olean`, 0 leaks across commit + all 10 public files; `HEADLINER_ENTRIES.json` 4 valid entries, paired `$`).
- **SHA-256 Manifest:**
  - `DIALOGUE.md`: `f5b1d0cf75fe9ff74147a864add7ee5fdfd0abfdca34f3ffa31c9818ef2642f1`
  - `UnilateralMobiusCase4.lean`: `e9d1ce06b2989543f85c7b56126189d6ae1839b96aaef826dda1b6ae6324470d`
  - `oracle.py`: `e10c4291c6f61fe594236e2bf640b2c342e1cd8168a50b9a29feec3ee187d2ba`
  - `PR_BODY.md`: `ea5fbbfcbdb1aafea5f73f0310a14cd10f6ac2e965c206eb4cc78b273bdf6918`
  - `HEADLINER_ENTRIES.json`: `77f5a71ea1e75429fa48d6521ac6312f375cfec6b40c295ca0a7b3d1611db8ac`
  - Staged `SharpIteratedExpansion.lean`: `b00ea245762f613aae967a49566915a6dc708c12a080aeec0ac57d01aea5317c`
  - Staged `StratifiedSubspaceDescent.lean`: `dc7c19b01a132367d0f3978d1b78ba697ac1bdd90788b9acc07068dd1e944ece`
  - Staged `MobiusCrossRatioRigidity.lean`: `86c51081d680fe86fe6c61e845750942fbfe86a68ef6f293baa3ff632107e76d`
  - Staged `README.md`: `eee6b8000299e39f84aa547434596702a2996e12a4749b0bda3739a83634c660`
