import Ising.Shared.Anisotropic.NormalForms.NormalRow
import Ising.Shared.Strips.Bonds.BondNormalForm
import Ising.Shared.Anisotropic.NormalForms.Residue

/-!
# The minimal transition amplitudes of a resonant normal form (Lemma `aniso:ends`)

Let `(A, A⁻¹, W')` be any resonant normal form of `M = D exp W₀` through degree `2m`,
`m = 2r - 1` (`combA_IsNormalForm`), and let `|X| = 2r`, `|ν| = m`.

* Only multilinear `ν` can occur: a non-zero coefficient `[c^ν] W'(X, ∅)` has connected support
  and boundary `X`, so `|X| - 1 ≤ |supp ν| ≤ |ν| = |X| - 1`.
* For `ν = 1_B`: in the quotient by the multilinear coefficients of degree `≤ 2m`,
  `exp W₀ = Π` (the kernel of the strip with one variable per bond), and `D Π` has the right
  eigenvector `ψ = D ξ` (`ξ` the formal eigenvector of the strip, eigenvalue `λ`). Hence
  `v = A ψ` satisfies `(D exp W') v ≡ λ v` (`combAN_chain`), and the row argument
  (`combAN_row_residue`) gives `q^r [c^B] W'(X, ∅) = (1 - q^r) [c^B] v_X`. Expanding
  `v_X = Σ_T A(X, T) ψ_T`, every term except `ψ_X` is regular at `ζ` (`A` is regular and the
  coefficients of `ξ` below degree `2r - 1` are regular, `bondXi_seriesRegBelow`), so the value
  at `ζ` is that of `(1 - q^r) [c^B] ξ_X`, which is `Σ_F a_F(ζ)` (`coeff_bondXi_residue`).
* The reverse transition is the same argument for the transposes, with the left eigenvector `ξ`
  of `D Π` and `A⁻¹` in place of `A`; it gives the same value, and `a_F(ζ⁻¹) = a_F(ζ)`
  (`combA_ratEval_inv_bondAmp`).

In particular the value is independent of the choice of the normal form.
-/

open Finset
open scoped Matrix

namespace Ising3D

variable {Ω : Finset Site}

/-! ### The inverse of `A` -/

/-- If `B A = 1`, `A = I + O(c)` and `A` is regular at `ζ`, then `B = I + O(c)` and `B` is
regular at `ζ`. -/
theorem combAN_inv_const_reg {ζ : ℂ} {A B : combA_Mat Ω} (hBA : B * A = 1)
    (hc : ∀ S' S, MvPowerSeries.constantCoeff (A S' S) = if S' = S then 1 else 0)
    (hreg : ∀ S' S, seriesRegAt ζ (A S' S)) :
    (∀ S' S, MvPowerSeries.constantCoeff (B S' S) = if S' = S then 1 else 0) ∧
      ∀ S' S, seriesRegAt ζ (B S' S) := by
  classical
  have hA1 : A.map MvPowerSeries.constantCoeff = 1 := by
    ext S' S
    rw [Matrix.map_apply, hc, Matrix.one_apply]
  have hB1 : B.map MvPowerSeries.constantCoeff = 1 := by
    have := congrArg (fun M ↦ M.map (MvPowerSeries.constantCoeff (R := RatFunc ℚ)
      (σ := Bond))) hBA
    simp only [Matrix.map_mul, hA1, Matrix.mul_one, Matrix.map_one, map_zero, map_one] at this
    exact this
  have hBc : ∀ S' S, MvPowerSeries.constantCoeff (B S' S) = if S' = S then 1 else 0 := by
    intro S' S
    have := congrFun (congrFun hB1 S') S
    rwa [Matrix.map_apply, Matrix.one_apply] at this
  refine ⟨hBc, ?_⟩
  -- regularity by induction on the degree
  suffices h : ∀ n : ℕ, ∀ μ : Bond →₀ ℕ, μ.degree < n → ∀ S' S,
      MvPowerSeries.coeff μ (B S' S) ∈ regAt ζ from
    fun S' S μ ↦ h (μ.degree + 1) μ (Nat.lt_succ_self _) S' S
  intro n
  induction n with
  | zero => intro μ hμ; omega
  | succ n ih =>
    intro μ hμ S' S
    have e := congrArg (fun M : combA_Mat Ω ↦ MvPowerSeries.coeff μ (M S' S)) hBA
    simp only [Matrix.mul_apply, map_sum] at e
    have hsplit : ∀ T, MvPowerSeries.coeff μ (B S' T * A T S) =
        MvPowerSeries.constantCoeff (A T S) * MvPowerSeries.coeff μ (B S' T) +
          ∑ p ∈ (antidiagonal μ).filter (fun p ↦ p.2 ≠ μ),
            MvPowerSeries.coeff p.1 (A T S) * MvPowerSeries.coeff p.2 (B S' T) := by
      intro T
      rw [mul_comm, coeff_mul_eq_constantCoeff_mul_add_sum]
    simp only [hsplit, Finset.sum_add_distrib, hc] at e
    have h1 : ∑ T : combA_State Ω, (if T = S then (1 : RatFunc ℚ) else 0) *
        MvPowerSeries.coeff μ (B S' T) = MvPowerSeries.coeff μ (B S' S) := by
      simp
    rw [h1] at e
    have h2 : MvPowerSeries.coeff μ (B S' S) = MvPowerSeries.coeff μ ((1 : combA_Mat Ω) S' S) -
        ∑ T : combA_State Ω, ∑ p ∈ (antidiagonal μ).filter (fun p ↦ p.2 ≠ μ),
          MvPowerSeries.coeff p.1 (A T S) * MvPowerSeries.coeff p.2 (B S' T) := by
      rw [← e]
      ring
    rw [h2]
    refine Subring.sub_mem _ ?_ (Subring.sum_mem _ fun T _ ↦ Subring.sum_mem _ fun p hp ↦ ?_)
    · rw [Matrix.one_apply]
      split_ifs
      · rw [MvPowerSeries.coeff_one]
        split_ifs
        · exact Subring.one_mem _
        · exact Subring.zero_mem _
      · rw [map_zero]
        exact Subring.zero_mem _
    · obtain ⟨hp, hne⟩ := Finset.mem_filter.mp hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hd : p.1.degree + p.2.degree = μ.degree := by rw [← map_add, hp]
      have h1ne : p.1 ≠ 0 := by
        rintro h0
        rw [h0, zero_add] at hp
        exact hne hp
      have h3 : p.1.degree ≠ 0 := fun h' ↦ h1ne ((Finsupp.degree_eq_zero_iff _).mp h')
      exact Subring.mul_mem _ (hreg T S p.1) (ih p.2 (by omega) S' T)

/-! ### The eigen-relation in the normal form -/

/-- If `A M₀ B ≡ M'` modulo degree `> d`, `B A = 1`, `M₀ = P` on the multilinear coefficients of
degree `≤ d` and `P ψ = λ ψ`, then `M' (A ψ) = λ (A ψ)` on these coefficients. -/
theorem combAN_chain {d : ℕ} {A B M₀ M' P : combA_Mat Ω} {ψ : combA_State Ω → BondSeries}
    {lam : BondSeries} (hBA : B * A = 1) (h : combA_EqModDeg d (A * M₀ * B) M')
    (hM : M₀.map (combAN_sqMk d) = P.map (combAN_sqMk d)) (hP : P *ᵥ ψ = lam • ψ)
    (T : combA_State Ω) :
    combAN_sqMk d ((M' *ᵥ (A *ᵥ ψ)) T) = combAN_sqMk d (lam * (A *ᵥ ψ) T) := by
  have h1 := combAN_map_eq_of_eqModDeg h
  have h2 : (M' * A).map (combAN_sqMk d) = (A * P).map (combAN_sqMk d) := by
    rw [Matrix.map_mul, ← h1, ← Matrix.map_mul, Matrix.mul_assoc (A * M₀) B A, hBA,
      Matrix.mul_one, Matrix.map_mul, hM, ← Matrix.map_mul]
  rw [Matrix.mulVec_mulVec, RingHom.map_mulVec, h2, ← RingHom.map_mulVec,
    ← Matrix.mulVec_mulVec, hP, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

/-- Agreement modulo degree `> d` passes to transposes. -/
theorem combAN_eqModDeg_transpose {d : ℕ} {M N : combA_Mat Ω} (h : combA_EqModDeg d M N) :
    combA_EqModDeg d Mᵀ Nᵀ := fun S' S μ hμ ↦ h S S' μ hμ

/-! ### Expansion of `A ψ` -/

/-- If `A = I + O(c)` is regular at `ζ` and the coefficients of `ψ` below degree `2r - 1` are
regular at `ζ`, then for `|B| = 2r - 1` the coefficient `[c^B] (A ψ)_X` is `[c^B] ψ_X` plus a
function regular at `ζ`. -/
theorem combAN_expand {ζ : ℂ} {r : ℕ} {A : combA_Mat Ω}
    (hc : ∀ S' S, MvPowerSeries.constantCoeff (A S' S) = if S' = S then 1 else 0)
    (hreg : ∀ S' S, seriesRegAt ζ (A S' S)) {ψ : combA_State Ω → BondSeries}
    (hψ : ∀ T, seriesRegBelow ζ (2 * r - 1) (ψ T)) (X : combA_State Ω) {B : Finset Bond}
    (hB : B.card = 2 * r - 1) :
    ∃ ρ ∈ regAt ζ, MvPowerSeries.coeff (bondExp B) ((A *ᵥ ψ) X) =
      MvPowerSeries.coeff (bondExp B) (ψ X) + ρ := by
  classical
  have hterm : ∀ T, ∀ B' ∈ B.powerset, B' ≠ ∅ →
      MvPowerSeries.coeff (bondExp B') (A X T) *
        MvPowerSeries.coeff (bondExp (B \ B')) (ψ T) ∈ regAt ζ := by
    intro T B' hB' hne
    have hs := Finset.sdiff_ssubset (Finset.mem_powerset.mp hB')
      (Finset.ne_empty_iff_nonempty.mp hne)
    have hlt := Finset.card_lt_card hs
    refine Subring.mul_mem _ (hreg X T _) (hψ T _ ?_)
    rw [degree_bondExp]
    omega
  refine ⟨MvPowerSeries.coeff (bondExp B) ((A *ᵥ ψ) X) -
    MvPowerSeries.coeff (bondExp B) (ψ X), ?_, by ring⟩
  rw [combAN_coeff_mulVec, ← Finset.add_sum_erase _ _ (Finset.mem_univ X),
    ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset B), combAN_coeff_bondExp_empty, hc,
    ite_eq_left rfl, one_mul, Finset.sdiff_empty, add_assoc, add_sub_cancel_left]
  refine Subring.add_mem _ (Subring.sum_mem _ fun B' hB' ↦ ?_)
    (Subring.sum_mem _ fun T hT ↦ Subring.sum_mem _ fun B' hB' ↦ ?_)
  · exact hterm X B' (Finset.mem_of_mem_erase hB') (Finset.ne_of_mem_erase hB')
  · by_cases hB'0 : B' = ∅
    · subst hB'0
      rw [combAN_coeff_bondExp_empty, hc, ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hT)),
        zero_mul]
      exact Subring.zero_mem _
    · exact hterm T B' hB' hB'0

/-! ### The tree sum -/

open Classical in
/-- The coefficient of `c^ν` in `Σ_J a_J(z) c^J` is the sum of `a_F(z)` over the all-odd
spanning trees `F ⊆ 𝔅` of `S` with `1_F = ν`. -/
theorem combAN_coeff_treeResidue (𝔅 : Finset Bond) (z : ℂ) (S : Finset Site)
    (ν : Bond →₀ ℕ) : (treeResidue 𝔅 z S).coeff ν =
      ∑ F ∈ 𝔅.powerset.filter (fun F ↦ IsOddSpanTree F S ∧ bondExp F = ν),
        ratEval z (bondAmp F) := by
  rw [treeResidue, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [← Finset.filter_filter]
  simp only [Finset.sum_filter]

/-! ### Assembly -/

/-- A coefficient with connected support and boundary `D` involves at least `|D| - 1` bonds. -/
theorem combAN_card_bdry_le_card_support {ν : Bond →₀ ℕ}
    (hc : bondConnects ν.support (sitesOf ν.support)) :
    (combA_bdry ν).card ≤ ν.support.card + 1 :=
  (Finset.card_le_card (combAN_bdry_subset_sitesOf ν)).trans (card_le_of_bondConnects hc)

/-- In degree `2r - 1`, the transitions between the empty state and a state `X` of `2r` sites
of a graded, resonant, connected matrix vanish at non-multilinear exponents. -/
theorem combAN_coeff_eq_zero_of_not_sq {r : ℕ} {W : combA_Mat Ω} (h : combAN_GRC r W)
    {X : combA_State Ω} (hX : (X : Finset Site).card = 2 * r) {ν : Bond →₀ ℕ}
    (hν : ν.degree = 2 * r - 1) (hsq : ν ≠ bondExp ν.support) :
    MvPowerSeries.coeff ν (W X (combA_vac Ω)) = 0 ∧
      MvPowerSeries.coeff ν (W (combA_vac Ω) X) = 0 := by
  have key : ∀ {S' S : combA_State Ω}, MvPowerSeries.coeff ν (W S' S) ≠ 0 →
      combA_bdry ν = X → False := by
    intro S' S hne hbd
    have h1 := combAN_card_bdry_le_card_support (h.connected _ _ ν hne)
    have h2 := combAN_card_support_le_degree ν
    rw [hbd, hX] at h1
    exact hsq (eq_bondExp_support_of_degree_eq (by omega))
  have hvac : ((combA_vac Ω : combA_State Ω) : Finset Site) = ∅ := rfl
  refine ⟨?_, ?_⟩
  · by_contra hne
    have hg := h.grading _ _ ν hne
    have hsd : symmDiff (∅ : Finset Site) (combA_bdry ν) = combA_bdry ν := by simp
    rw [hvac, hsd] at hg
    exact key hne hg.symm
  · by_contra hne
    have hg := h.grading _ _ ν hne
    rw [hvac] at hg
    exact key hne (symmDiff_eq_bot.mp hg.symm).symm

/-- The constant term of `(A ψ)_∅` is that of `ψ_∅` when `A = I + O(c)`. -/
theorem combAN_constantCoeff_mulVec {A : combA_Mat Ω}
    (hc : ∀ S' S, MvPowerSeries.constantCoeff (A S' S) = if S' = S then 1 else 0)
    (ψ : combA_State Ω → BondSeries) (S : combA_State Ω) :
    MvPowerSeries.constantCoeff ((A *ᵥ ψ) S) = MvPowerSeries.constantCoeff (ψ S) := by
  simp [Matrix.mulVec, dotProduct, map_sum, hc]

/-- The final evaluation: if `w = (1 - q^r) ξ + c (1 - q^r) ρ` with `(1 - q^r) ξ`, `c`, `ρ`
regular at `ζ`, then `w(ζ) = ((1 - q^r) ξ)(ζ)`. -/
theorem combAN_ratEval_eq {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) {w ξ ρ c : RatFunc ℚ}
    (hξ : (1 - (RatFunc.X : RatFunc ℚ) ^ r) * ξ ∈ regAt ζ) (hρ : ρ ∈ regAt ζ)
    (hc : c ∈ regAt ζ)
    (h : w = (1 - (RatFunc.X : RatFunc ℚ) ^ r) * ξ + c * ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * ρ)) :
    ratEval ζ w = ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * ξ) := by
  have h0 := one_sub_X_pow_mul_mem_regAt_and_ratEval_eq_zero hζ hρ
  rw [h, ratEval_add hξ (Subring.mul_mem _ hc h0.1), ratEval_mul hc h0.1, h0.2, mul_zero,
    add_zero]

open Classical in
/-- **Minimal transition amplitudes (Lemma `aniso:ends`).** In any resonant normal form, the
coefficient of `c^ν` (`|ν| = 2r - 1`) of the transition from the empty state to a state `X` of
`2r` sites, evaluated at `ζ`, is `Σ_F a_F(ζ)` over the all-odd spanning trees `F ⊆ 𝔅` of `X`
with `1_F = ν`; for the reverse transition `a_F(ζ)` is replaced by `a_F(ζ⁻¹)`. -/
theorem combAN_minimal_transition {ζ : ℂ} {r : ℕ} (hr : 2 ≤ r) (hζ : IsPrimitiveRoot ζ r)
    (Ω : Finset Site) (𝔅 : Finset Bond) (h𝔅 : 𝔅 ⊆ bonds Ω) (A B W : combA_Mat Ω)
    (hW : combA_IsNormalForm ζ r Ω 𝔅 A B W) (X : combA_State Ω)
    (hX : (X : Finset Site).card = 2 * r) (ν : Bond →₀ ℕ) (hν : ν.degree = 2 * r - 1) :
    ratEval ζ (MvPowerSeries.coeff ν (W X (combA_vac Ω))) =
        ∑ F ∈ 𝔅.powerset.filter (fun F ↦ IsOddSpanTree F X ∧ bondExp F = ν),
          ratEval ζ (bondAmp F) ∧
      ratEval ζ (MvPowerSeries.coeff ν (W (combA_vac Ω) X)) =
        ∑ F ∈ 𝔅.powerset.filter (fun F ↦ IsOddSpanTree F X ∧ bondExp F = ν),
          ratEval ζ⁻¹ (bondAmp F) := by
  obtain ⟨-, hBA, hAc, hAreg, hWn, hEq⟩ := hW
  have hgrc := combAN_grc_of_isResonantNormal hWn
  have hr1 : 1 ≤ r := by omega
  have hrev : ∑ F ∈ 𝔅.powerset.filter (fun F ↦ IsOddSpanTree F X ∧ bondExp F = ν),
      ratEval ζ⁻¹ (bondAmp F) =
        ∑ F ∈ 𝔅.powerset.filter (fun F ↦ IsOddSpanTree F X ∧ bondExp F = ν),
          ratEval ζ (bondAmp F) :=
    Finset.sum_congr rfl fun F hF ↦
      (combA_ratEval_inv_bondAmp hζ (Finset.mem_filter.mp hF).2.1 hX).2
  rw [hrev]
  by_cases hsq : ν = bondExp ν.support
  swap
  · have hz := combAN_coeff_eq_zero_of_not_sq hgrc hX hν hsq
    have hR : ∑ F ∈ 𝔅.powerset.filter (fun F ↦ IsOddSpanTree F X ∧ bondExp F = ν),
        ratEval ζ (bondAmp F) = 0 := by
      refine Finset.sum_eq_zero fun F hF ↦ absurd ?_ hsq
      have he := (Finset.mem_filter.mp hF).2.2
      rw [← he, support_bondExp]
    rw [hz.1, hz.2, ratEval_zero, hR]
    exact ⟨rfl, rfl⟩
  obtain ⟨Bs, rfl⟩ : ∃ Bs, ν = bondExp Bs := ⟨_, hsq⟩
  have hBs : Bs.card = 2 * r - 1 := by rw [← degree_bondExp]; exact hν
  rw [← combAN_coeff_treeResidue]
  have hresξ := coeff_bondXi_residue hζ 𝔅 X.2 hX (μ := bondExp Bs)
    (by rw [degree_bondExp]; omega)
  rw [← hresξ.2]
  -- common data
  have hXv : X ≠ combA_vac Ω := fun h ↦ by
    have := congrArg (fun S : combA_State Ω ↦ (S : Finset Site).card) h
    simp only [combA_vac, Finset.card_empty] at this
    omega
  have hkX : (X : Finset Site).card / 2 = r := by omega
  have hd : 1 ≤ 2 * (2 * r - 1) := by omega
  have hdeg_ν : (bondExp Bs).degree + 1 = 2 * r := by rw [degree_bondExp]; omega
  have hM : (combA_diagD Ω * combA_expTrunc (combA_W0 Ω 𝔅) (2 * (2 * r - 1))).map
      (combAN_sqMk (2 * (2 * r - 1))) =
      (combA_diagD Ω * combAN_Pi Ω 𝔅).map (combAN_sqMk (2 * (2 * r - 1))) := by
    rw [Matrix.map_mul, combAN_map_expTrunc_W0 h𝔅, ← Matrix.map_mul]
  set E := combA_expTrunc W (2 * (2 * r - 1)) with hE
  have hM' : ∀ T T', (combA_diagD Ω * E) T T' =
      MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ ((T : Finset Site).card / 2)) * E T T' := by
    intro T T'
    simp only [combA_diagD, Matrix.diagonal_mul]
  have hET : combA_expTrunc Wᵀ (2 * (2 * r - 1)) = Eᵀ := combAN_expTrunc_transpose W _
  have hgrcT := combAN_grc_transpose hgrc
  have hXq : (RatFunc.X : RatFunc ℚ) ^ r ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have hqinv : ((RatFunc.X : RatFunc ℚ) ^ r)⁻¹ ∈ regAt ζ := inv_mem_regAt (by
    rw [ratEval_pow (X_mem_regAt ζ), ratEval_X, hζ.pow_eq_one]
    exact one_ne_zero)
  refine ⟨?_, ?_⟩
  · -- the forward transition
    have hchain := combAN_chain hBA hEq hM (combAN_DPi_mulVec Ω 𝔅)
    have hrow := combAN_row_residue hr1 (N := combA_diagD Ω * E)
      (v := A *ᵥ combAN_psi Ω 𝔅) (lam := bondLam Ω 𝔅)
      (fun T T' hn ↦ by rw [hM', hE, combAN_expTrunc_eq_zero hgrc _ hn, mul_zero])
      (fun T hT μ hμ ↦ by
        rw [hM', MvPowerSeries.coeff_C_mul, combAN_coeff_expTrunc_vac_lt hgrc _ hT hμ, mul_zero])
      (fun T T' ↦ by
        rw [hM', map_mul, MvPowerSeries.constantCoeff_C,
          combAN_constantCoeff_expTrunc hgrc.noConst]
        split_ifs <;> simp)
      (constantCoeff_bondLam Ω 𝔅)
      (by
        rw [combAN_constantCoeff_mulVec hAc]
        simp [combAN_psi, combA_vac, bondXi_empty])
      (fun T B' hB' ↦ combAN_sqMk_eq_iff.mp (hchain T) B' (by omega)) hX hBs
    rw [hM', MvPowerSeries.coeff_C_mul, combAN_coeff_expTrunc_vac_eq hgrc hd hXv hdeg_ν,
      hkX] at hrow
    obtain ⟨ρ, hρ, hexp⟩ := combAN_expand hAc hAreg (r := r) (ψ := combAN_psi Ω 𝔅)
      (fun T μ hμ ↦ by
        rw [combAN_psi, MvPowerSeries.coeff_C_mul]
        exact Subring.mul_mem _ (Subring.pow_mem _ (X_mem_regAt ζ) _)
          (bondXi_seriesRegBelow hζ Ω 𝔅 T μ hμ)) X hBs
    rw [hexp, combAN_psi, MvPowerSeries.coeff_C_mul, hkX] at hrow
    refine combAN_ratEval_eq hζ hresξ.1 hρ hqinv ?_
    field_simp
    linear_combination -hrow
  · -- the reverse transition
    have hEqT : combA_EqModDeg (2 * (2 * r - 1))
        (Bᵀ * (combA_diagD Ω * combA_expTrunc (combA_W0 Ω 𝔅) (2 * (2 * r - 1)))ᵀ * Aᵀ)
        (combA_diagD Ω * E)ᵀ := by
      have := combAN_eqModDeg_transpose hEq
      rwa [Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.mul_assoc] at this
    have hATBT : Aᵀ * Bᵀ = 1 := by rw [← Matrix.transpose_mul, hBA, Matrix.transpose_one]
    have hMT : (combA_diagD Ω * combA_expTrunc (combA_W0 Ω 𝔅) (2 * (2 * r - 1)))ᵀ.map
        (combAN_sqMk (2 * (2 * r - 1))) =
        (combA_diagD Ω * combAN_Pi Ω 𝔅)ᵀ.map (combAN_sqMk (2 * (2 * r - 1))) := by
      rw [Matrix.transpose_map, hM, ← Matrix.transpose_map]
    have hchain := combAN_chain hATBT hEqT hMT (combAN_DPi_transpose_mulVec Ω 𝔅)
    obtain ⟨hBc, hBreg⟩ := combAN_inv_const_reg hBA hAc hAreg
    have hBTc : ∀ S' S, MvPowerSeries.constantCoeff (Bᵀ S' S) = if S' = S then 1 else 0 := by
      intro S' S
      rw [Matrix.transpose_apply, hBc]
      by_cases h : S' = S
      · simp [h]
      · simp [h, Ne.symm h]
    have hNT : ∀ T T', (combA_diagD Ω * E)ᵀ T T' =
        MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ ((T' : Finset Site).card / 2)) * E T' T := by
      intro T T'
      rw [Matrix.transpose_apply, hM']
    have hvac : ((combA_vac Ω : combA_State Ω) : Finset Site) = ∅ := rfl
    have hNvac : ∀ T, (combA_diagD Ω * E)ᵀ T (combA_vac Ω) =
        combA_expTrunc Wᵀ (2 * (2 * r - 1)) T (combA_vac Ω) := by
      intro T
      rw [hNT, hET, Matrix.transpose_apply, hvac]
      simp
    have hrow := combAN_row_residue hr1 (N := (combA_diagD Ω * E)ᵀ)
      (v := Bᵀ *ᵥ combAN_phi Ω 𝔅) (lam := bondLam Ω 𝔅)
      (fun T T' hn ↦ by
        rw [hNT, hE, combAN_expTrunc_eq_zero hgrc _ (fun h ↦ hn (combAN_res_symm h)), mul_zero])
      (fun T hT μ hμ ↦ by rw [hNvac, combAN_coeff_expTrunc_vac_lt hgrcT _ hT hμ])
      (fun T T' ↦ by
        rw [hNT, map_mul, MvPowerSeries.constantCoeff_C,
          combAN_constantCoeff_expTrunc hgrc.noConst]
        by_cases h : T = T'
        · subst h
          simp
        · simp [h, Ne.symm h])
      (constantCoeff_bondLam Ω 𝔅)
      (by
        rw [combAN_constantCoeff_mulVec hBTc]
        simp [combAN_phi, combA_vac, bondXi_empty])
      (fun T B' hB' ↦ combAN_sqMk_eq_iff.mp (hchain T) B' (by omega)) hX hBs
    rw [hNvac, combAN_coeff_expTrunc_vac_eq hgrcT hd hXv hdeg_ν, Matrix.transpose_apply] at hrow
    obtain ⟨ρ, hρ, hexp⟩ := combAN_expand hBTc (fun S' S ↦ hBreg S S') (r := r)
      (ψ := combAN_phi Ω 𝔅) (fun T ↦ bondXi_seriesRegBelow hζ Ω 𝔅 T) X hBs
    rw [hexp, combAN_phi] at hrow
    refine combAN_ratEval_eq hζ hresξ.1 hρ (Subring.one_mem _) ?_
    linear_combination -hrow

end Ising3D
