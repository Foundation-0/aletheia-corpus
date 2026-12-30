import Mathlib
import ZilberPink.Siegel.SizeStatements
import ZilberPink.Siegel.WeaklySpecial.ComplexStructure
import ZilberPink.Siegel.WeaklySpecial.SymplecticAction
import ZilberPink.Siegel.WeaklySpecial.RealSpan
import ZilberPink.Siegel.WeaklySpecial.TraceProjector
import ZilberPink.Siegel.WeaklySpecial.DomainsThroughPoint
import ZilberPink.Siegel.WeaklySpecial.RationalTransport
import ZilberPink.Siegel.WeaklySpecial.ReducedFormSize
import ZilberPink.Siegel.WeaklySpecial.BoundedIntegralMatrices
import ZilberPink.Siegel.WeaklySpecial.CentraliserAdjoint
import ZilberPink.Siegel.WeaklySpecial.FiniteAlgebras

set_option autoImplicit false
namespace SiegelZilberPink
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private lemma toR_toQ (M : Mat g ℤ) : toR (toQ M) = intMatrixToReal M := by
  ext i j; simp [toR, toQ, intMatrixToReal]

private lemma intMatrixToReal_mul (A B : Mat g ℤ) : intMatrixToReal (A * B) = intMatrixToReal A * intMatrixToReal B := by
  ext i j; simp [intMatrixToReal, Matrix.mul_apply]

private lemma toQ_mul (A B : Mat g ℤ) : toQ (A * B) = toQ A * toQ B := by
  ext i j; simp [toQ, Matrix.mul_apply]

private lemma ratMatrixToReal_map_mul (A B : Mat g ℚ) : toR (A * B) = toR A * toR B := by
  ext i j; simp [toR, Matrix.mul_apply]

private lemma intMatrixToReal_one : intMatrixToReal (1 : Mat g ℤ) = 1 := by
  ext i j; simp [intMatrixToReal, Matrix.one_apply]

private lemma toQ_one : toQ (1 : Mat g ℤ) = 1 := by
  ext i j; simp [toQ, Matrix.one_apply]

private lemma intMatrixToReal_transpose (A : Mat g ℤ) : intMatrixToReal Aᵀ = (intMatrixToReal A)ᵀ := by
  ext i j; simp [intMatrixToReal]

private lemma intMatrixToReal_J : intMatrixToReal (J (Fin g) ℤ) = J (Fin g) ℝ := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;>
    simp [intMatrixToReal, Matrix.J, Matrix.one_apply]

private lemma symplectic_coe_mul_inv (γ : Sp g) : γ.1 * (γ⁻¹).1 = 1 := by
  exact congrArg Subtype.val (mul_inv_cancel γ)

private lemma symplectic_coe_inv_mul (γ : Sp g) : (γ⁻¹).1 * γ.1 = 1 := by
  exact congrArg Subtype.val (inv_mul_cancel γ)

private lemma exists_int_smul (q : Mat g ℚ) : ∃ (d : ℕ) (z : Mat g ℤ), 0 < d ∧ toQ z = (d : ℚ) • q := by
  classical
  let d : ℕ := ∏ p, ∏ r, (q p r).den
  have hd : 0 < d := Finset.prod_pos fun p _ => Finset.prod_pos fun r _ => (q p r).den_pos
  refine ⟨d, Matrix.of fun p r => ((d / (q p r).den : ℕ) : ℤ) * (q p r).num, hd, ?_⟩
  ext p r
  have hdvd : (q p r).den ∣ d := dvd_trans (Finset.dvd_prod_of_mem (fun r => (q p r).den) (Finset.mem_univ r))
    (Finset.dvd_prod_of_mem (fun p => ∏ r, (q p r).den) (Finset.mem_univ p))
  have hden : ((q p r).den : ℚ) ≠ 0 := by exact_mod_cast (q p r).den_ne_zero
  have hk : ((d / (q p r).den : ℕ) : ℚ) = (d : ℚ) / (q p r).den := Nat.cast_div hdvd hden
  simp only [toQ, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul,
    Int.cast_natCast, hk]
  rw [← Rat.mul_den_eq_num]
  field_simp

private lemma exists_int_span (𝔷 : Lie g) : ∃ F₀ : Finset (Mat g ℤ), (∀ z ∈ F₀, intMatrixToReal z ∈ rs 𝔷) ∧
    rs 𝔷 ≤ Submodule.span ℝ (intMatrixToReal '' (F₀ : Set (Mat g ℤ))) := by
  classical
  let S : Set (Mat g ℤ) := {z | toQ z ∈ 𝔷}
  have hle : rs 𝔷 ≤ Submodule.span ℝ (intMatrixToReal '' S) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨d, z, hd, hz⟩ := exists_int_smul q
    have hzS : z ∈ S := by
      show toQ z ∈ 𝔷
      rw [hz]; exact 𝔷.smul_mem _ hq
    have hdR : (d : ℝ) ≠ 0 := by positivity
    have : intMatrixToReal z = (d : ℝ) • toR q := by
      rw [← toR_toQ, hz]; ext i j; simp [toR]
    have h2 : toR q = (d : ℝ)⁻¹ • intMatrixToReal z := by rw [this, smul_smul, inv_mul_cancel₀ hdR, one_smul]
    show toR q ∈ _
    rw [h2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, hzS, rfl⟩)
  have hfg : (Submodule.span ℝ (intMatrixToReal '' S)).FG := IsNoetherian.noetherian _
  obtain ⟨s', hs'S, hs'eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hfg
  obtain ⟨F₀, hF₀S, hF₀img⟩ := Finset.subset_set_image_iff.1 hs'S
  refine ⟨F₀, fun z hz => ?_, ?_⟩
  · rw [← toR_toQ]; exact Submodule.subset_span ⟨toQ z, hF₀S hz, rfl⟩
  · rw [← Finset.coe_image, hF₀img, ← hs'eq]; exact hle


private lemma J_mul_intMatrixToReal_eq_transpose_inv_mul_J (γ : Sp g) :
    J (Fin g) ℝ * intMatrixToReal γ.1 = (intMatrixToReal (γ⁻¹).1)ᵀ * J (Fin g) ℝ := by
  have hT : γ.1ᵀ * J (Fin g) ℤ * γ.1 = J (Fin g) ℤ := by
    exact SymplecticGroup.mem_iff'.1 γ.2
  have hR : (intMatrixToReal γ.1)ᵀ * J (Fin g) ℝ * intMatrixToReal γ.1 = J (Fin g) ℝ := by
    have := congrArg intMatrixToReal hT
    simpa only [intMatrixToReal_mul, intMatrixToReal_transpose, intMatrixToReal_J] using this
  have hGH : intMatrixToReal γ.1 * intMatrixToReal (γ⁻¹).1 = 1 := by rw [← intMatrixToReal_mul, symplectic_coe_mul_inv, intMatrixToReal_one]
  calc J (Fin g) ℝ * intMatrixToReal γ.1 = (intMatrixToReal γ.1 * intMatrixToReal (γ⁻¹).1)ᵀ * J (Fin g) ℝ * intMatrixToReal γ.1 := by
        rw [hGH, transpose_one, Matrix.one_mul]
    _ = (intMatrixToReal (γ⁻¹).1)ᵀ * ((intMatrixToReal γ.1)ᵀ * J (Fin g) ℝ * intMatrixToReal γ.1) := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hR]

private lemma complexStructure_quadForm_act (γ : Sp g) (τ : Pt g) (hτ : τ ∈ siegel g) :
    cx (act γ.1 τ) = intMatrixToReal γ.1 * cx τ * intMatrixToReal (γ⁻¹).1 ∧
      qf (act γ.1 τ) = (intMatrixToReal (γ⁻¹).1)ᵀ * qf τ * intMatrixToReal (γ⁻¹).1 := by
  obtain ⟨hact, hsp, -, hQ⟩ := L2_holds g
  have hα := (hsp γ).1
  have hcx : cx (act γ.1 τ) = intMatrixToReal γ.1 * cx τ * intMatrixToReal (γ⁻¹).1 := by
    rw [hact, ((hQ _ hα).2 τ hτ).2.1, toR_toQ,
      Matrix.inv_eq_right_inv (by rw [← intMatrixToReal_mul, symplectic_coe_mul_inv, intMatrixToReal_one])]
  refine ⟨hcx, ?_⟩
  rw [qf, qf, hcx, ← Matrix.mul_assoc, ← Matrix.mul_assoc, J_mul_intMatrixToReal_eq_transpose_inv_mul_J]
  simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]

private lemma trace_conj (G H Q Z : Mat g ℝ) (hHG : H * G = 1) :
    ((G * Z * H)ᵀ * (Hᵀ * Q * H) * (G * Z * H) * (G * Q⁻¹ * Gᵀ)).trace =
      (Z * (Q⁻¹ * Zᵀ * Q)).trace := by
  have hT : Gᵀ * Hᵀ = 1 := by rw [← transpose_mul, hHG, transpose_one]
  have hT' : ∀ X : Mat g ℝ, Gᵀ * (Hᵀ * X) = X := fun X => by rw [← Matrix.mul_assoc, hT, Matrix.one_mul]
  have hHG' : ∀ X : Mat g ℝ, H * (G * X) = X := fun X => by rw [← Matrix.mul_assoc, hHG, Matrix.one_mul]
  simp only [transpose_mul, Matrix.mul_assoc, hT', hHG']
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc, hT, Matrix.mul_one]
  rw [show Zᵀ * (Q * (Z * Q⁻¹)) = (Zᵀ * Q) * (Z * Q⁻¹) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

private lemma adj_conj (G H Q Z : Mat g ℝ) (hHG : H * G = 1) :
    G * Q⁻¹ * Gᵀ * (G * Z * H)ᵀ * (Hᵀ * Q * H) = G * (Q⁻¹ * Zᵀ * Q) * H := by
  have hT : Gᵀ * Hᵀ = 1 := by rw [← transpose_mul, hHG, transpose_one]
  have hT' : ∀ X : Mat g ℝ, Gᵀ * (Hᵀ * X) = X := fun X => by rw [← Matrix.mul_assoc, hT, Matrix.one_mul]
  simp only [transpose_mul, Matrix.mul_assoc, hT']

theorem finiteTranslatesMeetSiegelSet_holds : FiniteTranslatesMeetReduced := by
  intro g c 𝔩 τ₀ hc hN
  classical
  have hτ₀ : τ₀ ∈ siegel g := hN.1
  obtain ⟨-, -, ⟨N, hDen⟩, -, ⟨A₀, hA₀, hcomm⟩, -⟩ := L5_holds g 𝔩 τ₀ hN
  obtain ⟨-, -, -, h44, -⟩ := L4_holds g
  obtain ⟨𝔷, -, h𝔷⟩ := h44 (𝔩 : Set (Mat g ℚ))
  obtain ⟨F₀, hF₀in, hF₀span⟩ := exists_int_span 𝔷
  have hmemrs : ∀ B ∈ 𝔩, toR B ∈ rs 𝔩 := fun B hB => Submodule.subset_span ⟨B, hB, rfl⟩
  have hcent : ∀ Y : Mat g ℝ, (∀ B ∈ 𝔩, Y * toR B = toR B * Y) →
      ∃ b : (↑(F₀ : Set (Mat g ℤ))) → ℝ, ∑ i, b i • intMatrixToReal i.1 = Y := fun Y hY =>
    (Fintype.mem_span_image_iff_exists_fun ℝ).1 (hF₀span ((h𝔷 Y).2 hY))
  have hF₀comm : ∀ z ∈ F₀, ∀ B ∈ 𝔩, intMatrixToReal z * toR B = toR B * intMatrixToReal z := fun z hz =>
    (h𝔷 _).1 (hF₀in z hz)
  obtain ⟨a, ha⟩ := hcent (cx τ₀ - A₀) fun B hB => (hcomm _ (hmemrs B hB)).1
  let adj : Mat g ℤ → Mat g ℝ := fun z => (qf τ₀)⁻¹ * (intMatrixToReal z)ᵀ * qf τ₀
  let ν : ℝ := 1 + ∑ z ∈ F₀, |(intMatrixToReal z * adj z).trace|
  have hν : 0 < ν := by positivity
  have hνz : ∀ z ∈ F₀, (intMatrixToReal z * adj z).trace ≤ ν := fun z hz =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun z => |(intMatrixToReal z * adj z).trace|)
      (fun _ _ => abs_nonneg _) hz).trans (le_add_of_nonneg_left zero_le_one))
  obtain ⟨c', hc', hS4⟩ := S4_holds g c hc
  obtain ⟨C, hC⟩ := integral_matrices_bounded_weighted_form (SymplecticIndex g) c' hc'
  let K : ℤ := ⌈C * ν⌉
  let E : Set ((↑(F₀ : Set (Mat g ℤ))) → Mat g ℤ) :=
    Set.pi Set.univ fun _ => {M | ∀ p q, M p q ∈ Set.Icc (-K) K}
  have hE : E.Finite := by
    refine Set.Finite.pi fun _ => ?_
    exact (Set.Finite.pi (t := fun _ : SymplecticIndex g => Set.pi Set.univ fun _ : SymplecticIndex g => Set.Icc (-K) K)
      fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _).subset fun M hM p _ q _ => hM p q
  let Wf : ((↑(F₀ : Set (Mat g ℤ))) → Mat g ℤ) → Mat g ℝ := fun e => ∑ i, a i • intMatrixToReal (e i)
  let Zf : Lie g × Mat g ℝ → Set (Pt g) := fun p => {σ ∈ siegel g | cx σ - p.2 ∈ rs p.1}
  refine (((finiteAlgebrasWithDenominator_holds g c N hc).prod (hE.image Wf)).image Zf).subset ?_
  rintro _ ⟨⟨γ, rfl⟩, _, ⟨τ, hτX, rfl⟩, hσ⟩
  have hτ : τ ∈ siegel g := hτX.1
  obtain ⟨hact, hsp, -, -⟩ := L2_holds g
  have hα : toQ γ.1 ∈ symplecticGroup (Fin g) ℚ := (hsp γ).1
  have hGH : intMatrixToReal γ.1 * intMatrixToReal (γ⁻¹).1 = 1 := by rw [← intMatrixToReal_mul, symplectic_coe_mul_inv, intMatrixToReal_one]
  have hHG : intMatrixToReal (γ⁻¹).1 * intMatrixToReal γ.1 = 1 := by rw [← intMatrixToReal_mul, symplectic_coe_inv_mul, intMatrixToReal_one]
  have hαinv : (toQ γ.1)⁻¹ = toQ (γ⁻¹).1 :=
    Matrix.inv_eq_right_inv (by rw [← toQ_mul, symplectic_coe_mul_inv, toQ_one])
  obtain ⟨h12a, -, h12c⟩ := lieTransportOfStructure_holds g (toQ γ.1) hα
  obtain ⟨𝔩', hCj⟩ := h12a 𝔩
  obtain ⟨-, hDen', h12τ⟩ := h12c 𝔩 𝔩' hCj
  have hconj : ∀ Y ∈ rs 𝔩, intMatrixToReal γ.1 * Y * intMatrixToReal (γ⁻¹).1 ∈ rs 𝔩' := by
    intro Y hY
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
    · rintro _ ⟨B, hB, rfl⟩
      have h1 : toQ γ.1 * B * (toQ γ.1)⁻¹ ∈ 𝔩' := (hCj B).1 hB
      have h2 : toR (toQ γ.1 * B * (toQ γ.1)⁻¹) = intMatrixToReal γ.1 * toR B * intMatrixToReal (γ⁻¹).1 := by
        rw [ratMatrixToReal_map_mul, ratMatrixToReal_map_mul, hαinv, toR_toQ, toR_toQ]
      show intMatrixToReal γ.1 * toR B * intMatrixToReal (γ⁻¹).1 ∈ rs 𝔩'
      rw [← h2]
      exact Submodule.subset_span ⟨_, h1, rfl⟩
    · simp
    · intro x y _ _ hx hy
      rw [Matrix.mul_add, Matrix.add_mul]
      exact add_mem hx hy
    · intro r x _ hx
      rw [Matrix.mul_smul, Matrix.smul_mul]
      exact Submodule.smul_mem _ r hx
  have hNorτ : Nor 𝔩 τ := ((L9_holds g 𝔩 τ₀ hN).2.1 τ hτX).1
  obtain ⟨-, hqfσ⟩ := complexStructure_quadForm_act γ τ hτ
  have hdet : (qf τ).det = 1 := ((L1_holds g).1 τ hτ).2.2.2.1
  have hQinv : (qf τ)⁻¹ * qf τ = 1 := Matrix.nonsing_inv_mul _ (by rw [hdet]; exact isUnit_one)
  have hQσinv : (qf (act γ.1 τ))⁻¹ = intMatrixToReal γ.1 * (qf τ)⁻¹ * (intMatrixToReal γ.1)ᵀ := by
    rw [hqfσ]
    refine Matrix.inv_eq_left_inv ?_
    have hT : (intMatrixToReal γ.1)ᵀ * (intMatrixToReal (γ⁻¹).1)ᵀ = 1 := by rw [← transpose_mul, hHG, transpose_one]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (intMatrixToReal γ.1)ᵀ, hT, Matrix.one_mul, ← Matrix.mul_assoc (qf τ)⁻¹, hQinv,
      Matrix.one_mul, hGH]
  have hS8 : ∀ i : (↑(F₀ : Set (Mat g ℤ))),
      (∀ B ∈ 𝔩, adj i.1 * toR B = toR B * adj i.1) ∧ (qf τ)⁻¹ * (intMatrixToReal i.1)ᵀ * qf τ = adj i.1 :=
    fun i => by
      obtain ⟨h1, h2⟩ := qf_adjoint_on_centraliser g 𝔩 τ₀ (intMatrixToReal i.1) hN (hF₀comm i.1 i.2)
      exact ⟨h1, h2 τ hτX⟩
  let 𝒜 : Set (Mat g ℤ) := Set.range fun i : (↑(F₀ : Set (Mat g ℤ))) => γ.1 * i.1 * (γ⁻¹).1
  have hconjRZ : ∀ z : Mat g ℤ, intMatrixToReal (γ.1 * z * (γ⁻¹).1) = intMatrixToReal γ.1 * intMatrixToReal z * intMatrixToReal (γ⁻¹).1 :=
    fun z => by rw [intMatrixToReal_mul, intMatrixToReal_mul]
  have htr : ∀ A ∈ 𝒜, ((intMatrixToReal A)ᵀ * qf (act γ.1 τ) * intMatrixToReal A * (qf (act γ.1 τ))⁻¹).trace ≤ ν := by
    rintro _ ⟨i, rfl⟩
    rw [hQσinv, hqfσ, hconjRZ, trace_conj _ _ _ _ hHG, (hS8 i).2]
    exact hνz i.1 i.2
  have hadj : ∀ A ∈ 𝒜, (qf (act γ.1 τ))⁻¹ * (intMatrixToReal A)ᵀ * qf (act γ.1 τ) ∈
      Submodule.span ℝ (intMatrixToReal '' 𝒜) := by
    rintro _ ⟨i, rfl⟩
    rw [hQσinv, hqfσ, hconjRZ, adj_conj _ _ _ _ hHG, (hS8 i).2]
    obtain ⟨b, hb⟩ := hcent (adj i.1) (hS8 i).1
    rw [← hb, Finset.mul_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← hconjRZ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨j, rfl⟩, rfl⟩)
  refine ⟨(𝔩', Wf fun i => γ.1 * i.1 * (γ⁻¹).1), ⟨⟨hDen' γ rfl N hDen, act γ.1 τ, hσ, ?_⟩,
    _, ?_, rfl⟩, ?_⟩
  · rw [hact]; exact (h12τ τ hτ).1 hNorτ
  · intro i _ p q
    have hbd := hC (qf (act γ.1 τ)) _ ν 𝒜 (hS4 _ hσ).1 hν htr _ ⟨i, rfl⟩ (hadj _ ⟨i, rfl⟩) p q
    have h := abs_le.1 (hbd.trans (Int.le_ceil _))
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  · have hW : Wf (fun i => γ.1 * i.1 * (γ⁻¹).1) = intMatrixToReal γ.1 * (cx τ₀ - A₀) * intMatrixToReal (γ⁻¹).1 := by
      simp only [Wf, ← ha, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hconjRZ]
    have himg : act γ.1 '' ws 𝔩 τ₀ = ws 𝔩' (rationalSiegelAction (toQ γ.1) τ₀) := by
      rw [← (h12τ τ₀ hτ₀).2.2.2.1]
      exact Set.image_congr fun x _ => hact _ _
    obtain ⟨hcx₀, -⟩ := complexStructure_quadForm_act γ τ₀ hτ₀
    have hcx₀' : cx (rationalSiegelAction (toQ γ.1) τ₀) = intMatrixToReal γ.1 * cx τ₀ * intMatrixToReal (γ⁻¹).1 := by
      rw [← hact]; exact hcx₀
    have hA' := hconj A₀ hA₀
    rw [himg]
    ext σ'
    simp only [Zf, ws, Set.mem_ofPred_eq, hW, hcx₀']
    have hsplit : cx σ' - intMatrixToReal γ.1 * (cx τ₀ - A₀) * intMatrixToReal (γ⁻¹).1 =
        (cx σ' - intMatrixToReal γ.1 * cx τ₀ * intMatrixToReal (γ⁻¹).1) + intMatrixToReal γ.1 * A₀ * intMatrixToReal (γ⁻¹).1 := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hsplit]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by simpa using (rs 𝔩').sub_mem h2 hA'⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (rs 𝔩').add_mem h2 hA'⟩

end SiegelZilberPink
