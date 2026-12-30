import Mathlib
import ZilberPink.Modular.PointCounting.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.GL.G3Cells

noncomputable section

open Filter Topology ZilberPinkModular.F ZilberPinkModular.GL

theorem lin_single_sum {n : ℕ} (L : (Fin n → ℚ) →ₗ[ℚ] ℚ) (y : Fin n → ℚ) :
    ∑ j, y j * L (Pi.single j 1) = L y := by
  have hy : y = ∑ j, y j • (Pi.single j (1 : ℚ) : Fin n → ℚ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hy]
  simp [map_sum, map_smul]

theorem sum_coordinate_recovery {n s' ℓ : ℕ} (μ : Fin n → ℚ) (κ : Fin n → Fin s' → ℚ) (κ' : Fin n → Fin ℓ → ℚ)
    (a : Fin s') (h1 : ∀ i, ∑ j, μ j * κ j i = if a = i then 1 else 0)
    (h2 : ∀ i, ∑ j, μ j * κ' j i = 0) (v : Fin s' → ℂ) (w : Fin ℓ → ℂ) :
    ∑ j, ((μ j : ℚ) : ℂ) * (∑ i, ((κ j i : ℚ) : ℂ) * v i + ∑ i, ((κ' j i : ℚ) : ℂ) * w i) = v a := by
  have e1 : ∀ i, ∑ j, ((μ j : ℚ) : ℂ) * (((κ j i : ℚ) : ℂ) * v i) = (if a = i then 1 else 0) * v i := by
    intro i
    have := congrArg (fun q : ℚ => (q : ℂ) * v i) (h1 i)
    simp only [Rat.cast_sum, Rat.cast_mul, apply_ite (Rat.cast : ℚ → ℂ), Rat.cast_one,
      Rat.cast_zero] at this
    rw [← this, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have e2 : ∀ i, ∑ j, ((μ j : ℚ) : ℂ) * (((κ' j i : ℚ) : ℂ) * w i) = 0 := by
    intro i
    have := congrArg (fun q : ℚ => (q : ℂ) * w i) (h2 i)
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_zero, zero_mul] at this
    rw [← this, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun j i => ((μ j : ℚ) : ℂ) * (((κ' j i : ℚ) : ℂ) * w i))]
  simp_rw [e1, e2]
  simp

theorem subspaceBasisComplement_holds : ZilberPinkModular.GL.SubspaceBasisComplement := by
  intro n Λ
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl Λ
  let bΛ := Module.finBasis ℚ Λ
  let bW := Module.finBasis ℚ W
  let P := Λ.projectionOnto W hW
  let Q := W.projectionOnto Λ hW.symm
  let Lk : Fin (Module.finrank ℚ Λ) → (Fin n → ℚ) →ₗ[ℚ] ℚ :=
    fun i => (Finsupp.lapply i) ∘ₗ bΛ.repr.toLinearMap ∘ₗ P
  let Lk' : Fin (Module.finrank ℚ W) → (Fin n → ℚ) →ₗ[ℚ] ℚ :=
    fun i => (Finsupp.lapply i) ∘ₗ bW.repr.toLinearMap ∘ₗ Q
  have hLμ : ∀ a i, Lk i (bΛ a : Fin n → ℚ) = if a = i then 1 else 0 := by
    intro a i
    simp [Lk, P, Submodule.projectionOnto_apply_left, Finsupp.single_apply]
  have hLμ' : ∀ a i, Lk i (bW a : Fin n → ℚ) = 0 := by
    intro a i
    simp [Lk, P, Submodule.projectionOnto_apply_right]
  have hL'μ : ∀ a i, Lk' i (bΛ a : Fin n → ℚ) = 0 := by
    intro a i
    simp [Lk', Q, Submodule.projectionOnto_apply_right]
  have hL'μ' : ∀ a i, Lk' i (bW a : Fin n → ℚ) = if a = i then 1 else 0 := by
    intro a i
    simp [Lk', Q, Submodule.projectionOnto_apply_left, Finsupp.single_apply]
  have hL'Λ : ∀ i, ∀ v ∈ Λ, Lk' i v = 0 := by
    intro i v hv
    have : Q v = 0 := (Submodule.projectionOnto_apply_eq_zero_iff hW.symm).mpr hv
    simp [Lk', this]
  have hdec : ∀ x : Fin n → ℚ, x = ∑ i, Lk i x • (bΛ i : Fin n → ℚ) + ∑ i, Lk' i x • (bW i : Fin n → ℚ) := by
    intro x
    have h1 := Submodule.projection_add_projection_eq_self hW x
    have hp : (P x : Fin n → ℚ) = ∑ i, Lk i x • (bΛ i : Fin n → ℚ) := by
      have h3 := congrArg Subtype.val (bΛ.sum_repr (P x))
      rw [Submodule.coe_sum] at h3
      rw [← h3]
      exact Finset.sum_congr rfl fun i _ => by rw [Submodule.coe_smul]; rfl
    have hq : (Q x : Fin n → ℚ) = ∑ i, Lk' i x • (bW i : Fin n → ℚ) := by
      have h3 := congrArg Subtype.val (bW.sum_repr (Q x))
      rw [Submodule.coe_sum] at h3
      rw [← h3]
      exact Finset.sum_congr rfl fun i _ => by rw [Submodule.coe_smul]; rfl
    rw [← hp, ← hq]
    rw [Submodule.projection_apply, Submodule.projection_apply] at h1
    exact h1.symm
  refine ⟨Module.finrank ℚ Λ, Module.finrank ℚ W, fun i => (bΛ i : Fin n → ℚ),
    fun i => (bW i : Fin n → ℚ), fun j i => Lk i (Pi.single j 1), fun j i => Lk' i (Pi.single j 1),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := Submodule.finrank_add_eq_of_isCompl hW
    simpa using this
  · exact bΛ.linearIndependent.map' Λ.subtype (Submodule.ker_subtype Λ)
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (bΛ i).2
    · intro v hv
      have := bΛ.sum_repr ⟨v, hv⟩
      have h2 : v = ∑ i, bΛ.repr ⟨v, hv⟩ i • (bΛ i : Fin n → ℚ) := by
        have h3 := congrArg Subtype.val this
        rw [Submodule.coe_sum] at h3
        simp only [Submodule.coe_smul] at h3
        exact h3.symm
      rw [h2]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro j
    exact hdec _
  · intro j
    constructor
    · intro h
      funext i
      exact hL'Λ i _ h
    · intro h
      rw [hdec (Pi.single j 1)]
      have h0 : ∀ i, Lk' i (Pi.single j 1) = 0 := fun i => congrFun h i
      simp only [h0, zero_smul, Finset.sum_const_zero, add_zero]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (bΛ i).2
  · intro x hx
    funext a
    have := hL'Λ a _ hx
    rw [map_sum] at this
    simpa [map_smul, hL'μ'] using this
  · intro u τE τE' heq
    have hz := fun j => congrFun heq j
    simp only at hz
    have key1 : ∀ a (τE : (Fin (Module.finrank ℚ Λ) → ℂ) × (Fin (Module.finrank ℚ W) → ℂ)),
        ∑ j, (((bΛ a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((Lk i (Pi.single j 1) : ℚ) : ℂ) * (u i + τE.1 i) +
          ∑ i, ((Lk' i (Pi.single j 1) : ℚ) : ℂ) * τE.2 i) = u a + τE.1 a := by
      intro a τE
      refine sum_coordinate_recovery _ _ _ a (fun i => ?_) (fun i => ?_) (fun i => u i + τE.1 i) τE.2
      · rw [lin_single_sum, hLμ]
      · rw [lin_single_sum, hL'μ]
    have key2 : ∀ a (τE : (Fin (Module.finrank ℚ Λ) → ℂ) × (Fin (Module.finrank ℚ W) → ℂ)),
        ∑ j, (((bW a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((Lk i (Pi.single j 1) : ℚ) : ℂ) * (u i + τE.1 i) +
          ∑ i, ((Lk' i (Pi.single j 1) : ℚ) : ℂ) * τE.2 i) = τE.2 a := by
      intro a τE
      simp_rw [add_comm (∑ i, ((Lk i (Pi.single _ 1) : ℚ) : ℂ) * (u i + τE.1 i))]
      refine sum_coordinate_recovery _ _ _ a (fun i => ?_) (fun i => ?_) τE.2 (fun i => u i + τE.1 i)
      · rw [lin_single_sum, hL'μ']
      · rw [lin_single_sum, hLμ']
    refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
    · have := key1 a τE
      rw [show (∑ j, (((bΛ a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((Lk i (Pi.single j 1) : ℚ) : ℂ) * (u i + τE.1 i) +
          ∑ i, ((Lk' i (Pi.single j 1) : ℚ) : ℂ) * τE.2 i)) =
          ∑ j, (((bΛ a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((Lk i (Pi.single j 1) : ℚ) : ℂ) * (u i + τE'.1 i) +
          ∑ i, ((Lk' i (Pi.single j 1) : ℚ) : ℂ) * τE'.2 i) from
          Finset.sum_congr rfl fun j _ => by rw [hz j], key1 a τE'] at this
      exact (add_left_cancel this).symm
    · have := key2 a τE
      rw [show (∑ j, (((bW a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((Lk i (Pi.single j 1) : ℚ) : ℂ) * (u i + τE.1 i) +
          ∑ i, ((Lk' i (Pi.single j 1) : ℚ) : ℂ) * τE.2 i)) =
          ∑ j, (((bW a : Fin n → ℚ) j : ℚ) : ℂ) * (∑ i, ((Lk i (Pi.single j 1) : ℚ) : ℂ) * (u i + τE'.1 i) +
          ∑ i, ((Lk' i (Pi.single j 1) : ℚ) : ℂ) * τE'.2 i) from
          Finset.sum_congr rfl fun j _ => by rw [hz j], key2 a τE'] at this
      exact this.symm


theorem good_exists {n ℓ : ℕ} (v : Fin n → Fin ℓ → ℚ) :
    ∃ I : Finset (Fin n), LinearIndepOn ℚ v (I : Set (Fin n)) ∧
      ∀ i, v i ∈ Submodule.span ℚ (v '' (I : Set (Fin n))) := by
  classical
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun I : Finset (Fin n) => LinearIndepOn ℚ v (I : Set (Fin n)))
    Finset.card ⟨∅, by simp [linearIndepOn_empty]⟩
  rw [Finset.mem_filter] at hI
  refine ⟨I, hI.2, fun i => ?_⟩
  by_cases hi : i ∈ I
  · exact Submodule.subset_span (Set.mem_image_of_mem v (Finset.mem_coe.mpr hi))
  · by_contra hsp
    have hins : LinearIndepOn ℚ v ((insert i I : Finset (Fin n)) : Set (Fin n)) := by
      rw [Finset.coe_insert, linearIndepOn_insert (by simpa using hi)]
      exact ⟨hI.2, hsp⟩
    have := hmax (insert i I) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hins⟩)
    rw [Finset.card_insert_of_notMem hi] at this
    omega

theorem adj_entry_bound {ℓ : ℕ} (Bz : Matrix (Fin ℓ) (Fin ℓ) ℤ) (X : ℤ) (hX1 : 1 ≤ X)
    (hX : ∀ k l, |Bz k l| ≤ X) (i j : Fin ℓ) : |Bz.adjugate i j| ≤ ℓ.factorial * X ^ ℓ := by
  rw [Matrix.adjugate_apply]
  have h := Matrix.det_le (abv := AbsoluteValue.abs) (A := Bz.updateRow j (Pi.single i 1)) (x := X) ?_
  · simpa [nsmul_eq_mul] using h
  · intro k l
    simp only [AbsoluteValue.abs_apply]
    by_cases hk : k = j
    · subst hk
      rw [Matrix.updateRow_self]
      by_cases hl : l = i
      · subst hl
        simp
        omega
      · simp [hl]
        omega
    · rw [Matrix.updateRow_ne hk]
      exact hX k l

theorem norm_mulVec_le {ℓ : ℕ} (Mx : Matrix (Fin ℓ) (Fin ℓ) ℂ) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ i j, ‖Mx i j‖ ≤ K) (y : Fin ℓ → ℂ) : ‖Matrix.mulVec Mx y‖ ≤ ℓ * K * ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  calc ‖∑ j, Mx i j * y j‖ ≤ ∑ j, ‖Mx i j * y j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin ℓ, K * ‖y‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul (hK i j) (norm_le_pi_norm y j) (norm_nonneg _) hK0
    _ = ℓ * K * ‖y‖ := by simp; ring

theorem adj_bound {ℓ : ℕ} (Bz : Matrix (Fin ℓ) (Fin ℓ) ℤ) (hdet : Bz.det ≠ 0) (X : ℤ)
    (hX1 : 1 ≤ X) (hX : ∀ k l, |Bz k l| ≤ X) (E : Fin ℓ → ℂ) :
    ‖E‖ ≤ (ℓ * ((ℓ.factorial : ℝ) * (X : ℝ) ^ ℓ)) * ‖Matrix.mulVec (Bz.map (Int.cast : ℤ → ℂ)) E‖ := by
  have hadj : (Bz.map (Int.cast : ℤ → ℂ)).adjugate = Bz.adjugate.map (Int.cast : ℤ → ℂ) :=
    ((Int.castRingHom ℂ).map_adjugate Bz).symm
  have hdetC : (Bz.map (Int.cast : ℤ → ℂ)).det = (Bz.det : ℂ) :=
    ((Int.castRingHom ℂ).map_det Bz).symm
  have key : (Bz.map (Int.cast : ℤ → ℂ)).det • E =
      Matrix.mulVec (Bz.map (Int.cast : ℤ → ℂ)).adjugate (Matrix.mulVec (Bz.map (Int.cast : ℤ → ℂ)) E) := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h1 : ‖E‖ ≤ ‖(Bz.map (Int.cast : ℤ → ℂ)).det • E‖ := by
    rw [norm_smul, hdetC]
    have : (1 : ℝ) ≤ ‖(Bz.det : ℂ)‖ := by
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hdet
    nlinarith [norm_nonneg E]
  rw [key] at h1
  refine h1.trans (norm_mulVec_le _ _ (by positivity) (fun i j => ?_) _)
  rw [hadj, Matrix.map_apply, Complex.norm_intCast]
  have := adj_entry_bound Bz X hX1 hX i j
  have h2 : ((|Bz.adjugate i j| : ℤ) : ℝ) ≤ ((ℓ.factorial * X ^ ℓ : ℤ) : ℝ) := by exact_mod_cast this
  push_cast at h2
  exact h2

theorem sq_bound (ℓ d0 : ℕ) (hd0 : 1 ≤ d0) (A : Matrix (Fin ℓ) (Fin ℓ) ℚ)
    (hA : LinearIndependent ℚ (fun k => A k)) (z : Fin ℓ → Fin ℓ → ℤ)
    (hz : ∀ k l, (d0 : ℚ) * A k l = z k l) (Bd : ℝ) (hBd : 1 ≤ Bd)
    (hb : ∀ k l, |((A k l : ℚ) : ℝ)| ≤ Bd) (E : Fin ℓ → ℂ) :
    ‖E‖ ≤ ℓ * ℓ.factorial * (2 * d0 * Bd) ^ ℓ * d0 *
      ‖fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l‖ := by
  let Bz : Matrix (Fin ℓ) (Fin ℓ) ℤ := Matrix.of z
  have hmap : Bz.map (Int.cast : ℤ → ℚ) = (d0 : ℚ) • A := by
    ext k l
    simp [Bz, ← hz k l]
  have hdetA : A.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det A).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hA)).ne_zero
  have hdet : Bz.det ≠ 0 := by
    intro h0
    have h1 : ((Bz.det : ℤ) : ℚ) = (Bz.map (Int.cast : ℤ → ℚ)).det :=
      (Int.castRingHom ℚ).map_det Bz
    rw [hmap, Matrix.det_smul, h0, Int.cast_zero] at h1
    have hd : (d0 : ℚ) ≠ 0 := by exact_mod_cast (by omega : d0 ≠ 0)
    exact mul_ne_zero (pow_ne_zero _ hd) hdetA h1.symm
  have hd0r : (1 : ℝ) ≤ d0 := by exact_mod_cast hd0
  set X : ℤ := max ⌈(d0 : ℝ) * Bd⌉ 1 with hXdef
  have hX1 : 1 ≤ X := le_max_right _ _
  have hzr : ∀ k l, ((z k l : ℤ) : ℝ) = (d0 : ℝ) * ((A k l : ℚ) : ℝ) := by
    intro k l
    have := congrArg (fun q : ℚ => (q : ℝ)) (hz k l)
    push_cast at this
    exact this.symm
  have hX : ∀ k l, |Bz k l| ≤ X := by
    intro k l
    have h1 : ((|z k l| : ℤ) : ℝ) ≤ (d0 : ℝ) * Bd := by
      push_cast
      rw [hzr, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ d0)]
      exact mul_le_mul_of_nonneg_left (hb k l) (by positivity)
    have h2 : |z k l| ≤ ⌈(d0 : ℝ) * Bd⌉ := by
      have := h1.trans (Int.le_ceil ((d0 : ℝ) * Bd))
      exact_mod_cast this
    exact h2.trans (le_max_left _ _)
  have hXr : (X : ℝ) ≤ 2 * d0 * Bd := by
    have h1 : ((X : ℤ) : ℝ) = max ((⌈(d0 : ℝ) * Bd⌉ : ℤ) : ℝ) 1 := by
      rw [hXdef]; push_cast; rfl
    rw [h1]
    have h2 := Int.ceil_lt_add_one ((d0 : ℝ) * Bd)
    have h3 : (1 : ℝ) ≤ d0 * Bd := by nlinarith
    apply max_le <;> nlinarith
  have hmv : Matrix.mulVec (Bz.map (Int.cast : ℤ → ℂ)) E = (d0 : ℂ) • fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := congrArg (fun q : ℚ => (q : ℂ)) (hz k l)
    push_cast at this
    simp only [Bz, Matrix.of_apply]
    rw [← this]
    ring
  have h := adj_bound Bz hdet X hX1 hX E
  rw [hmv, norm_smul, Complex.norm_natCast] at h
  refine h.trans ?_
  have hX0 : (0 : ℝ) ≤ X := by exact_mod_cast (zero_le_one.trans hX1)
  have hp : (X : ℝ) ^ ℓ ≤ (2 * d0 * Bd) ^ ℓ := pow_le_pow_left₀ hX0 hXr ℓ
  have hn := norm_nonneg (fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l)
  have : (ℓ : ℝ) * ((ℓ.factorial : ℝ) * (X : ℝ) ^ ℓ) ≤ ℓ * ℓ.factorial * (2 * d0 * Bd) ^ ℓ := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  calc (ℓ : ℝ) * ((ℓ.factorial : ℝ) * (X : ℝ) ^ ℓ) * ((d0 : ℝ) * ‖fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l‖)
      = ((ℓ : ℝ) * ((ℓ.factorial : ℝ) * (X : ℝ) ^ ℓ)) * d0 * ‖fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l‖ := by ring
    _ ≤ ℓ * ℓ.factorial * (2 * d0 * Bd) ^ ℓ * d0 * ‖fun k => ∑ l, ((A k l : ℚ) : ℂ) * E l‖ := by
        gcongr

theorem G3lin_holds : ZilberPinkModular.GL.G3lin := by
  intro n ℓ T hT ε d0 hd0 hint C hC
  classical
  choose zf hzf using hint
  have hev : ∀ᶠ m in Hy, ∃ I : Finset (Fin n), LinearIndepOn ℚ (ε m) (I : Set (Fin n)) ∧
      ∀ i, ε m i ∈ Submodule.span ℚ (ε m '' (I : Set (Fin n))) :=
    Eventually.of_forall fun m => good_exists (ε m)
  obtain ⟨I, hI⟩ := (Ultrafilter.eventually_exists_iff (f := Filter.hyperfilter ℕ)).mp hev
  let I1 : Fin I.card → Fin n := fun k => (I.equivFin.symm k : Fin n)
  have hrange : Set.range I1 = (I : Set (Fin n)) := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      exact (I.equivFin.symm k).2
    · intro hx
      exact ⟨I.equivFin ⟨x, hx⟩, by simp [I1]⟩
  have hli : ∀ m, LinearIndepOn ℚ (ε m) (I : Set (Fin n)) →
      LinearIndependent ℚ (fun k => ε m (I1 k)) := by
    intro m h
    exact h.linearIndependent.comp (fun k => I.equivFin.symm k) I.equivFin.symm.injective
  have hspan : ∀ m, Submodule.span ℚ (ε m '' (I : Set (Fin n))) =
      Submodule.span ℚ (Set.range fun k => ε m (I1 k)) := by
    intro m
    rw [← hrange, ← Set.range_comp]
    rfl
  have hρ : ∀ m i, ∃ c : Fin I.card → ℚ,
      ε m i ∈ Submodule.span ℚ (ε m '' (I : Set (Fin n))) → ε m i = ∑ k, c k • ε m (I1 k) := by
    intro m i
    by_cases h : ε m i ∈ Submodule.span ℚ (ε m '' (I : Set (Fin n)))
    · rw [hspan, Submodule.mem_span_range_iff_exists_fun] at h
      obtain ⟨c, hc⟩ := h
      exact ⟨c, fun _ => hc.symm⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose ρ hρ using hρ
  refine ⟨I.card, I1, ρ, ?_, ?_, ?_⟩
  · obtain ⟨m, hm⟩ := hI.exists
    have := (hli m hm.1).fintype_card_le_finrank
    simpa using this
  · filter_upwards [hI] with m hm i
    exact hρ m i (hm.2 i)
  · intro hℓ
    subst hℓ
    set Q : ℝ := I.card * I.card.factorial * (2 * d0 * max C 1) ^ I.card * d0 with hQ
    refine ⟨((I.card + 1 : ℕ) : ℝ), ?_⟩
    filter_upwards [hI, hC, hT.1.eventually_ge_atTop Q] with m hm hCm hTQ E
    have hT1 : 1 ≤ T m := hT.2 m
    have hBd : 1 ≤ max C 1 * T m := by
      have := le_max_right C 1
      nlinarith
    have hb : ∀ k l, |((Matrix.of (fun k l => ε m (I1 k) l) k l : ℚ) : ℝ)| ≤ max C 1 * T m := by
      intro k l
      simp only [Matrix.of_apply]
      refine (hCm (I1 k) l).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left C 1) (by linarith)
    have hz : ∀ k l, (d0 : ℚ) * Matrix.of (fun k l => ε m (I1 k) l) k l = zf m (I1 k) l := by
      intro k l
      simp only [Matrix.of_apply]
      exact hzf m (I1 k) l
    have h := sq_bound I.card d0 hd0 (Matrix.of fun k l => ε m (I1 k) l) (hli m hm.1)
      (fun k l => zf m (I1 k) l) hz (max C 1 * T m) hBd hb E
    simp only [Matrix.of_apply] at h
    refine h.trans ?_
    have hn := norm_nonneg (fun k => ∑ l, ((ε m (I1 k) l : ℚ) : ℂ) * E l)
    rw [Real.rpow_natCast]
    have e1 : (I.card : ℝ) * I.card.factorial * (2 * d0 * (max C 1 * T m)) ^ I.card * d0 =
        Q * T m ^ I.card := by
      rw [hQ, mul_pow]
      ring
    rw [e1]
    have : Q * T m ^ I.card ≤ T m ^ (I.card + 1) := by
      rw [pow_succ]
      have : 0 ≤ T m ^ I.card := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_right this hn


theorem close_of_floor {w1 w2 c : ℂ} {s : ℝ} (hs : 0 < s)
    (h1 : ⌊(w1 - c).re / s⌋ = ⌊(w2 - c).re / s⌋) (h2 : ⌊(w1 - c).im / s⌋ = ⌊(w2 - c).im / s⌋) :
    ‖w1 - w2‖ ≤ 2 * s := by
  have a1 := Int.abs_sub_lt_one_of_floor_eq_floor h1
  have a2 := Int.abs_sub_lt_one_of_floor_eq_floor h2
  rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at a1 a2
  have e1 : (w1 - c).re - (w2 - c).re = (w1 - w2).re := by simp
  have e2 : (w1 - c).im - (w2 - c).im = (w1 - w2).im := by simp
  rw [e1] at a1
  rw [e2] at a2
  calc ‖w1 - w2‖ ≤ |(w1 - w2).re| + |(w1 - w2).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 * s := by linarith

theorem floor_mem_Icc {y R : ℝ} (h : |y| ≤ R) :
    ⌊y⌋ ∈ Finset.Icc (-(⌈R⌉ + 1)) (⌈R⌉ + 1) := by
  rw [Finset.mem_Icc]
  have h1 := abs_le.mp h
  have f1 := Int.sub_one_lt_floor y
  have f2 := Int.floor_le y
  have c1 := Int.le_ceil R
  constructor
  · refine (Int.cast_le (R := ℝ)).mp ?_
    push_cast
    linarith
  · refine (Int.cast_le (R := ℝ)).mp ?_
    push_cast
    linarith

theorem card_box (k : ℕ) (M : ℤ) (hM : 0 ≤ M) :
    (((Fintype.piFinset fun _ : Fin k => Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M).card : ℕ) : ℝ) =
      ((2 * (M : ℝ) + 1) ^ 2) ^ k := by
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.card_product]
  have h := Int.card_Icc_of_le (a := -M) (b := M) (by omega)
  have h2 : ((Finset.Icc (-M) M).card : ℝ) = 2 * (M : ℝ) + 1 := by
    have h' : (((Finset.Icc (-M) M).card : ℤ) : ℝ) = ((M + 1 - -M : ℤ) : ℝ) := by rw [h]
    push_cast at h'
    linarith
  push_cast
  rw [h2]
  ring

theorem G3cell_holds : ZilberPinkModular.GL.G3cell := by
  intro _hpf hpc α T hT S k φ hφ hS
  classical
  obtain ⟨η, hη, hSη⟩ := hS
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  set η' : ℝ := η / (16 * ((k : ℝ) + 1)) with hη'def
  have hη' : 0 < η' := by positivity
  have hη2 : η / 2 = η' * ((8 * (k + 1) : ℕ) : ℝ) := by
    rw [hη'def]
    push_cast
    field_simp
    ring
  have hT1 : ∀ m, 1 ≤ T m := hT.2
  have hT0 : ∀ m, 0 ≤ T m := fun m => zero_le_one.trans (hT1 m)
  have hu1 : ∀ m, 1 ≤ T m ^ η' := fun m => Real.one_le_rpow (hT1 m) hη'.le
  have hpow : ∀ m (j : ℕ), T m ^ (η' * (j : ℝ)) = (T m ^ η') ^ j := fun m j => by
    rw [Real.rpow_mul (hT0 m), Real.rpow_natCast]
  choose C hC using fun i => hφ i η' hη'
  set Cb : ℝ := 1 + ∑ i, |C i| with hCb
  have hCb1 : 1 ≤ Cb := by
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (C i))
    linarith
  have hCi : ∀ i, C i ≤ Cb := fun i => by
    have := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => abs_nonneg (C j))
      (Finset.mem_univ i)
    have := le_abs_self (C i)
    linarith
  let cent : Fin k → ℕ → ℂ := fun i m =>
    if h : ∃ c : ℂ, ∀ x ∈ S m, ‖φ i m x - c‖ ≤ C i * T m ^ η' then h.choose else 0
  have hcent : ∀ᶠ m in Hy, ∀ i, ∀ x ∈ S m, ‖φ i m x - cent i m‖ ≤ Cb * T m ^ η' := by
    filter_upwards [Filter.eventually_all.mpr hC] with m hm i x hx
    have h := hm i
    simp only [cent, dif_pos h]
    exact (h.choose_spec x hx).trans
      (mul_le_mul_of_nonneg_right (hCi i) (Real.rpow_nonneg (hT0 m) _))
  let s : ℕ → ℝ := fun m => (T m ^ η')⁻¹ / 2
  have hs : ∀ m, 0 < s m := fun m => by
    have := hu1 m
    have : 0 < T m ^ η' := by linarith
    simp only [s]
    positivity
  let Mx : ℕ → ℤ := fun m => ⌈Cb * T m ^ η' / s m⌉ + 1
  let cell : ℕ → α → Fin k → ℤ × ℤ := fun m x i =>
    (⌊(φ i m x - cent i m).re / s m⌋, ⌊(φ i m x - cent i m).im / s m⌋)
  let box : ℕ → Finset (Fin k → ℤ × ℤ) := fun m =>
    Fintype.piFinset fun _ => Finset.Icc (-Mx m) (Mx m) ×ˢ Finset.Icc (-Mx m) (Mx m)
  let cov : ℕ → Finset (Finset α) := fun m =>
    (box m).image fun v => (S m).filter fun x => cell m x = v
  have hK : ∀ᶠ m in Hy, ((4 * Cb + 5) ^ 2) ^ k ≤ T m ^ η' :=
    ((tendsto_rpow_atTop hη').comp hT.1).eventually_ge_atTop _
  have hcov : ∀ᶠ m in Hy, ((cov m).card : ℝ) ≤ T m ^ (η / 2) ∧
      ∀ x ∈ S m, ∃ B ∈ cov m, x ∈ B := by
    filter_upwards [hcent, hK] with m hm hKm
    refine ⟨?_, fun x hx => ?_⟩
    · have h1 : ((cov m).card : ℝ) ≤ ((box m).card : ℝ) := by exact_mod_cast Finset.card_image_le
      have hR0 : 0 ≤ Cb * T m ^ η' / s m := by
        have := hu1 m
        have := hs m
        positivity
      have hM0 : 0 ≤ Mx m := by
        have := Int.ceil_nonneg hR0
        simp only [Mx]
        omega
      have h2 : ((box m).card : ℝ) = ((2 * (Mx m : ℝ) + 1) ^ 2) ^ k := card_box k (Mx m) hM0
      have hu := hu1 m
      have hR : Cb * T m ^ η' / s m = 2 * Cb * (T m ^ η') ^ 2 := by
        simp only [s]
        have : T m ^ η' ≠ 0 := by positivity
        field_simp
      have hM : 2 * (Mx m : ℝ) + 1 ≤ (4 * Cb + 5) * (T m ^ η') ^ 2 := by
        have hc := Int.ceil_lt_add_one (Cb * T m ^ η' / s m)
        have hu2 : 1 ≤ (T m ^ η') ^ 2 := one_le_pow₀ hu
        simp only [Mx]
        push_cast
        rw [hR] at hc ⊢
        nlinarith
      have hMp : 0 ≤ 2 * (Mx m : ℝ) + 1 := by
        have : (0 : ℝ) ≤ Mx m := by exact_mod_cast hM0
        linarith
      have h3 : ((2 * (Mx m : ℝ) + 1) ^ 2) ^ k ≤ (((4 * Cb + 5) * (T m ^ η') ^ 2) ^ 2) ^ k := by
        gcongr
      rw [hη2, hpow]
      calc ((cov m).card : ℝ) ≤ (((4 * Cb + 5) * (T m ^ η') ^ 2) ^ 2) ^ k := by
            rw [← h2] at h3
            exact h1.trans h3
        _ = ((4 * Cb + 5) ^ 2) ^ k * (T m ^ η') ^ (4 * k) := by
            rw [show ((4 * Cb + 5) * (T m ^ η') ^ 2) ^ 2 = (4 * Cb + 5) ^ 2 * (T m ^ η') ^ 4 by ring,
              mul_pow, ← pow_mul, ← pow_mul (T m ^ η') 4 k]
        _ ≤ T m ^ η' * (T m ^ η') ^ (4 * k) := by
            gcongr
        _ = (T m ^ η') ^ (4 * k + 1) := by ring
        _ ≤ (T m ^ η') ^ (8 * (k + 1)) := pow_le_pow_right₀ hu (by omega)
    · refine ⟨(S m).filter fun y => cell m y = cell m x,
        Finset.mem_image.mpr ⟨cell m x, ?_, rfl⟩, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_product]
      have hb := hm i x hx
      have hre : |(φ i m x - cent i m).re / s m| ≤ Cb * T m ^ η' / s m := by
        rw [abs_div, abs_of_pos (hs m)]
        exact div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans hb) (hs m).le
      have him : |(φ i m x - cent i m).im / s m| ≤ Cb * T m ^ η' / s m := by
        rw [abs_div, abs_of_pos (hs m)]
        exact div_le_div_of_nonneg_right ((Complex.abs_im_le_norm _).trans hb) (hs m).le
      exact ⟨floor_mem_Icc hre, floor_mem_Icc him⟩
  obtain ⟨S', hsub, norms_le_uniformBound, hB⟩ := hpc α T hT.1 S η hη hSη cov hcov
  have hne : Nonempty α := by
    obtain ⟨m, hm⟩ := hSη.exists
    have : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith [hT1 m]) η
    have hc : 0 < (S m).card := by exact_mod_cast this.trans_le hm
    obtain ⟨x, _⟩ := Finset.card_pos.mp hc
    exact ⟨x⟩
  let x0 : ℕ → α := fun m => if h : (S' m).Nonempty then h.choose else Classical.arbitrary α
  have hx0 : ∀ᶠ m in Hy, x0 m ∈ S' m := by
    obtain ⟨η2, _, hS'⟩ := norms_le_uniformBound
    filter_upwards [hS'] with m hm
    have : 0 < T m ^ η2 := Real.rpow_pos_of_pos (by linarith [hT1 m]) η2
    have hc : 0 < (S' m).card := by exact_mod_cast this.trans_le hm
    have hn := Finset.card_pos.mp hc
    simp only [x0, dif_pos hn]
    exact hn.choose_spec
  refine ⟨S', x0, η', hsub, norms_le_uniformBound, hη', hx0, fun i => ?_⟩
  filter_upwards [hB, hx0] with m hBm hx0m x hx
  obtain ⟨B, hBmem, hBsub⟩ := hBm
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hBmem
  have c1 := (Finset.mem_filter.mp (hBsub hx)).2
  have c2 := (Finset.mem_filter.mp (hBsub hx0m)).2
  have hc : cell m x i = cell m (x0 m) i := by rw [c1, c2]
  simp only [cell, Prod.mk.injEq] at hc
  have := close_of_floor (hs m) hc.1 hc.2
  calc ‖φ i m x - φ i m (x0 m)‖ ≤ 2 * s m := this
    _ = T m ^ (-η') := by
        simp only [s]
        rw [Real.rpow_neg (hT0 m)]
        ring

end

end ZilberPinkModular.GL.G3Cells
