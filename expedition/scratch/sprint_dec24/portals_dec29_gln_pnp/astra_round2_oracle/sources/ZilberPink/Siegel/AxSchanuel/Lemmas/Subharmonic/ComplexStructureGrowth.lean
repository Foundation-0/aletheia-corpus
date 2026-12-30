import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part01

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelZilberPink.AxSchanuelOnArc

private lemma one_le_kap {u : ℂ} (hu : u ∈ UpperHalfPlaneSet₃) : 1 ≤ kap u := by
  have hy : 0 < u.im := hu
  have h1 : u.im + 1 ≤ ‖u + I‖ := by
    have := Complex.abs_im_le_norm (u + I)
    simp only [add_im, I_im] at this
    linarith [le_abs_self (u.im + 1)]
  have h2 := mul_le_mul h1 h1 (by linarith) (norm_nonneg _)
  unfold kap
  rw [le_div_iff₀ hy]
  nlinarith

private lemma polarisation {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] (A : Matrix n n R)
    (hA : Aᵀ = A) (i j : n) :
    (Pi.single i 1 + Pi.single j 1) ⬝ᵥ A *ᵥ (Pi.single i 1 + Pi.single j 1) -
      (Pi.single i 1 - Pi.single j 1) ⬝ᵥ A *ᵥ (Pi.single i 1 - Pi.single j 1) = 4 * A i j := by
  have hji : A j i = A i j := by simpa using congrFun (congrFun hA i) j
  simp only [mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
    mulVec_single_one, single_one_dotProduct, col_apply]
  rw [hji]
  ring

private lemma ofReal_comp_single_add {n : Type} [DecidableEq n] (i j : n) :
    ofReal ∘ (Pi.single i 1 + Pi.single j 1 : n → ℝ) = Pi.single i 1 + Pi.single j 1 := by
  ext k
  simp only [Function.comp_apply, Pi.add_apply, Pi.single_apply]
  split_ifs <;> simp

private lemma ofReal_comp_single_sub {n : Type} [DecidableEq n] (i j : n) :
    ofReal ∘ (Pi.single i 1 - Pi.single j 1 : n → ℝ) = Pi.single i 1 - Pi.single j 1 := by
  ext k
  simp only [Function.comp_apply, Pi.sub_apply, Pi.single_apply]
  split_ifs <;> simp

private lemma im_quadratic {n : Type} [Fintype n] (τ : Matrix n n ℂ) (w : n → ℝ) :
    ((ofReal ∘ w) ⬝ᵥ τ *ᵥ (ofReal ∘ w)).im = w ⬝ᵥ τ.map im *ᵥ w := by
  simp only [dotProduct, mulVec, Function.comp, im_sum, map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

private lemma transpose_eq_of_posSemidef {n : Type} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) : Aᵀ = A := by
  simpa [conjTranspose_eq_transpose_of_trivial] using hA.1.eq

private lemma dotProduct_mulVec_swap {n R : Type} [Fintype n] [CommSemiring R] (A : Matrix n n R)
    (hA : Aᵀ = A) (y z : n → R) : z ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ z := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]

private lemma sq_dotProduct_mulVec_le {n : Type} [Fintype n] (A : Matrix n n ℝ) (hA : A.PosSemidef)
    (y z : n → ℝ) : (y ⬝ᵥ A *ᵥ z) ^ 2 ≤ (y ⬝ᵥ A *ᵥ y) * (z ⬝ᵥ A *ᵥ z) := by
  have hs := dotProduct_mulVec_swap A (transpose_eq_of_posSemidef hA) y z
  have h := discrim_le_zero (a := z ⬝ᵥ A *ᵥ z) (b := 2 * (y ⬝ᵥ A *ᵥ z)) (c := y ⬝ᵥ A *ᵥ y)
    fun t => by
      have := hA.dotProduct_mulVec_nonneg (y + t • z)
      simp only [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hs] at this
      nlinarith [this]
  rw [discrim] at h
  nlinarith [h]

private lemma dotProduct_inv_mulVec_le {n : Type} [Fintype n] [DecidableEq n] (Y Y0 : Matrix n n ℝ)
    (k : ℝ) (hk : 0 ≤ k) (hY : Y.PosDef) (hY0 : Y0.PosDef)
    (hle : ∀ z, z ⬝ᵥ Y0 *ᵥ z ≤ k * (z ⬝ᵥ Y *ᵥ z)) (w : n → ℝ) :
    w ⬝ᵥ Y⁻¹ *ᵥ w ≤ k * (w ⬝ᵥ Y0⁻¹ *ᵥ w) := by
  have hY0s := transpose_eq_of_posSemidef hY0.posSemidef
  have hYw : Y *ᵥ (Y⁻¹ *ᵥ w) = w := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hY.isUnit), one_mulVec]
  have hY0w : Y0 *ᵥ (Y0⁻¹ *ᵥ w) = w := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hY0.isUnit), one_mulVec]
  have hq0 : 0 ≤ w ⬝ᵥ Y⁻¹ *ᵥ w := by simpa using hY.inv.posSemidef.dotProduct_mulVec_nonneg w
  set z := Y⁻¹ *ᵥ w
  set y := Y0⁻¹ *ᵥ w
  have hqz : z ⬝ᵥ Y *ᵥ z = w ⬝ᵥ z := by rw [hYw, dotProduct_comm]
  have hqy : y ⬝ᵥ Y0 *ᵥ z = w ⬝ᵥ z := by
    rw [← dotProduct_mulVec_swap Y0 hY0s y z, hY0w]
    exact dotProduct_comm _ _
  have hpy : y ⬝ᵥ Y0 *ᵥ y = w ⬝ᵥ y := by rw [hY0w, dotProduct_comm]
  have hp0 : 0 ≤ w ⬝ᵥ y := by
    rw [← hpy]
    simpa using hY0.posSemidef.dotProduct_mulVec_nonneg y
  have hcs := sq_dotProduct_mulVec_le Y0 hY0.posSemidef y z
  rw [hqy, hpy] at hcs
  have hz := hle z
  rw [hqz] at hz
  have h1 : (w ⬝ᵥ z) ^ 2 ≤ (w ⬝ᵥ y) * (k * (w ⬝ᵥ z)) :=
    hcs.trans (mul_le_mul_of_nonneg_left hz hp0)
  nlinarith [mul_nonneg hk hp0]

private lemma differentiableOn_quadratic {g : ℕ} (β : ℂ → SymmetricCoordinateSpace g) (hβ : AnalyticOnNhd ℂ β UpperHalfPlaneSet₃)
    (c : Fin g → ℂ) : DifferentiableOn ℂ (fun u => c ⬝ᵥ sym (β u) *ᵥ c) UpperHalfPlaneSet₃ := by
  have hp := differentiableOn_pi.mp hβ.differentiableOn
  have hc : ∀ i j : Fin g, DifferentiableOn ℂ (fun u => sym (β u) i j) UpperHalfPlaneSet₃ := by
    intro i j
    by_cases h : i ≤ j
    · simpa [sym, h] using hp ⟨(i, j), h⟩
    · simpa [sym, h] using hp ⟨(j, i), le_of_not_ge h⟩
  simp only [dotProduct, mulVec]
  exact DifferentiableOn.fun_sum fun i _ =>
    (DifferentiableOn.fun_sum fun j _ => (hc i j).mul_const _).const_mul _

private lemma quadratic_bounds (hS : K3a) {g : ℕ} (β : ℂ → SymmetricCoordinateSpace g) (hβ : AnalyticOnNhd ℂ β UpperHalfPlaneSet₃)
    (hmap : Set.MapsTo β UpperHalfPlaneSet₃ (HS g)) (w : Fin g → ℝ) {u : ℂ} (hu : u ∈ UpperHalfPlaneSet₃) :
    w ⬝ᵥ (sym (β I)).map im *ᵥ w ≤ kap u * (w ⬝ᵥ (sym (β u)).map im *ᵥ w) ∧
    ‖(ofReal ∘ w) ⬝ᵥ sym (β u) *ᵥ (ofReal ∘ w)‖ ≤
      kap u * (‖(ofReal ∘ w) ⬝ᵥ sym (β I) *ᵥ (ofReal ∘ w)‖ + w ⬝ᵥ (sym (β I)).map im *ᵥ w) := by
  have hk := one_le_kap hu
  rcases eq_or_ne w 0 with rfl | hw
  · have h0 : (ofReal ∘ (0 : Fin g → ℝ)) = 0 := by
      ext
      simp
    simp [h0]
  set f : ℂ → ℂ := fun v => (ofReal ∘ w) ⬝ᵥ sym (β v) *ᵥ (ofReal ∘ w)
  have him : ∀ v, (f v).im = w ⬝ᵥ (sym (β v)).map im *ᵥ w := fun v => im_quadratic _ _
  have hmaps : Set.MapsTo f UpperHalfPlaneSet₃ UpperHalfPlaneSet₃ := fun v hv => by
    have hv' : (sym (β v)).IsSymm ∧ ((sym (β v)).map im).PosDef := hmap hv
    show 0 < (f v).im
    rw [him]
    simpa using hv'.2.dotProduct_mulVec_pos hw
  obtain ⟨h1, h2⟩ := hS f (differentiableOn_quadratic β hβ _) hmaps u hu
  have hkpos : 0 < kap u := by linarith
  rw [div_le_iff₀ hkpos] at h1
  rw [← him, ← him]
  refine ⟨by linarith, ?_⟩
  have h3 : ‖f u‖ ≤ ‖f u - (starRingEnd ℂ) (f I)‖ + ‖f I‖ := by
    calc ‖f u‖ = ‖(f u - (starRingEnd ℂ) (f I)) + (starRingEnd ℂ) (f I)‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ = _ := by rw [Complex.norm_conj]
  have h4 : 0 ≤ ‖f I‖ := norm_nonneg _
  nlinarith

private lemma le_sum_sum {n : Type} [Fintype n] (f : n → n → ℝ) (hf : ∀ i j, 0 ≤ f i j) (i j : n) :
    f i j ≤ ∑ i, ∑ j, f i j :=
  (Finset.single_le_sum (fun j _ => hf i j) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, f i j)
      (fun i _ => Finset.sum_nonneg fun j _ => hf i j) (Finset.mem_univ i))

private lemma exists_entry_bound (hS : K3a) {g : ℕ} (v0 : SymmetricCoordinateSpace g) (hv0 : v0 ∈ HS g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ β : ℂ → SymmetricCoordinateSpace g, AnalyticOnNhd ℂ β UpperHalfPlaneSet₃ → Set.MapsTo β UpperHalfPlaneSet₃ (HS g) → β I = v0 →
      ∀ u ∈ UpperHalfPlaneSet₃, ∀ i j, ‖sym (β u) i j‖ ≤ kap u * K := by
  have hv0' : (sym v0).IsSymm ∧ ((sym v0).map im).PosDef := hv0
  let b : (Fin g → ℝ) → ℝ := fun w =>
    ‖(ofReal ∘ w) ⬝ᵥ sym v0 *ᵥ (ofReal ∘ w)‖ + w ⬝ᵥ (sym v0).map im *ᵥ w
  have hb : ∀ w, 0 ≤ b w := fun w => add_nonneg (norm_nonneg _) (by
    simpa using hv0'.2.posSemidef.dotProduct_mulVec_nonneg w)
  refine ⟨∑ i, ∑ j, (b (Pi.single i 1 + Pi.single j 1) + b (Pi.single i 1 - Pi.single j 1)),
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (hb _) (hb _), ?_⟩
  intro β hβ hmap hI u hu i j
  have hq : ∀ w, ‖(ofReal ∘ w) ⬝ᵥ sym (β u) *ᵥ (ofReal ∘ w)‖ ≤ kap u * b w := fun w => by
    simpa [hI] using (quadratic_bounds hS β hβ hmap w hu).2
  have hu' : (sym (β u)).IsSymm ∧ ((sym (β u)).map im).PosDef := hmap hu
  have h4 := polarisation (sym (β u)) hu'.1 i j
  rw [← ofReal_comp_single_add, ← ofReal_comp_single_sub] at h4
  have hk : 0 ≤ kap u := zero_le_one.trans (one_le_kap hu)
  have hsum := le_sum_sum (fun i j => b (Pi.single i 1 + Pi.single j 1) + b (Pi.single i 1 - Pi.single j 1))
    (fun _ _ => add_nonneg (hb _) (hb _)) i j
  have h1 : 4 * ‖sym (β u) i j‖ ≤ kap u * (b (Pi.single i 1 + Pi.single j 1) +
      b (Pi.single i 1 - Pi.single j 1)) := by
    have e : ‖(4 : ℂ) * sym (β u) i j‖ = 4 * ‖sym (β u) i j‖ := by simp
    rw [← e, ← h4, mul_add]
    exact (norm_sub_le _ _).trans (add_le_add (hq _) (hq _))
  have h2 := mul_le_mul_of_nonneg_left hsum hk
  nlinarith [norm_nonneg (sym (β u) i j)]

private lemma exists_inv_entry_bound (hS : K3a) {g : ℕ} (v0 : SymmetricCoordinateSpace g) (hv0 : v0 ∈ HS g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ β : ℂ → SymmetricCoordinateSpace g, AnalyticOnNhd ℂ β UpperHalfPlaneSet₃ → Set.MapsTo β UpperHalfPlaneSet₃ (HS g) → β I = v0 →
      ∀ u ∈ UpperHalfPlaneSet₃, ∀ i j, |((sym (β u)).map im)⁻¹ i j| ≤ kap u * K := by
  have hv0' : (sym v0).IsSymm ∧ ((sym v0).map im).PosDef := hv0
  let p : (Fin g → ℝ) → ℝ := fun w => w ⬝ᵥ ((sym v0).map im)⁻¹ *ᵥ w
  have hp : ∀ w, 0 ≤ p w := fun w => by
    simpa using hv0'.2.inv.posSemidef.dotProduct_mulVec_nonneg w
  refine ⟨∑ i, ∑ j, (p (Pi.single i 1 + Pi.single j 1) + p (Pi.single i 1 - Pi.single j 1)),
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (hp _) (hp _), ?_⟩
  intro β hβ hmap hI u hu i j
  have hu' : (sym (β u)).IsSymm ∧ ((sym (β u)).map im).PosDef := hmap hu
  have hk : 0 ≤ kap u := zero_le_one.trans (one_le_kap hu)
  have hle : ∀ z, z ⬝ᵥ (sym v0).map im *ᵥ z ≤ kap u * (z ⬝ᵥ (sym (β u)).map im *ᵥ z) := fun z => by
    simpa [hI] using (quadratic_bounds hS β hβ hmap z hu).1
  have hinv := dotProduct_inv_mulVec_le _ _ _ hk hu'.2 hv0'.2 hle
  set M := ((sym (β u)).map im)⁻¹
  have hMs : Mᵀ = M := transpose_eq_of_posSemidef hu'.2.inv.posSemidef
  have hM0 : ∀ w, 0 ≤ w ⬝ᵥ M *ᵥ w := fun w => by
    simpa using hu'.2.inv.posSemidef.dotProduct_mulVec_nonneg w
  have h4 := polarisation M hMs i j
  have hsum := le_sum_sum (fun i j => p (Pi.single i 1 + Pi.single j 1) + p (Pi.single i 1 - Pi.single j 1))
    (fun _ _ => add_nonneg (hp _) (hp _)) i j
  have ha := hinv (Pi.single i 1 + Pi.single j 1)
  have hb := hinv (Pi.single i 1 - Pi.single j 1)
  have ha0 := hM0 (Pi.single i 1 + Pi.single j 1)
  have hb0 := hM0 (Pi.single i 1 - Pi.single j 1)
  have hpa := mul_nonneg hk (hp (Pi.single i 1 + Pi.single j 1))
  have hpb := mul_nonneg hk (hp (Pi.single i 1 - Pi.single j 1))
  have h1 : 4 * |M i j| ≤ kap u * (p (Pi.single i 1 + Pi.single j 1) +
      p (Pi.single i 1 - Pi.single j 1)) := by
    rw [← abs_of_pos (four_pos : (0 : ℝ) < 4), ← abs_mul, ← h4, abs_le]
    constructor <;> nlinarith
  have h2 := mul_le_mul_of_nonneg_left hsum hk
  nlinarith [abs_nonneg (M i j)]

private lemma abs_mul_apply_le {n : Type} [Fintype n] (A B : Matrix n n ℝ) (a b : ℝ)
    (hA : ∀ i j, |A i j| ≤ a) (hB : ∀ i j, |B i j| ≤ b) (i j : n) :
    |(A * B) i j| ≤ Fintype.card n * (a * b) := by
  rw [mul_apply]
  calc |∑ k, A i k * B k j| ≤ ∑ k, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : n, a * b := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (hA i k) (hB k j) (abs_nonneg _) ((abs_nonneg _).trans (hA i k))
    _ = _ := by simp

private lemma abs_complexStructure_le {g : ℕ} (τ : Pt g) (a : ℝ) (ha : 1 ≤ a)
    (hX : ∀ i j, |τ.map re i j| ≤ a) (hY : ∀ i j, |τ.map im i j| ≤ a)
    (hM : ∀ i j, |(τ.map im)⁻¹ i j| ≤ a) (i j : Fin g ⊕ Fin g) :
    |SiegelComplexStructure τ i j| ≤ 2 * ((g : ℝ) + 1) ^ 2 * a ^ 3 := by
  have hXM := abs_mul_apply_le _ _ _ _ hX hM
  have hMX := abs_mul_apply_le _ _ _ _ hM hX
  have hXMX := abs_mul_apply_le _ _ _ _ hXM hX
  simp only [Fintype.card_fin] at hXM hMX hXMX
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  set t : ℝ := (g : ℝ) + 1
  have ht1 : 1 ≤ t := by linarith
  have hgt : (g : ℝ) ≤ t := by linarith
  have hta : 0 ≤ t ^ 2 * a ^ 3 := by positivity
  have ha2 : a * a ≤ a ^ 3 := by nlinarith
  have hga : (g : ℝ) * (a * a) ≤ t ^ 2 * a ^ 3 := by
    have h1 : t ≤ t ^ 2 := by nlinarith
    calc (g : ℝ) * (a * a) ≤ t * a ^ 3 := mul_le_mul hgt ha2 (by positivity) (by positivity)
      _ ≤ t ^ 2 * a ^ 3 := mul_le_mul_of_nonneg_right h1 (by positivity)
  have ha1 : a ≤ t ^ 2 * a ^ 3 := by
    have : a ≤ a ^ 3 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ t ^ 2 by nlinarith) (show 0 ≤ a ^ 3 by positivity)]
  have hggaa : (g : ℝ) * ((g : ℝ) * (a * a) * a) ≤ t ^ 2 * a ^ 3 := by
    have : (g : ℝ) * ((g : ℝ) * (a * a) * a) = ((g : ℝ) * (g : ℝ)) * a ^ 3 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [SiegelComplexStructure, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.neg_apply, abs_neg, Matrix.add_apply]
  · linarith [hXM i j]
  · linarith [abs_add_le (τ.map im i j) ((τ.map re * (τ.map im)⁻¹ * τ.map re) i j), hY i j, hXMX i j]
  · linarith [hM i j]
  · linarith [hMX i j]

theorem complexStructureGrowthOfSchwarzPick_holds : ComplexStructureGrowthOfSchwarzPick := by
  intro hS g v0 hv0
  obtain ⟨K1, hK1, h1⟩ := exists_entry_bound hS v0 hv0
  obtain ⟨K2, hK2, h2⟩ := exists_inv_entry_bound hS v0 hv0
  refine ⟨2 * ((g : ℝ) + 1) ^ 2 * (1 + K1 + K2) ^ 3, fun β hβ hmap hI u hu i j => ?_⟩
  have hk := one_le_kap hu
  have hL : 1 ≤ kap u * (1 + K1 + K2) := by nlinarith
  have hb : ∀ z : ℂ, ‖z‖ ≤ kap u * K1 → |z.re| ≤ kap u * (1 + K1 + K2) ∧
      |z.im| ≤ kap u * (1 + K1 + K2) := fun z hz =>
    ⟨(abs_re_le_norm z).trans (hz.trans (by nlinarith)),
      (abs_im_le_norm z).trans (hz.trans (by nlinarith))⟩
  have key := abs_complexStructure_le (sym (β u)) _ hL
    (fun i j => by simpa using (hb _ (h1 β hβ hmap hI u hu i j)).1)
    (fun i j => by simpa using (hb _ (h1 β hβ hmap hI u hu i j)).2)
    (fun i j => (h2 β hβ hmap hI u hu i j).trans (by nlinarith)) i j
  calc |SiegelComplexStructureOfCoords (β u) i j| = |SiegelComplexStructure (sym (β u)) i j| := rfl
    _ ≤ _ := key
    _ = _ := by ring

end SiegelZilberPink.AxSchanuelOnArc
