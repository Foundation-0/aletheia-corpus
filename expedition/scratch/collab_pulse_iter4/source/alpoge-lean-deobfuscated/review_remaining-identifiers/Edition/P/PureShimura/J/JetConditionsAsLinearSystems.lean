/- Reading edition
Rewrites low-order jet congruences for weight minus one coordinates as finite complex
linear systems, then combines coefficient height bounds and projection lemmas to bound
heights of conjugating matrices.
-/

import P.PureShimura.E.EtaleTransferOfHeightGrowth
import P.PureShimura.W.WeightScalingAndFrobeniusModels
set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.AuxiliaryHypothesis
open Matrix MvPowerSeries LatticeModel LatticeModel.TriBits LatticeModel.AuxiliaryHypothesis
open W.CramerKernelSpan (mono hSizeBound18 representativeOrZero topPath)

theorem exists_uniform_bound_of_ratio_solution (ρ α β : Type) [Fintype ρ] [Fintype α] [Fintype β] : ∃ K : ℕ, ∀ (B : ℝ) (M : Matrix ρ (Option α) ℂ)
    (M' : Matrix ρ β ℂ) (x : α → ℂ), 1 ≤ B → (∀ i j, HasBoundedDenominator2 B (M i j)) → (∀ i j, HasBoundedDenominator2 B (M' i j)) →
    (∀ u, (∃ c, M *ᵥ u = M' *ᵥ c) ↔ ∀ i, u (some i) = u none * x i) → ∀ i, HasBoundedDenominator2 (K * B) (x i) := by
  obtain ⟨K, h⟩ := proj ρ (Option α) β
  set r := Fintype.card (Option α)
  refine ⟨r * (K + r), fun B M M' x hxMem a b c i => ?_⟩
  obtain ⟨L, l1, routing_lower_bound⟩ := h B M M' hxMem a b
  obtain ⟨v, ⟨v1, v2⟩, v0⟩ := representativeOrZero (j := none) (hSizeBound18 _ _ L _ r (by positivity) l1
    ((Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℂ).le) (fun o => o.elim 1 x)
    (congrFun ((routing_lower_bound _).1 ((c _).2 fun i => (one_mul _).symm)))) one_ne_zero
  refine uniformGaloisWitnessDegree_mono ⟨_, v0, v2 none, (c v).1 ((routing_lower_bound v).2 (funext v1)) i ▸ v2 _⟩ ?_
  have hRCastNonneg : (0 : ℝ) ≤ r := r.cast_nonneg
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hxMem (mul_nonneg hRCastNonneg hRCastNonneg)]

section
variable {A : Type} [CommRing A]
theorem derivation_mem_pow_of_mem_pow_succ (D : right2 A) {I : Ideal A} (k : ℕ) {f : A} (h : f ∈ I ^ (k + 1)) : D f ∈ I ^ k := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [pow_succ'] at h
    refine Submodule.mul_induction_on h (fun a ha b hb => ?_) fun a b ha hb => by rw [map_add]; exact add_mem ha hb
    rw [map_mul_eq_leibniz]
    exact add_mem (mul_mem_pow_succ ha (ih hb)) (Ideal.mul_mem_right _ _ hb)
theorem exists_derivation_linear_combination2 {κ : Type} [Fintype κ] (c : κ → A) (d : κ → right2 A) : ∃ D : right2 A, ∀ f, D f = ∑ j, c j * d j f :=
  ⟨∑ j, c j • d j, fun f => (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℤ) (A := A) (M := A)) (fun j => c j • d j) _) f).trans (Finset.sum_apply _ _ _)⟩
theorem mem_maxIdeal_pow_iff {σ : Type} [Fintype σ] {k : ℕ} {f : MvPowerSeries σ A} : f ∈ varIdeal σ A ^ k ↔ ∀ ν : σ →₀ ℕ, ν.degree < k → coeff ν f = 0 := by
  have := mem_map_C_sup_pow_iff_coeff (σ := σ) (⊥ : Ideal A) k f
  rw [Ideal.map_bot, bot_sup_eq] at this
  refine this.trans (forall_congr' fun ν => ?_)
  by_cases h : ν.degree < k
  · rw [← Ideal.zero_eq_bot, zero_pow (by omega), Ideal.zero_eq_bot, Ideal.mem_bot, imp_iff_right h]
  · simp [h, Nat.sub_eq_zero_of_le (not_lt.1 h)]
end

variable (s : TaggedSlotIndex) {d : ℕ}
def BoxTagIndex (W : Vec2 s.s.N (FormalCoordinateData d ℂ)) (a : Vec2 s.s.N ℂ) (c : Fin d → FormalCoordinateData d ℂ) : Prop := ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 →
  (ex s.H (-W) *ᵥ (C ∘ a)) i - ∑ j, c j * partialDeriv j (W i) ∈ varIdeal (Fin d) ℂ ^ 3
theorem tagged_index_complex : TaggedIndex s.H s.μ ℂ := (tagged_index_rat s).map (algebraMap ℚ ℂ)
variable {s} {Λ : FiniteGrowthAlgebra.AuxVar2 s.l} {q : SquareMatrix s.s.N ℂ} {W Z : Vec2 s.s.N (FormalCoordinateData d ℂ)} {a b : Vec2 s.s.N ℂ} {c : Fin d → FormalCoordinateData d ℂ}
theorem activeKeysBounded_of_support {A B : Type} [CommRing A] [CommRing B] {u : Vec2 s.s.N A} {v : Vec2 s.s.N B} (h : ActiveKeysBounded s.H s.μ Λ u)
    (e : ∀ i, u i = 0 → v i = 0) : ActiveKeysBounded s.H s.μ Λ v := fun i z => h i (mt (e i) z)
theorem active_keys_bounded_top {A : Type} [CommRing A] {u : Vec2 s.s.N A} (h : ActiveKeysBounded s.H s.μ Λ u) : ActiveKeysBounded s.H s.μ ⊤ u := fun i z => ⟨(h i z).1, trivial⟩

theorem jet_condition_iff_of_conjugate (hq : Lie.isAutomorphismMatrix s.H.L q) (hW : ActiveKeysBounded s.H s.μ ⊤ W) (hDataZ : ActiveKeysBounded s.H s.μ ⊤ Z)
    (f : isWeightTriangular s.H s.μ (ex s.H (-Z) * q.map C * ex s.H W)) : BoxTagIndex s W a c ↔ BoxTagIndex s Z (q *ᵥ a) c := by
  have G : TaggedIndex s.H s.μ (FormalCoordinateData d ℂ) := (tagged_index_complex s).map C
  have hNegZBounded : ActiveKeysBounded s.H s.μ ⊤ (-Z) := activeKeysBounded_of_support hDataZ fun i => neg_eq_zero.2
  have hNegWBounded : ActiveKeysBounded s.H s.μ ⊤ (-W) := activeKeysBounded_of_support hW fun i => neg_eq_zero.2
  obtain ⟨k, hk⟩ : ∃ k, k = ex s.H (-Z) * q.map C * ex s.H W := ⟨_, rfl⟩
  have hkBounded : isLatticeAutomorphism s.H ⊤ k := hk ▸ bounded_mul4 (bounded_mul4 (G.exp_isLatticeAutomorphism hNegZBounded) (map_ringHom2 (g := q) (Λ := ⊤) ⟨hq, fun _ _ _ => trivial⟩ C)) (G.exp_isLatticeAutomorphism hW)
  rw [← hk] at f
  have h1 : ∀ j i, s.H.wt i ⬝ᵥ s.μ = -1 → (k *ᵥ (partialDeriv j ∘ W)) i = partialDeriv j (Z i) := fun j i w => by
    have l1 : ActiveKeysBounded s.H s.μ ⊤ (partialDeriv j ∘ (-Z)) := activeKeysBounded_of_support hNegZBounded fun i e => (congrArg (partialDeriv j) e).trans (map_zero _)
    have e : k.map (partialDeriv j) = ad s.H.L _ (k *ᵥ (partialDeriv j ∘ W) + partialDeriv j ∘ (-Z)) * k := by
      rw [L.ad_add, add_mul, ← hkBounded.1.2, hk, matrix_derivation_mul, matrix_derivation_mul, map_derivation_eq G _ hNegZBounded l1, map_derivation_eq G _ hW (activeKeysBounded_of_support hW fun i e =>
        (congrArg (partialDeriv j) e).trans (map_zero _)), show (q.map C).map (partialDeriv j) = 0 from Matrix.ext fun _ _ => partial_deriv_C j _,
        (G.exp_isLatticeAutomorphism hNegZBounded).1.2, G.ex_lo_eq hNegZBounded l1]
      noncomm_ring
    have := G.weightDifference (isWeightTriangular_iff_subFamily.1 (weightLowerTriangular_of_mul_right f (bounded_det2 hkBounded).isRegular (e ▸ show isWeightTriangular s.H s.μ (k.map (partialDeriv j)) from fun a b h => (congrArg (partialDeriv j) (f a b h)).trans (map_zero _)))) i
    refine eq_of_add_neg_eq_zero ((congrArg _ (map_neg (partialDeriv j) (Z i)).symm).trans (by_contra fun z => ?_))
    have : 0 ≤ s.H.wt i ⬝ᵥ s.μ := this z
    omega
  have h2 : ∀ {g : SquareMatrix _ (FormalCoordinateData d ℂ)} {v}, isWeightTriangular s.H s.μ g → (∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → v i ∈ varIdeal (Fin d) ℂ ^ 3) →
      ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → (g *ᵥ v) i ∈ varIdeal (Fin d) ℂ ^ 3 := fun f h i w => mulVec_apply_mem_of_support _ _ fun j z => h j (by
    have := not_lt.1 (mt (f i j) z)
    have := abs_le.1 (G.w j)
    omega)
  let v := ex s.H (-W) *ᵥ (C ∘ a) - ∑ j, c j • (partialDeriv j ∘ W)
  have h3 : ∀ i, v i = (ex s.H (-W) *ᵥ (C ∘ a)) i - ∑ j, c j * partialDeriv j (W i) := fun i => by simp [v]
  have h4 : ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → (k *ᵥ v) i = (ex s.H (-Z) *ᵥ (C ∘ (q *ᵥ a))) i - ∑ j, c j * partialDeriv j (Z i) := fun i w => by
    have := G.ex_neg_mul_ex hNegWBounded
    rw [neg_neg] at this
    rw [mulVec_sub, mulVec_sum, Pi.sub_apply, Finset.sum_apply]
    simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul, h1 _ i w]
    rw [mulVec_mulVec, hk, mul_assoc, this, mul_one, ← mulVec_mulVec, map_mulVec_comp3]
  refine ⟨fun h i w => h4 i w ▸ h2 f (fun i w => (h3 i).symm ▸ h i w) i w, fun h i w => ?_⟩
  have := h2 (inv10 f (bounded_det2 hkBounded)) (fun i w => (h4 i w).symm ▸ h i w) i w
  rwa [mulVec_mulVec, nonsing_inv_mul _ (bounded_det2 hkBounded), one_mulVec, h3] at this

section
variable (hd : negOneWeightCard s Λ = d) (hDataZ : ActiveKeysBounded s.H s.μ Λ Z)
  (inj : Function.Injective (of fun a k => coeff (Finsupp.single k 1) (Z a)).mulVec)
include hd hDataZ inj

theorem height_bound_of_growth_and_placement {v : Vec2 s.s.N (FormalCoordinateData d ℂ)} (h : ActiveKeysBounded s.H s.μ Λ v) : ∃ c : Fin d → FormalCoordinateData d ℂ, ∀ i, v i = ∑ j, c j * partialDeriv j (Z i) := by
  have e := (Finite.equivFinOfCardEq hd).symm
  have sj : ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ → ∃ a, (e a).1 = i := fun i w =>
    (e.surjective ⟨i, w⟩).imp fun _ => congrArg Subtype.val
  have z : ∀ i, ¬ (s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ) → Z i = 0 := fun i h => by_contra fun y => h (hDataZ i y)
  have u : IsUnit (of fun a j => partialDeriv j (Z (e a).1)).det := by
    rw [isUnit_iff_constantCoeff, RingHom.map_det, ← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit,
      show constantCoeff.mapMatrix (of fun a j => partialDeriv j (Z (e a).1)) = of fun a j => coeff (Finsupp.single j 1) (Z (e a).1) from
        Matrix.ext fun a j => show constantCoeff (pderiv j (Z (e a).1)) = _ by simpa using coeff_pderiv (i := j) (Z (e a).1) 0]
    refine fun x y l => inj (funext fun i => ?_)
    by_cases w : s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ
    · obtain ⟨a, rfl⟩ := sj i w
      exact congrFun l a
    · simp [mulVec, dotProduct, z i w]
  obtain ⟨c, hc⟩ : ∃ c, (of fun a j => partialDeriv j (Z (e a).1)) *ᵥ c = fun a => v (e a).1 :=
    ⟨(of fun a j => partialDeriv j (Z (e a).1))⁻¹ *ᵥ fun a => v (e a).1, by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]⟩
  refine ⟨c, fun i => ?_⟩
  by_cases w : s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ
  · obtain ⟨a, rfl⟩ := sj i w
    rw [← show _ = v (e a).1 from congrFun hc a]
    simp only [mulVec, dotProduct, of_apply, mul_comm]
  · simp only [z i w, show v i = 0 from by_contra fun y => w (h i y), map_zero, mul_zero, Finset.sum_const_zero]

theorem exp_mulVec_coord_eq_zero (hConstZero2 : ∀ i, constantCoeff (Z i) = 0) {i} (h : (ex s.H (-Z) *ᵥ (C ∘ b)) i ∈ varIdeal (Fin d) ℂ ^ 3) {Y : Vec2 s.s.N ℂ}
    (hY : ActiveKeysBounded s.H s.μ Λ Y) : (ex s.H Y *ᵥ b) i = 0 := by
  have G : TaggedIndex s.H s.μ (FormalCoordinateData d ℂ) := (tagged_index_complex s).map C
  have hCYBounded : ActiveKeysBounded s.H s.μ Λ (C ∘ Y : Vec2 _ (FormalCoordinateData d ℂ)) := activeKeysBounded_of_support hY fun i e => (congrArg C e).trans (map_zero _)
  obtain ⟨c, hc⟩ := height_bound_of_growth_and_placement hd hDataZ inj (v := -(C ∘ Y)) (activeKeysBounded_of_support hCYBounded fun i => neg_eq_zero.2)
  obtain ⟨D, hD⟩ := exists_derivation_linear_combination2 c partialDeriv
  have e : D ∘ (-Z) = C ∘ Y := funext fun i => (map_neg D _).trans (by rw [hD, ← hc]; exact neg_neg _)
  have st : ∀ b : Vec2 _ ℂ, D ((ex s.H (-Z) *ᵥ (C ∘ b)) i) = (ex s.H (-Z) *ᵥ (C ∘ (ad s.H.L ℂ Y *ᵥ b))) i := fun b => by
    have := congrFun (derivation_mulVec D (ex s.H (-Z)) (C ∘ b)) i
    rwa [map_derivation_eq G D (Z := -Z) (activeKeysBounded_of_support hDataZ fun i => neg_eq_zero.2) (e ▸ hCYBounded), e, show D ∘ C ∘ b = 0 from funext fun j => by simp [hD, partial_deriv_C],
      mulVec_zero, add_zero, ← mulVec_mulVec, ad_map_ringHom, map_mulVec_comp3] at this
  have c0 : ∀ (b : Vec2 _ ℂ) k, (ex s.H (-Z) *ᵥ (C ∘ b)) i ∈ varIdeal (Fin d) ℂ ^ (k + 1) → b i = 0 := fun b k h => by
    have := congrFun (map_mulVec_comp3 constantCoeff (ex s.H (-Z)) (C ∘ b)) i
    rw [G.map_ex, show constantCoeff ∘ (-Z) = 0 from funext fun j => by simp [hConstZero2],
      show ex s.H (0 : Vec2 _ ℂ) = 1 by simp [ex, L.ad_zero], one_mulVec] at this
    exact (constantCoeff_C _).symm.trans (this.trans (mem_maxIdeal_pow_iff.1 h 0 (by simp)))
  have h1 := derivation_mem_pow_of_mem_pow_succ D _ h
  rw [st] at h1
  have h2 := derivation_mem_pow_of_mem_pow_succ D _ h1
  rw [st] at h2
  simp only [ex, sq, add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, Pi.add_apply, Pi.smul_apply, c0 _ _ h, c0 _ _ h1,
    c0 _ 0 h2, smul_zero, add_zero]

theorem compat_locus_iff_exists_jet_coeffs (hConstZero2 : ∀ i, constantCoeff (Z i) = 0) : compatLocus s Λ b ↔ ∃ c, BoxTagIndex s Z b c := by
  classical
  refine ⟨fun h => ?_, fun ⟨c, h⟩ Y hY i w => not_imp_comm.1 fun z => exp_mulVec_coord_eq_zero hd hDataZ inj hConstZero2 ?_ (activeKeysBounded_of_support hY fun i => neg_eq_zero.2)⟩
  · refine (height_bound_of_growth_and_placement hd hDataZ inj (v := fun i => if s.H.wt i ⬝ᵥ s.μ = -1 then (ex s.H (-Z) *ᵥ (C ∘ b)) i else 0) fun i z => ?_).imp
      fun c hc i w => by rw [← hc, if_pos w, sub_self]; exact zero_mem _
    obtain ⟨w, z⟩ := ite_ne_right_iff.1 z
    refine ⟨w, by_contra fun y => z ?_⟩
    let U : Vec2 s.s.N (MvPolynomial (Fin s.s.N) ℂ) := fun a => if s.H.wt a ⬝ᵥ s.μ = -1 ∧ s.H.wt a ∈ Λ then .X a else 0
    have ev : ∀ {T : Type} [CommRing T] (τ : MvPolynomial (Fin s.s.N) ℂ →+* T), τ ((ex s.H (-U) *ᵥ (MvPolynomial.C ∘ b)) i) =
        (ex s.H (-(τ ∘ U)) *ᵥ (τ ∘ MvPolynomial.C ∘ b)) i := fun τ => by
      have := congrFun (map_mulVec_comp3 τ (ex s.H (-U)) (MvPolynomial.C ∘ b)) i
      rw [((tagged_index_complex s).map MvPolynomial.C).map_ex, show τ ∘ (-U) = -(τ ∘ U) from funext fun j => map_neg τ _] at this
      exact this.symm
    have P0 : (ex s.H (-U) *ᵥ (MvPolynomial.C ∘ b)) i = 0 := MvPolynomial.funext fun x => by
      rw [ev, map_zero, show MvPolynomial.eval x ∘ MvPolynomial.C ∘ b = b from funext fun j => MvPolynomial.eval_C _]
      exact by_contra fun z => y (h _ (fun a e => by_contra fun n => e (by simp [U, n])) i w z)
    have := ev (MvPolynomial.eval₂Hom C Z)
    rw [P0, map_zero, show MvPolynomial.eval₂Hom C Z ∘ MvPolynomial.C ∘ b = C ∘ b from funext fun j =>
      MvPolynomial.eval₂Hom_C _ _ _, show MvPolynomial.eval₂Hom C Z ∘ U = Z from funext fun a => by
        simp only [U, Function.comp_apply]
        split_ifs with n
        · exact MvPolynomial.eval₂Hom_X' _ _ _
        · exact (map_zero _).trans (by_contra fun e => n (hDataZ a (Ne.symm e)))] at this
    exact this.symm
  · simpa [show Z i = 0 from by_contra fun y => z (hDataZ i y).2] using h i w
end

variable (d) in
abbrev extendedDegree := {ν : Fin d →₀ ℕ // ν.degree < 3}
instance : Fintype (extendedDegree d) := (Finsupp.finite_of_degree_lt 3).fintype
variable (s d) in
abbrev NegWeightIndex := {i // s.H.wt i ⬝ᵥ s.μ = -1} × extendedDegree d
variable (W) in
def M₁ : Matrix (NegWeightIndex s d) (Fin s.s.N) ℂ := of fun z a => coeff z.2.1 (ex s.H (-W) z.1.1 a)
variable (W) in
def M₂ : Matrix (NegWeightIndex s d) (Fin d × extendedDegree d) ℂ := of fun z y => coeff z.2.1 (monomial y.2.1 1 * partialDeriv y.1 (W z.1.1))
def componentInterval (c : Fin d × extendedDegree d → ℂ) (j : Fin d) : FormalCoordinateData d ℂ := ∑ ν : extendedDegree d, C (c (j, ν)) * monomial ν.1 1
theorem jet_condition_iff_mul_vec_eq {c} : BoxTagIndex s W a (componentInterval c) ↔ M₁ W *ᵥ a = M₂ W *ᵥ c := by
  simp only [BoxTagIndex, mem_maxIdeal_pow_iff, funext_iff, Prod.forall, Subtype.forall, map_sub, sub_eq_zero, M₁, M₂, componentInterval, mulVec, dotProduct, of_apply,
    map_sum, Function.comp_apply, coeff_mul_C, Finset.sum_mul, mul_assoc, coeff_C_mul, Fintype.sum_prod_type, mul_comm (c _)]
theorem exists_truncated_jet_coeffs (c : Fin d → FormalCoordinateData d ℂ) : ∃ c', ∀ (W : Vec2 s.s.N _) a, BoxTagIndex s W a c → BoxTagIndex s W a (componentInterval c') := by
  refine ⟨fun y => coeff y.2.1 (c y.1), fun W a h i w => ?_⟩
  have := add_mem (h i w) (sum_mem (t := Finset.univ) fun j _ => Ideal.mul_mem_right (partialDeriv j (W i)) _
    (show c j - componentInterval (fun y => coeff y.2.1 (c y.1)) j ∈ _ from mem_maxIdeal_pow_iff.2 fun ν e => by
      rw [map_sub, componentInterval, map_sum, Finset.sum_eq_single ⟨ν, e⟩ (fun ν' _ n => by
        rw [coeff_C_mul, coeff_monomial_ne fun e => n (Subtype.ext e.symm), mul_zero]) (by simp), coeff_C_mul,
        coeff_monomial_same, mul_one, sub_self]))
  simpa only [sub_mul, Finset.sum_sub_distrib, sub_add_sub_cancel] using this

variable (s d) in
theorem small : ∃ c : ℕ, ∀ (X : ℝ) (W : Vec2 s.s.N (FormalCoordinateData d ℂ)), 2 ≤ X → (∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → HasBoundedDenominator2 X ((W i).coeff ν)) →
    (∀ i j, HasBoundedDenominator2 (X ^ c) (M₁ W i j)) ∧ ∀ i j, HasBoundedDenominator2 (X ^ c) (M₂ W i j) := by
  let ι := {z : ℝ × Vec2 s.s.N (FormalCoordinateData d ℂ) // 2 ≤ z.1 ∧ ∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → HasBoundedDenominator2 z.1 ((z.2 i).coeff ν)}
  have hX : ∀ i : ι, 2 ≤ i.1.1 := fun i => i.2.1
  have a : Vfin (lowDegreeCoeffSubring (Fin d) (polyGrowthSubring hX) (3 + 1)) fun i => i.1.2 := fun a ν e =>
    ⟨1, fun i => by rw [pow_one]; exact i.2.2 a ν (Nat.le_of_lt_succ e)⟩
  have b := Vfin.ad (H := s.H) (v := fun i : ι => -i.1.2) fun x => neg_mem (jet_subring_antitone (Nat.le_succ 3) (a x))
  have e : entrywiseIn (lowDegreeCoeffSubring (Fin d) (polyGrowthSubring hX) 3) fun i => ex s.H (-i.1.2) := fun x y => by
    simp only [ex, sq]
    exact add_mem (add_mem (entries_in_subring_one x y) (b x y)) (mul_mem (inv_mem_jet_subring_of_mul_eq_one hX (b := fun _ => Ring.inverse 2) (ofNat_mem _ 2)
      (funext fun _ => (mul_comm _ _).trans ((tagged_index_complex s).map C).eq_zero_of_zsmul_eq_zero)) (b.mul b x y))
  obtain ⟨c, hc⟩ := exists_uniform_galoisWitness_pow hX (fun (z : NegWeightIndex s d × (Fin s.s.N ⊕ Fin d × extendedDegree d)) i => z.2.elim (M₁ i.1.2 z.1) (M₂ i.1.2 z.1)) (by
    rintro ⟨z, y | y⟩
    · exact e _ _ _ z.2.2
    · exact mul_mem (monomial_mem_jet_subring y.2.1 (one_mem _)) (pderiv_mem_jet_subring y.1 (a z.1.1)) _ z.2.2)
  exact ⟨c, fun X W h h' => ⟨fun i j => hc (i, .inl j) ⟨(X, W), h, h'⟩, fun i j => hc (i, .inr j) ⟨(X, W), h, h'⟩⟩⟩

theorem conjugator_height_bound : SupportEquationsHeightBound := fun s hs => by
  choose c hc using small s
  choose K hK using fun d => proj (NegWeightIndex s d) (Fin s.s.N) (Fin d × extendedDegree d)
  choose K' hK' using fun d => exists_uniform_bound_of_ratio_solution (NegWeightIndex s d ⊕ NegWeightIndex s d) (Fin s.s.N) (Fin d × extendedDegree d)
  obtain ⟨n, hn⟩ := Finite.exists_le fun d : Fin (s.s.N + 1) => c d + K d + K' d
  refine ⟨n, fun X Λ q W Z hXLarge hq hW hDataZ h0 inj f hW' => ?_⟩
  have n1 : c (negOneWeightCard s Λ) + K (negOneWeightCard s Λ) + K' (negOneWeightCard s Λ) ≤ n :=
    hn ⟨negOneWeightCard s Λ, Nat.lt_succ_of_le ((Finite.card_subtype_le _).trans (Nat.card_fin _).le)⟩
  have hOneLeX : 1 ≤ X := by linarith
  have hPowSchedule : ∀ k : ℕ, c (negOneWeightCard s Λ) + k ≤ n → k * X ^ c (negOneWeightCard s Λ) ≤ X ^ n := fun k h => by
    linarith [scale2 hXLarge k (c (negOneWeightCard s Λ)), pow_le_pow_right₀ hOneLeX h]
  have t1 := fun a c => jet_condition_iff_of_conjugate (a := a) (c := c) hq hW (active_keys_bounded_top hDataZ) f
  have t2 := fun b => compat_locus_iff_exists_jet_coeffs (b := b) rfl hDataZ inj fun i => (h0 i).2
  obtain ⟨hWFirst, hWSecond⟩ := hc _ X W hXLarge hW'
  refine ⟨?_, fun e hZ' i j => ?_⟩
  · obtain ⟨L, l1, routing_lower_bound⟩ := hK _ _ _ _ (one_le_pow₀ hOneLeX) hWFirst hWSecond
    refine ⟨L, fun i j => bounded_alg_of_bounded_int (mono (l1 i j) (hPowSchedule _ (by omega))) (by positivity), fun a => ?_⟩
    simp only [← routing_lower_bound, ← jet_condition_iff_mul_vec_eq, t2, ← t1]
    exact ⟨fun ⟨c, h⟩ => (exists_truncated_jet_coeffs c).imp fun _ e => e _ _ h, fun ⟨c, h⟩ => ⟨_, h⟩⟩
  obtain ⟨hPathDeg, hPathBound⟩ := hc _ X Z hXLarge hZ'
  have q0 : HasBoundedDenominator2 (X ^ c (negOneWeightCard s Λ)) 0 := bounded_alg_of_bounded_int topPath (by positivity)
  refine uniformGaloisWitnessDegree_mono (hK' _ _ (of (Sum.elim (fun r o => o.elim (M₁ W r j) fun _ => 0) fun r o => o.elim 0 (M₁ Z r)))
    (fromRows (M₂ W) (M₂ Z)) (fun i => q i j) (one_le_pow₀ hOneLeX) ?_ ?_ (fun u => ?_) i) (hPowSchedule _ (by omega))
  · rintro (r | r) (_ | a)
    exacts [hWFirst _ _, q0, q0, hPathDeg _ _]
  · rintro (r | r) a
    exacts [hWSecond _ _, hPathBound _ _]
  have m : of (Sum.elim (fun r o => o.elim (M₁ W r j) fun _ => 0) fun r o => o.elim 0 (M₁ Z r)) *ᵥ u =
      Sum.elim (M₁ W *ᵥ Pi.single j (u none)) (M₁ Z *ᵥ (u ∘ some)) := funext (by
    clear * -
    rintro (r | r) <;> simp only [mulVec, dotProduct, Fintype.sum_option, Pi.single_apply, Sum.elim_inl, Sum.elim_inr, of_apply] <;>
      simp)
  have m' : (∀ i, u (some i) = u none * q i j) ↔ u ∘ some = q *ᵥ Pi.single j (u none) := by
    simp [funext_iff, mulVec, dotProduct, Pi.single_apply, mul_comm]
  simp only [m, m', fromRows_mulVec, Sum.elim_eq_iff, ← jet_condition_iff_mul_vec_eq]
  constructor
  · rintro ⟨c, h1, h2⟩
    refine sub_eq_zero.1 (hs _ fun Y hY i w => exp_mulVec_coord_eq_zero rfl hDataZ inj (fun i => (h0 i).2) ?_ (e ▸ hY))
    have := sub_mem (h2 i w) ((t1 _ _).1 h1 i w)
    rwa [sub_sub_sub_cancel_right, ← Pi.sub_apply, ← mulVec_sub, show C ∘ u ∘ some - C ∘ (q *ᵥ Pi.single j (u none)) =
      C ∘ (u ∘ some - q *ᵥ Pi.single j (u none)) from funext fun a => (map_sub _ _ _).symm] at this
  · intro h
    obtain ⟨c, h1⟩ := (t2 (u ∘ some)).1 fun _ _ _ _ _ => e ▸ trivial
    exact (exists_truncated_jet_coeffs c).imp fun _ e => ⟨e _ _ ((t1 _ _).2 (h ▸ h1)), e _ _ h1⟩

end PureShimura2.TangentSymplecticCorrespondence.AuxiliaryHypothesis
