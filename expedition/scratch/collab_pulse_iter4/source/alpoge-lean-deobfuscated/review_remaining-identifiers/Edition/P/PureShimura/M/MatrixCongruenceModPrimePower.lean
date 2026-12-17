/- Reading edition
Develops entrywise congruence of matrices modulo pᵏ, proving reflexivity, symmetry,
transitivity, multiplicativity, cancellation by units, reduction to characteristic p, and
lifting of graded automorphisms from p-adic quotients.
-/

import P.PureShimura.F.FactorialUnitsAndGroupMembership
import P.PureShimura.L.LieCocycleCoboundaryIdentities

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.GaloisTorusUnits
open Matrix LatticeModel LatticeModel.TriBits
open Transfer4 (WeightedLieData)
open Lie (isAutomorphismMatrix)
open FiniteGrowthAlgebra (G TaggedSlotIndex IsGoodRing)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : SquareMatrix n A}

theorem trace_zero_on_real_span (γ : FiniteGrowthAlgebra.TaggedIndex H A) {S} {y : Vec2 n A} (h : ∀ a, -H.wt a ∉ S → (killingMatrix2 H.L A *ᵥ y) a = 0) : y ∈ FiniteGrowthAlgebra.supportedOn2 H A S := by
  obtain ⟨v, a, b, -⟩ := FiniteGrowthAlgebra.exists_projection_supportedOn (H := H) S y
  have : killingMatrix2 H.L A *ᵥ (v - y) = 0 := funext fun i => by
    by_cases e : -H.wt i ∈ S
    · exact FiniteGrowthAlgebra.killingMatrix_mulVec_apply_eq_zero b (not_not.2 e)
    · rw [mulVec_sub, Pi.sub_apply, FiniteGrowthAlgebra.killingMatrix_mulVec_apply_eq_zero a e, h i e, sub_zero]; rfl
  have : v - y = 0 := by rw [← one_mulVec (v - y), ← nonsing_inv_mul _ γ.killingMatrix2, ← mulVec_mulVec, this, mulVec_zero]
  exact sub_eq_zero.1 this ▸ a
theorem sum_ad_killing_inv (u : IsUnit (killingMatrix2 H.L A).det) : ∑ i, ad H.L A ((killingMatrix2 H.L A)⁻¹ *ᵥ Pi.single i 1) * ad H.L A (Pi.single i 1) = 1 := by
  have d : ∀ i x, ((killingMatrix2 H.L A)⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ killingMatrix2 H.L A *ᵥ x = x i := fun i x => by
    rw [L.killing_symm, mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec, dotProduct_single, mul_one]
  have : killingMatrix2 H.L A * ∑ i, ad H.L A ((killingMatrix2 H.L A)⁻¹ *ᵥ Pi.single i 1) * ad H.L A (Pi.single i 1) = killingMatrix2 H.L A := L.matrix_ext_of_dot_mul_vec fun x y => by
    rw [L.killing_eq_trace_ad_mul, ← mulVec_mulVec, sum_mulVec, mulVec_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mulVec_mulVec, ← neg_neg (x ⬝ᵥ _), ← L.killing_ad_mulVec_left, L.ad_mul_vec_antisymm _ x, L.ad_mul_vec_antisymm _ y, mulVec_neg, neg_dotProduct, dotProduct_neg,
      neg_neg, L.killing_ad_mulVec_left, neg_neg, d, mulVec_mulVec, mulVec_single_one]; rfl
  rw [← nonsing_inv_mul_cancel_left _ (∑ i, _) u, this, nonsing_inv_mul _ u]
theorem exists_lift_sqZero (γ : FiniteGrowthAlgebra.TaggedIndex H A) (q : A →+* B) (s : Function.Surjective q) (sq : ∀ x ∈ RingHom.ker q, ∀ y ∈ RingHom.ker q, x * y = 0)
    {h : SquareMatrix n B} (a : isLatticeAutomorphism H Λ h) : ∃ g, isLatticeAutomorphism H Λ g ∧ g.map q = h := by
  classical
  have un : ∀ g : SquareMatrix n A, g.map q = h → IsUnit g.det := fun g e => by
    obtain ⟨y, hy⟩ := (bounded_det2 a).exists_right_inv
    obtain ⟨y, rfl⟩ := s y
    have : g.det * y - 1 ∈ RingHom.ker q := by
      rw [RingHom.mem_ker, map_sub, map_mul, q.map_det, RingHom.mapMatrix_apply, e, hy, map_one, sub_self]
    exact .of_mul_eq_one (y * (2 - g.det * y)) (by linear_combination -sq _ this _ this)
  choose t ht using s
  let g : SquareMatrix n A := of fun i j => if H.wt i - H.wt j ∈ Λ then t (h i j) else 0
  have e : g.map q = h := Matrix.ext fun i j => by
    by_cases z : H.wt i - H.wt j ∈ Λ
    · exact (congrArg q (if_pos z)).trans (ht _)
    · exact (congrArg q (if_neg z)).trans ((map_zero q).trans (mem_subfamily_iff.2 a.2 i j z).symm)
  have sg : g ∈ TaggedSlotIndex H A Λ := fun i j z => if_neg z
  have hI : ∀ x, (ad H.L A (g *ᵥ x) * g - g * ad H.L A x).map q = 0 := fun x => by
    rw [Matrix.map_sub _ (map_sub q), Matrix.map_mul, Matrix.map_mul, ← ad_map_ringHom, ← ad_map_ringHom, ← map_mulVec_comp3, e, a.1.2, sub_self]
  have N := ad_equivariant_correction (L.adLinear H.L A) L.ad_mul_vec_antisymm L.base_scale_input (sum_ad_killing_inv γ.killingMatrix2) (fun y => by
      rw [← L.ad_eq_ad_linear, ← mul_nonsing_inv_cancel_right _ (ad H.L A y)ᵀ γ.killingMatrix2, L.ad_transpose_killing, neg_mul, mul_neg, mul_assoc,
        nonsing_inv_mul_cancel_left _ _ γ.killingMatrix2])
    sq (mul_nonsing_inv _ (un g e)) (fun x i j => congrFun₂ (hI x) i j) rfl
  simp only [← L.ad_eq_ad_linear] at N
  refine (fun {f : SquareMatrix n A} (N : L.harm H.L f) (s : f ∈ TaggedSlotIndex H A Λ) (e' : f.map q = h) =>
    (⟨f, ⟨⟨(isUnit_iff_isUnit_det _).2 (un _ e'), N⟩, mem_subfamily_iff.1 s⟩, e'⟩ : ∃ g, isLatticeAutomorphism H Λ g ∧ g.map q = h)) N
      (sub_mem sg (sum_mem fun i _ => ?_)) ?_
  · have s1 := FiniteGrowthAlgebra.single_mem_supportedOn (H := H) (R := A) (S := {H.wt i}) rfl
    refine FiniteGrowthAlgebra.mul_mem_graded_of_add_mem (S := {v | v + H.wt i ∈ Λ}) (S' := {v | v - H.wt i ∈ Λ})
      (FiniteGrowthAlgebra.ad_mem_graded_of_support (FiniteGrowthAlgebra.mulVec_mem_supportedOn_of_graded sg (trace_zero_on_real_span γ (S := {-H.wt i}) fun b z => ?_) ?_)) (sub_mem (FiniteGrowthAlgebra.mul_mem_graded_of_add_mem (S := {v | v - H.wt i ∈ Λ})
        (FiniteGrowthAlgebra.ad_mem_graded_of_support (FiniteGrowthAlgebra.mulVec_mem_supportedOn_of_graded sg s1 ?_)) sg fun v x w y => ?_) (FiniteGrowthAlgebra.mul_mem_graded_of_add_mem sg (FiniteGrowthAlgebra.ad_mem_graded_of_support s1) ?_)) fun v x w y => ?_
    · rw [mulVec_mulVec, mul_nonsing_inv _ γ.killingMatrix2, one_mulVec]; exact Pi.single_eq_of_ne (fun f => z (by rw [f]; rfl)) _
    · rintro v x _ rfl; simpa using x
    · rintro v x _ rfl; simpa using x
    · have := Λ.add_mem x y; rwa [sub_add_eq_add_sub] at this
    · rintro v x _ rfl; simpa using x
    · exact Set.mem_of_eq_of_mem (show v + w = v + H.wt i + (w - H.wt i) by abel) (Λ.add_mem x y)
  · rw [Matrix.map_sub _ (map_sub q), e, sub_eq_self, ← RingHom.mapMatrix_apply, map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [RingHom.mapMatrix_apply, Matrix.map_mul, hI, mul_zero]

theorem iff_map_mk_eq : tailComplementSum p k g g' ↔ g.map (mk (span {(p : A) ^ k})) = g'.map (mk (span {(p : A) ^ k})) :=
  (forall₂_congr fun _ _ => Ideal.Quotient.eq.symm).trans Matrix.ext_iff
theorem iff_exists_smul : tailComplementSum p k g g' ↔ ∃ X, g = g' + (p : A) ^ k • X := ⟨fun h => by
    choose X hX using fun i j => Ideal.mem_span_singleton.1 (h i j)
    exact ⟨of X, eq_add_of_sub_eq' (Matrix.ext hX)⟩,
  fun ⟨X, e⟩ i j => Ideal.mem_span_singleton.2 ⟨X i j, congrFun₂ (sub_eq_of_eq_add' e) i j⟩⟩
theorem padic_congr_refl : tailComplementSum p k g g := iff_map_mk_eq.2 rfl
theorem symm14 (h : tailComplementSum p k g g') : tailComplementSum p k g' g := iff_map_mk_eq.2 (iff_map_mk_eq.1 h).symm
theorem trans10 (h : tailComplementSum p k g g') (h' : tailComplementSum p k g' g'') : tailComplementSum p k g g'' := iff_map_mk_eq.2 ((iff_map_mk_eq.1 h).trans (iff_map_mk_eq.1 h'))
theorem mul22 {f f' : SquareMatrix n A} (h : tailComplementSum p k g g') (h' : tailComplementSum p k f f') : tailComplementSum p k (g * f) (g' * f') :=
  iff_map_mk_eq.2 (by rw [Matrix.map_mul, Matrix.map_mul, iff_map_mk_eq.1 h, iff_map_mk_eq.1 h'])
theorem mono24 {j : ℕ} (e : j ≤ k) (h : tailComplementSum p k g g') : tailComplementSum p j g g' := fun a b =>
  Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ e) (h a b)
theorem map23 (h : tailComplementSum p k g g') (f : A →+* B) : tailComplementSum p k (g.map f) (g'.map f) := fun i j => Ideal.mem_span_singleton.2 (by
  simpa using map_dvd f (Ideal.mem_span_singleton.1 (h i j)))
theorem padic_congr_zero : tailComplementSum p 0 g g' := fun _ _ => Ideal.mem_span_singleton.2 (by simp)
theorem padic_congr_cancel_unit_right {f : SquareMatrix n A} (u : IsUnit f.det) (h : tailComplementSum p k (g * f) (g' * f)) : tailComplementSum p k g g' := by
  simpa only [mul_nonsing_inv_cancel_right _ _ u] using mul22 h (padic_congr_refl (g := f⁻¹))
theorem map_eq_of_congr_succ_char_p (h : tailComplementSum p (k + 1) g g') {f : A →+* B} (e : (p : B) = 0) : g.map f = g'.map f := Matrix.ext fun i j =>
  sub_eq_zero.1 (by simpa [e] using map23 h f i j)
theorem weightedProductSum (P : TorsionApproximation p A) {x : A} (h : ∀ j, mk (span {(p : A) ^ j}) x = 0) : x = 0 :=
  AuxiliaryHypothesis.eq_zero_of_dvd_all_pow P.2 fun j => Ideal.span_singleton_pow (p : A) j ▸ Ideal.Quotient.eq_zero_iff_mem.1 (h j)
theorem isUnit_of_isUnit_mk (P : TorsionApproximation p A) {x : A} (h : IsUnit (mk (span {(p : A) ^ (k + 1)}) x)) : IsUnit x :=
  haveI := isLocalHom_of_le_jacobson_bot (span {(p : A) ^ (k + 1)})
    ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.pow_mem_of_mem _ (base_scale_input P) _ k.succ_pos))
  (isUnit_map_iff _ x).1 h
theorem of_forall_mod_pow (P : TorsionApproximation p A) (h : ∀ j, isLatticeAutomorphism H Λ (g.map (mk (span {(p : A) ^ j})))) : isLatticeAutomorphism H Λ g :=
  ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_of_isUnit_mk (k := 0) P (by rw [RingHom.map_det]; exact bounded_det2 (h 1))), fun x => Matrix.ext fun a b =>
    sub_eq_zero.1 (weightedProductSum P fun j => by
      have := (h j).1.2 (mk _ ∘ x)
      rw [map_mulVec_comp3, ad_map_ringHom, ad_map_ringHom, ← Matrix.map_mul, ← Matrix.map_mul] at this
      exact (map_sub _ _ _).trans (sub_eq_zero.2 (congrFun₂ this a b)))⟩,
   mem_subfamily_iff.1 fun a b z => weightedProductSum P fun j => mem_subfamily_iff.2 (h j).2 a b z⟩
theorem exists_automorphism_lift_of_mod (γ : IsGoodRing H A) (P : TorsionApproximation p A) (a : isLatticeAutomorphism H Λ (g.map (mk (span {(p : A) ^ (k + 1)})))) :
    ∃ g', isLatticeAutomorphism H Λ g' ∧ tailComplementSum p (k + 1) g' g := by
  have le : ∀ {i j : ℕ}, i ≤ j → span {(p : A) ^ j} ≤ span {(p : A) ^ i} := fun e =>
    Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ e)
  let X := fun j => {f : SquareMatrix n A // isLatticeAutomorphism H Λ (f.map (mk (span {(p : A) ^ (k + 1 + j)})))}
  have st : ∀ j (f : X j), ∃ f' : X (j + 1), tailComplementSum p (k + 1 + j) f'.1 f.1 := fun j f => by
    obtain ⟨y, hy, e⟩ := exists_lift_sqZero (γ.map (mk _)).toTaggedIndex (Ideal.Quotient.factor (le (k + 1 + j).le_succ))
      (Ideal.Quotient.factor_surjective _) (fun x hx y hy => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
        refine (map_mul _ x y).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (le (j := k + 1 + j + (k + 1 + j)) (by omega) ?_))
        rw [pow_add, ← Ideal.span_singleton_mul_span_singleton]
        exact Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.1 hx) (Ideal.Quotient.eq_zero_iff_mem.1 hy)) f.2
    choose t ht using fun a b => Ideal.Quotient.mk_surjective (y a b)
    obtain rfl : (of t).map (mk _) = y := Matrix.ext ht
    exact ⟨⟨of t, hy⟩, iff_map_mk_eq.2 e⟩
  choose F hF using st
  let s : ∀ j, X j := Nat.rec ⟨g, a⟩ F
  have hs : ∀ j, tailComplementSum p (k + 1 + j) (s (j + 1)).1 (s j).1 := fun j => hF j _
  choose t ht using fun a b => AuxiliaryHypothesis.exists_limit_of_successive P.2 (fun j => (s j).1 a b) fun j =>
    Ideal.span_singleton_pow (p : A) j ▸ mono24 (by omega) (symm14 (hs j)) a b
  have ht' : ∀ j, tailComplementSum p j (of t) (s j).1 := fun j => symm14 fun a b => Ideal.span_singleton_pow (p : A) j ▸ ht a b j
  have h0 : ∀ j, tailComplementSum p (k + 1) (s j).1 g := Nat.rec padic_congr_refl fun j h => trans10 (mono24 (by omega) (hs j)) h
  exact ⟨of t, of_forall_mod_pow P fun j => iff_map_mk_eq.1 (ht' j) ▸ map_ringHom2 (s j).2 (Ideal.Quotient.factor (le (by omega))),
    trans10 (ht' (k + 1)) (h0 (k + 1))⟩

theorem main_assembly5 : LiftingAlongPowers := fun _ _ _ σ => let ⟨c, c0, std_properties⟩ := σ.std_properties
  ⟨c, c0, fun _ _ _ hp hc _ A _ _ k P hkPos => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkPos.ne'
    exact exists_automorphism_lift_of_mod (std_properties c le_rfl A (factorial_isUnit_of_lt_prime hp hc (base_scale_input P))).1 P⟩

end PureShimura2.FrobeniusChartsAndTransfer.GaloisTorusUnits
