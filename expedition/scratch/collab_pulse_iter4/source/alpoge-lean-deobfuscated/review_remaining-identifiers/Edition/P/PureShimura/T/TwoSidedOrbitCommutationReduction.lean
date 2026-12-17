/- Reading edition
Studies orbits of integer matrices under two-sided conjugation by congruence subgroup
elements, proving closure, induction, invariance and commutation lemmas, then assembling a
bounded-divisor dichotomy for commutation modulo primes.
-/

import P.PureShimura.P.PolynomialGrowthMatrixBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FinitenessEstimates.Ab
open Matrix PureShimura2.L PureShimura2.Datum2 PureShimura2.H
open PureShimura2.PrimeFiltrationFamily (int_cast_mulVec_rat arithmeticAction_mul_apply arithmeticAction_one_apply lie_image_span_mono)
open PureShimura2.LinearGroup (commutatorPreimage)
open PureShimura2.LinearGroup.HeightBoundedSubspaces (mem_commutatorPreimage_iff ad_cast_int)
open Siegel2.uniformHeightOrSubspace (Control IsShortProduct)
open Siegel2.uniformHeightOrSubspace.G (bound_mono8 isLinearApproach_one)
variable {D : Datum2} {G : Type} [Group G] {ρ : Bool → G →* D.level2 3} {𝒯 : Set (Bool → Vec2 D.n ℝ)} {A : Set G}

def toIntMatrix (R : Type) [CommRing R] : D.level2 3 →* SquareMatrix D.n R :=
  (Int.castRingHom R).mapMatrix.toMonoidHom.comp ((Units.coeHom _).comp (D.level2 3).subtype)
def congruenceCentralizer {R : Type} [CommRing R] (v : SquareMatrix D.n R) : Subgroup (D.level2 3) where
  carrier := {δ | Commute (toIntMatrix R δ) v}
  one_mem' := by change Commute _ _; rw [map_one]; exact Commute.one_left v
  mul_mem' a b := by change Commute _ _; rw [map_mul]; exact Commute.mul_left a b
  inv_mem' {a} h := Commute.units_inv_left (u := (toIntMatrix R).toHomUnits a) h
theorem endoRange (γ : D.level2 3) : toReal2 γ⁻¹.1.1 * toReal2 γ.1.1 = 1 := (cast_integral_matrix_inv_products γ.1).2
theorem toReal2_mul_inv_eq_one (γ : D.level2 3) : toReal2 γ.1.1 * toReal2 γ⁻¹.1.1 = 1 := (cast_integral_matrix_inv_products γ.1).1
theorem act_act_inv3 (γ : D.level2 3) (x : Vec2 D.n ℝ) : act2 γ.1 (act2 γ⁻¹.1 x) = x :=
  (arithmeticAction_mul_apply _ _ _).symm.trans ((congrArg (act2 · x) (mul_inv_cancel γ.1)).trans (arithmeticAction_one_apply x))
theorem intCast_ad_eq_ad_ratCast (a : Vec2 D.n ℤ) : toReal2 (ad D.L ℤ a) = ad D.L ℝ (countable_algebraicClosure_rat (matrixCentralizer a)) := by
  rw [ad_rat_cast_real, ad_cast_int]; exact Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
theorem scale_le_level_bound {B : ℝ} (hB : 2 ≤ B) (c : ℕ) : B ≤ B ^ (c + 1) := le_self_pow₀ (by linarith) (by omega)
section
variable (lv : F.CanonicalHeights2)
include lv
theorem isAut_unipotent_real (γ : D.level2 3) : IsAut2 D.L D.y₀ γ.1 := (((lv D 3).1 _).1 γ.2).1
theorem ad_action_eq_conj (γ : D.level2 3) (x : Vec2 D.n ℝ) : ad D.L ℝ (act2 γ.1 x) = toReal2 γ.1.1 * ad D.L ℝ x * toReal2 γ⁻¹.1.1 := ad_mul_vec_eq_conjugate (isAut_unipotent_real lv γ) x
theorem pairAd_conj_equivariant (γ δ : D.level2 3) (a b : Vec2 D.n ℝ) (y : SquareMatrix D.n ℤ) :
    toReal2 γ.1.1 * DomainSizeBound (act2 γ⁻¹.1 a) (act2 δ⁻¹.1 b) (toReal2 y) * toReal2 δ⁻¹.1.1 = DomainSizeBound a b (toReal2 (γ.1.1 * y * δ⁻¹.1.1)) := by
  rw [pairAd_apply, pairAd_apply, ad_action_eq_conj lv, ad_action_eq_conj lv, inv_inv, inv_inv, castReal_mul, castReal_mul]
  linear_combination (norm := noncomm_ring) toReal2_mul_inv_eq_one γ * ad D.L ℝ a * toReal2 γ.1.1 * toReal2 y * toReal2 δ⁻¹.1.1 -
    toReal2 γ.1.1 * toReal2 y * toReal2 δ⁻¹.1.1 * ad D.L ℝ b * toReal2_mul_inv_eq_one δ
theorem pairing_mem_span_conj (F : StructuralData ρ 𝒯) {i j Λ} (h : IsInvariant3 (ρ j) (ρ i) Λ) {τ} (m : τ ∈ 𝒯) {y} (hy : y ∈ Λ) (e : DomainSizeBound (τ j) (τ i) (toReal2 y) ∈ realSpan3 Λ)
    (γ : G) : DomainSizeBound (τ j) (τ i) (toReal2 ((ρ j γ).1.1 * y * (ρ i γ)⁻¹.1.1)) ∈ realSpan3 Λ := by
  have k := add_mem (F.key i j Λ h _ ((F.mem τ m).2 γ⁻¹) τ m _ (intCast_mem_realSpan hy)) e
  rw [pairAd_sub, map_inv, map_inv] at k
  exact pairAd_conj_equivariant lv (ρ j γ) (ρ i γ) _ _ y ▸ realSpan_mul_mem_of_stable (h γ) _ k
theorem ad_sub_mem_of_invariant (F : StructuralData ρ 𝒯) {W : RationalSubspace D.n} (h : ∀ γ, ∀ a ∈ W, castMap2 (ρ false γ).1 *ᵥ a ∈ W) {t t'} (ht : t ∈ 𝒯) (ht' : t' ∈ 𝒯)
    {x} (m : x ∈ project2 W) : ad D.L ℝ (t false - t' false) *ᵥ x ∈ project2 W := by
  obtain ⟨k, z, hz2, sp⟩ := PrimeFiltrationFamily.exists_int_spanning_vectors W
  have i : IsInvariant3 (ρ false) (ρ false) (ad D.L ℤ '' {a | matrixCentralizer a ∈ W}) := by
    rintro γ _ ⟨a, q, rfl⟩
    exact ⟨(ρ false γ).1.1 *ᵥ a, show matrixCentralizer _ ∈ W by rw [int_cast_mulVec_rat]; exact h γ _ q, ad_mul_vec_eq_conjugate (R := ℤ) (isAut_unipotent_real lv _) a⟩
  obtain ⟨u, hu, e⟩ := realSpan_map_mem_of_generators LinearMap.id ((project2 W).map (adLinear D.L ℝ))
    (by rintro _ ⟨a, q, rfl⟩; exact ⟨_, cast_mem_realSpan q, (intCast_ad_eq_ad_ratCast a).symm⟩) _ (F.key false false _ i t ht t' ht' (adLinear D.L ℝ x)
      (Submodule.mem_comap.1 (Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨_, ⟨z i, hz2 i, rfl⟩, intCast_ad_eq_ad_ratCast _⟩) (sp m))))
  exact ad_injective D.mem (e.trans (ad_bracket_eq_commutator _ x).symm) ▸ hu
end

def twoSidedOrbit (σ σ' : G →* D.level2 3) (A : Set G) (y : SquareMatrix D.n ℤ) : Set (SquareMatrix D.n ℤ) :=
  (fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) '' (Submonoid.closure A : Set G)
theorem conj_mem_twoSidedOrbit {σ σ' : G →* D.level2 3} {y : SquareMatrix D.n ℤ} {γ : G} (h : γ ∈ Submonoid.closure A) :
    ∀ z ∈ twoSidedOrbit σ σ' A y, (σ γ).1.1 * z * (σ' γ)⁻¹.1.1 ∈ twoSidedOrbit σ σ' A y := by
  rintro _ ⟨δ, hδ, rfl⟩
  refine ⟨γ * δ, mul_mem h hδ, ?_⟩
  simp only [map_mul, _root_.mul_inv_rev, Subgroup.coe_mul, Units.val_mul, mul_assoc]
theorem mem_twoSidedOrbit_self {σ σ' : G →* D.level2 3} {y : SquareMatrix D.n ℤ} : y ∈ twoSidedOrbit σ σ' A y := ⟨1, one_mem _, by simp⟩
theorem right_independent_of_basis_change {n c : ℕ} {w : Fin n → G} {o : G → SquareMatrix D.n ℤ} (hw : ∀ i, IsShortProduct A c (w i))
    (sp : ∀ γ ∈ Submonoid.closure A, toReal2 (o γ) ∈ realSpan3 (Set.range (o ∘ w))) :
    Set.range (o ∘ w) ⊆ o '' Submonoid.closure A ∧ realSpan3 (Set.range (o ∘ w)) = realSpan3 (o '' Submonoid.closure A) :=
  have sub : Set.range (o ∘ w) ⊆ o '' Submonoid.closure A := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨L, -, h1, h2⟩ := hw i
    exact ⟨w i, h2 ▸ list_prod_mem fun a ha => Submonoid.subset_closure (h1 a ha), rfl⟩
  ⟨sub, le_antisymm (Submodule.span_mono (Set.image_mono sub))
    (realSpan_map_mem_of_generators LinearMap.id _ (by rintro _ ⟨γ, h, rfl⟩; exact sp γ h))⟩
theorem exists_exponent_commute_or_divisor (height_bound_of_growth_and_placement : SpanCongruenceBound) (cg : LatticeCommutantBound) (D : Datum2) : ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* D.level2 3) (A : Set G) y (B : ℝ) U τ N v,
    2 ≤ B → Control B y → TaggedSlotIndex σ A B → TaggedSlotIndex σ' A B → D.TorsionMatrixCompatibility U τ → D.IsCellProjection U N v → (N : ℝ) ≤ B → Stab (DomainSizeBound τ τ) (twoSidedOrbit σ σ' A y) →
      (∀ z ∈ realSpan3 (twoSidedOrbit σ σ' A y), Commute z (toReal2 v)) ∨
        ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ z ∈ twoSidedOrbit σ σ' A y, Commute (gatherAt l z) (gatherAt l v)) → l ∣ m := by
  obtain ⟨c₁, height_bound_of_growth_and_placement⟩ := height_bound_of_growth_and_placement D
  obtain ⟨c₂, cg⟩ := cg D
  refine ⟨(c₁ * (c₁ + 1) + 1) * c₂, fun G _ σ σ' A y B U τ N v hB hy s s' hn hp hN st => ?_⟩
  obtain ⟨b, n, w, -, hw, li, sp⟩ := height_bound_of_growth_and_placement G σ σ' A y B hB hy s s'
  obtain ⟨sub, e⟩ := right_independent_of_basis_change hw sp
  have := cg U τ N v n ((fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) ∘ w) (B ^ (c₁ * (c₁ + 1) + 1)) hn hp (hB.trans (scale_le_level_bound hB _))
    (hN.trans (scale_le_level_bound hB _)) (fun i => bound_mono8 (b c₁ _ (hw i)).1 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) li (by unfold Stab; rwa [e])
  rw [e, ← pow_mul] at this
  exact this.imp_right fun ⟨m, h1, h2, h3⟩ => ⟨m, h1, h2, fun l hl => h3 l fun i => hl _ (sub ⟨i, rfl⟩)⟩

variable (ρ A) in
def generatorPairs : Set (D.level2 3 × D.level2 3) := {p | ∃ j, ∃ a ∈ A, (ρ j a, ρ false a) = p}
variable (ρ A) in
def pairOrbit : Set (SquareMatrix D.n ℤ) := twoSidedOrbit (MonoidHom.fst _ _) (MonoidHom.snd _ _) (generatorPairs ρ A) 1
theorem pairOrbit_isPairingInvolution (gen : Submonoid.closure A = ⊤) (j : Bool) : IsInvariant3 (ρ j) (ρ false) (pairOrbit ρ A) := fun γ =>
  have : Submonoid.closure A ≤ (Submonoid.closure (generatorPairs ρ A)).comap ((ρ j).prod (ρ false)) :=
    Submonoid.closure_le.2 fun a ha => Submonoid.subset_closure ⟨j, a, ha, rfl⟩
  conj_mem_twoSidedOrbit (σ := MonoidHom.fst _ _) (σ' := MonoidHom.snd _ _) (γ := (ρ j γ, ρ false γ)) (this (gen ▸ Submonoid.mem_top γ))
theorem pairOrbit_induction {P : SquareMatrix D.n ℤ → Prop} (h1 : P 1)
    (h : ∀ j a, ∀ y ∈ pairOrbit ρ A, P y → P ((ρ j a).1.1 * y * (ρ false a)⁻¹.1.1)) : ∀ y ∈ pairOrbit ρ A, P y := by
  rintro _ ⟨p, hp, rfl⟩
  induction hp using Submonoid.closure_induction_left with
  | one => simpa using h1
  | mul_left x hx p hp ih =>
    obtain ⟨j, a, -, rfl⟩ := hx
    have := h j a _ ⟨p, hp, rfl⟩ ih
    simp only [MonoidHom.coe_fst, MonoidHom.coe_snd, Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev, Subgroup.coe_mul,
      Units.val_mul, mul_assoc] at this ⊢
    exact this
theorem pairOrbit_reduction_commute {l : ℕ} {v v' : SquareMatrix D.n (ZMod l)} (hl : ∀ γ, toIntMatrix _ (ρ true γ * (ρ false γ)⁻¹) * v = v' * toIntMatrix _ (ρ true γ * (ρ false γ)⁻¹)) :
    ∀ y ∈ pairOrbit ρ A, Commute (gatherAt l y) v := by
  obtain rfl : v = v' := by simpa only [map_one, inv_one, mul_one, one_mul] using hl 1
  have d : ∀ j γ, ρ j γ * (ρ false γ)⁻¹ ∈ congruenceCentralizer v := by
    rintro (_ | _) γ
    · rw [mul_inv_cancel]; exact one_mem _
    · exact hl γ
  have k := pairOrbit_induction (ρ := ρ) (A := A) (P := fun y => ∃ δ : D.level2 3, y = δ.1.1 ∧ ∀ α, ρ false α * δ * (ρ false α)⁻¹ ∈ congruenceCentralizer v)
    ⟨1, rfl, fun α => by rw [mul_one, mul_inv_cancel]; exact one_mem _⟩ (by
      rintro j a _ - ⟨δ, rfl, ih⟩
      refine ⟨ρ j a * δ * (ρ false a)⁻¹, rfl, fun α => ?_⟩
      have e : ρ false α * (ρ j a * δ * (ρ false a)⁻¹) * (ρ false α)⁻¹ = (ρ j α * (ρ false α)⁻¹)⁻¹ *
          (ρ j (α * a) * (ρ false (α * a))⁻¹) * (ρ false (α * a) * δ * (ρ false (α * a))⁻¹) := by
        simp only [map_mul]; group
      rw [e]
      exact mul_mem (mul_mem (inv_mem (d j α)) (d j (α * a))) (ih (α * a)))
  intro y hy
  obtain ⟨δ, rfl, h⟩ := k y hy
  have := h 1
  rwa [map_one, inv_one, mul_one, one_mul] at this

theorem main_assembly2 : CoreDichotomyReduction := fun lv eq un height_bound_of_growth_and_placement cg D => by
  obtain ⟨c, rr⟩ := exists_exponent_commute_or_divisor height_bound_of_growth_and_placement cg D
  obtain ⟨e, eq⟩ := eq D
  refine ⟨c, fun G _ ρ 𝒯 A B F gen hB s hs U N v hn hp hN sh => ⟨fun target ⟨b, hb⟩ ne => ?_, fun T hT h1 => ?_⟩⟩
  · have st := pairOrbit_isPairingInvolution (ρ := ρ) gen
    have hStabB : Stab (DomainSizeBound b b) (pairOrbit ρ A) := realSpan_map_mem_of_generators _ _ (pairOrbit_induction
      (by rw [castReal_one, pairAd_apply, mul_one, one_mul, sub_self]; exact zero_mem _) fun j a y hy ih => pairing_mem_span_conj lv F (st j) hb hy ih a)
    refine (rr _ _ _ (generatorPairs ρ A) 1 B U _ N v hB (bound_mono8 isLinearApproach_one (by linarith)) (by rintro _ ⟨_ | _, a, h, rfl⟩; exacts [sh a h, target a h])
      (by rintro _ ⟨j, a, h, rfl⟩; exact sh a h) hn hp hN fun y hy => pairAd_sub _ _ b b y ▸
        add_mem (F.key false false _ (st false) s hs _ hb y hy) (hStabB y hy)).imp
      (fun h => ⟨s true - s false, fun γ => sub_eq_zero.2 (h _ ?_), fun k => ne (((eq _ hn.1).2 _ ((F.mem s hs).1 _)).1 (by
        rwa [mulVec_sub, ad_mulVec_self, sub_zero] at k)).symm⟩) fun ⟨m, m1, rho_inv_mul_rho, base_ad_cube_mul_vec⟩ => ⟨m, m1, rho_inv_mul_rho, fun l v' hl => base_ad_cube_mul_vec l (pairOrbit_reduction_commute hl)⟩
    rw [ad_action_eq_conj lv]
    refine realSpan_mul_mem_of_stable (st false γ) _ ?_
    have := F.key false true _ (st true) s hs _ hb _ (intCast_mem_realSpan mem_twoSidedOrbit_self)
    rwa [castReal_one, pairAd_apply, mul_one, one_mul, ← ad_sub, sub_sub_sub_cancel_right] at this
  · have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
    have st : IsInvariant3 (ρ false) (ρ false) (twoSidedOrbit (ρ false) (ρ false) A (ρ false T).1.1) := fun γ => conj_mem_twoSidedOrbit (top γ)
    have hConjugateEq : ∀ γ, (ρ false γ).1.1 * (ρ false T).1.1 * (ρ false γ)⁻¹.1.1 = (ρ false (γ * T * γ⁻¹)).1.1 := fun γ => by
      rw [map_mul, map_mul, map_inv]; rfl
    have hStabConjugates : Stab (DomainSizeBound (s false) (s false)) (twoSidedOrbit (ρ false) (ρ false) A (ρ false T).1.1) := realSpan_map_mem_of_generators _ _ fun z hz => by
      obtain ⟨Z, hSplitLeft, hSplitRight⟩ := F.split
      rw [← pairAd_sub _ _ Z Z]
      refine add_mem (hSplitRight _ st s hs _ (intCast_mem_realSpan hz)) ?_
      obtain ⟨γ, -, rfl⟩ := hz
      have := ad_action_eq_conj lv (ρ false (γ * T * γ⁻¹)) Z
      rw [hSplitLeft] at this
      simp only [hConjugateEq]
      rw [pairAd_apply, congrArg (· * toReal2 _) this, mul_assoc, endoRange, mul_one, sub_self]
      exact zero_mem _
    refine (rr G _ _ A _ B U _ N v hB hT sh sh hn hp hN hStabConjugates).imp (fun h => ⟨s false - act2 (ρ false T).1 (s false),
      fun γ => sub_eq_zero.2 ?_, fun k => h1 ?_⟩) fun ⟨m, m1, rho_inv_mul_rho, base_ad_cube_mul_vec⟩ => ⟨m, m1, rho_inv_mul_rho, fun l hl => base_ad_cube_mul_vec l ?_⟩
    · have m : ρ false γ * ρ false T * (ρ false γ)⁻¹ ∈ congruenceCentralizer (toReal2 v) := h _ (intCast_mem_realSpan ⟨γ, top γ, rfl⟩)
      have m' : Commute (toReal2 ((ρ false γ).1.1 * (ρ false T)⁻¹.1.1 * (ρ false γ)⁻¹.1.1)) (toReal2 v) := by
        have := inv_mem m
        rw [conj_inv] at this
        exact this
      have := (h _ (realSpan_mul_mem_of_stable (st γ) _ (hStabConjugates _ (intCast_mem_realSpan mem_twoSidedOrbit_self)))).mul_left m'
      rw [castReal_mul, castReal_mul, pairAd_apply, ← mul_assoc, ← mul_assoc, mul_assoc _ _ (toReal2 (ρ false γ).1.1), endoRange, mul_one,
        mul_assoc (toReal2 (ρ false γ).1.1), sub_mul, mul_assoc (ad D.L ℝ _), toReal2_mul_inv_eq_one, mul_one, ← ad_action_eq_conj lv, ← ad_sub, ← ad_action_eq_conj lv] at this
      exact this
    · rw [mulVec_sub, ad_mulVec_self, zero_sub, neg_eq_zero] at k
      have e1 := ((eq _ hn.1).2 _ (PrimeFiltrationFamily.arithmetic_action_mem_domain (isAut_unipotent_real lv _) hn.1)).1 k
      have hFixedByPowers : ∀ k : ℕ, s false = act2 ((ρ false T).1 ^ k) (s false) := fun k => by
        induction k with
        | zero => exact (arithmeticAction_one_apply _).symm
        | succ k ih => rw [pow_succ, arithmeticAction_mul_apply, ← e1, ← ih]
      refine Subtype.ext (Units.ext ((un _ _ (max 2 ‖s false‖ ^ e) 0 (F.four false T) fun k => ?_).2 rfl))
      rw [pow_zero, mul_one, ← Units.val_pow_eq_pow_val]
      exact (((((eq _ hn.1).2 _ hn.1).2 1 fun _ => ⟨(one_mul _).ge, (one_mul _).ge⟩).2 _ (le_max_left _ _)
        (one_le_two.trans (le_max_left _ _)) (le_max_right _ _)).2 _ (pow_mem (ρ false T).2 k) (hFixedByPowers k)).1
    · rintro _ ⟨γ, -, rfl⟩
      simpa only [hConjugateEq] using hl γ

variable {U V W : RationalSubspace D.n} {x y : Vec2 D.n ℝ}
theorem mem_commutatorPreimage_iff2 : x ∈ project2 (commutatorPreimage D U U) ↔ ∀ a ∈ U, ad D.L ℝ x *ᵥ countable_algebraicClosure_rat a ∈ project2 U :=
  ⟨fun h a m => mem_real_span_iff_rho_add_central.2 fun φ => by rw [functional_comp_ad_mulVec, ad_mul_vec_antisymm]; exact neg_mem (mem_commutatorPreimage_iff.1 (mem_real_span_iff_rho_add_central.1 h φ) a m),
    fun h => mem_real_span_iff_rho_add_central.2 fun φ => mem_commutatorPreimage_iff.2 fun a m => by rw [ad_mul_vec_antisymm, ← functional_comp_ad_mulVec]; exact neg_mem (mem_real_span_iff_rho_add_central.1 (h a m) φ)⟩
theorem commutatorPreimage_isSub : D.Sub (commutatorPreimage D U U) := fun u p u' p' => mem_commutatorPreimage_iff.2 fun c k => by
  rw [base_scale_input, ad_mul_vec_antisymm u]
  exact add_mem (mem_commutatorPreimage_iff.1 p' _ (mem_commutatorPreimage_iff.1 p c k)) (neg_mem (mem_commutatorPreimage_iff.1 p _ (mem_commutatorPreimage_iff.1 p' c k)))
theorem ad_mem_of_mem_commutatorPreimage (pf : D.shiftDerivation V = V) (le : V ≤ W) {z} (h : ∀ a ∈ V, ad D.L ℚ z *ᵥ a ∈ commutatorPreimage D W W) : ∀ a ∈ V, ad D.L ℚ z *ᵥ a ∈ W :=
  fun _ m => (Submodule.span_le (p := W.comap (ad D.L ℚ z).mulVecLin)).2 (by
    rintro _ ⟨b, p, c, q, rfl⟩
    change ad D.L ℚ z *ᵥ ad D.L ℚ b *ᵥ c ∈ W
    rw [base_scale_input, ad_mul_vec_antisymm (ad D.L ℚ z *ᵥ b)]
    exact add_mem (neg_mem (mem_commutatorPreimage_iff.1 (h b p) c (le q))) (mem_commutatorPreimage_iff.1 (h c q) b (le p))) (pf.ge m)
theorem tripleUltrafilter (a : D.IsAdmissibleExtension U y) (b : ∀ u ∈ U, ∀ u' ∈ U, ad D.L ℚ u *ᵥ u' ∈ W) : project2 (commutatorPreimage D U U) ⊓ D.pp y ≤ project2 W := fun x m => by
  rw [← neg_mem_iff, ← ad_sq_on_pp_eq_neg a.1 m.2, ad_mul_vec_antisymm y x]
  exact bracket_mem_of_generators (fun u p u' q => cast_mem_realSpan (b u p u' q)) y a.2.2 _ (neg_mem (ad_mulVec_mem_of_generators (mem_commutatorPreimage_iff2.1 m.1) y a.2.2))
theorem le_of_compatible (t : D.IsMinimalLie V y) (o : D.TorsionMatrixCompatibility W y) (le : V ≤ W) (h : project2 W ⊓ D.pp y ≤ project2 V) : W ≤ commutatorPreimage D V V :=
  fun a m => mem_commutatorPreimage_iff.2 fun b q => by
  have s := t.1.2.1
  rw [ad_mul_vec_antisymm]
  refine neg_mem (t.2 (V ⊓ V.comap (ad D.L ℚ a).mulVecLin) (fun u p u' p' => ⟨s u p.1 u' p'.1, ?_⟩) ?_ q).2
  · change ad D.L ℚ a *ᵥ ad D.L ℚ u *ᵥ u' ∈ V
    rw [base_scale_input]
    exact add_mem (s _ p.2 _ p'.1) (s _ p.1 _ p'.2)
  · rintro _ ⟨x1, z, rfl⟩
    have c := PrimeFiltrationFamily.ad_mulVec_mem_real_span o (o.2.2 a m)
    refine realSpan_inf.ge ⟨x1, mem_realSpan_comap_iff.2 ?_⟩
    rw [← ad_rat_cast_real, ← add_sub_cancel_right (ad D.L ℝ (countable_algebraicClosure_rat a)) (ad D.L ℝ (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ countable_algebraicClosure_rat a)), ← ad_add, sub_mulVec]
    refine sub_mem (h ⟨realSpan_isSub o.2.1 _ (add_mem (cast_mem_realSpan m) c) _ (lie_image_span_mono le x1), ?_⟩) (realSpan_isSub s _ (h ⟨c, _, rfl⟩) _ x1)
    rw [mulVecLin_apply, base_scale_input, ad_mul_vec_antisymm _ y, mulVec_add, ad_sq_on_pp_eq_neg (x := ad D.L ℝ y *ᵥ countable_algebraicClosure_rat a) o.1 ⟨_, rfl⟩, add_neg_cancel, neg_zero, ad_zero,
      zero_mulVec, zero_add]
    exact ⟨_, rfl⟩
theorem exists_le_and_torsionMatrixCompatibility (lv : F.CanonicalHeights2) (F : StructuralData ρ 𝒯) {s} (hs : s ∈ 𝒯) (a : D.IsAdmissibleExtension U (s false)) : ∃ W ≤ U,
    (∀ x, (∀ γ, act2 (ρ false γ).1 x ∈ project2 U) → x ∈ project2 W) ∧ ∀ t ∈ 𝒯, D.TorsionMatrixCompatibility W (t false) := by
  obtain ⟨W, mem⟩ : ∃ W, ∀ x, x ∈ project2 W ↔ ∀ γ, act2 (ρ false γ).1 x ∈ project2 U := ⟨⨅ γ, U.comap (castMap2 (ρ false γ).1).mulVecLin, fun x => by
    rw [iInf, mem_realSpan_sInf_iff, Set.forall_mem_range]
    exact forall_congr' fun γ => by rw [mem_realSpan_comap_iff, PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast]⟩
  have st : ∀ γ, ∀ x ∈ project2 W, act2 (ρ false γ).1 x ∈ project2 W := fun γ x m => (mem _).2 fun δ => by
    have := (mem x).1 m (δ * γ)
    rwa [map_mul, Subgroup.coe_mul, arithmeticAction_mul_apply] at this
  have k := @ad_sub_mem_of_invariant _ _ _ _ _ lv F W fun γ b m => cast_mem_realSpan_iff.1 (by rw [PrimeFiltrationFamily.rat_cast_mulVec_real, PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast]; exact st γ _ (cast_mem_realSpan m))
  have monoElt : ∀ (γ : D.level2 3) b c, act2 γ.1 (ad D.L ℝ b *ᵥ c) = ad D.L ℝ (act2 γ.1 b) *ᵥ act2 γ.1 c := fun γ => harm.monoElt (cast_matrix_intertwines_ad (isAut_unipotent_real lv γ))
  have le : project2 W ≤ project2 U := fun x m => by
    have := (mem x).1 m 1
    rwa [map_one, Subgroup.coe_one, arithmeticAction_one_apply] at this
  refine ⟨W, realSpan_le_realSpan_iff.1 le, fun x => (mem x).2, fun t ht => ⟨(F.mem t ht).1 _, fun b p c q => cast_mem_realSpan_iff.1 ((mem _).2 fun γ => ?_),
    fun b p => ?_⟩⟩
  · rw [← ad_cast_mulVec_cast, monoElt]
    exact realSpan_isSub a.2.1 _ ((mem _).1 (cast_mem_realSpan p) γ) _ ((mem _).1 (cast_mem_realSpan q) γ)
  · rw [← sub_add_cancel (t false) (s false), ad_add, add_mulVec]
    refine add_mem (k ht hs (cast_mem_realSpan p)) ((mem _).2 fun γ => ?_)
    rw [monoElt, ← sub_add_cancel (act2 (ρ false γ).1 (s false)) (s false), ad_add, add_mulVec]
    exact add_mem (le (k ((F.mem s hs).2 γ) hs (st γ _ (cast_mem_realSpan p)))) (realSpan_isSub a.2.1 _ a.2.2 _ ((mem _).1 (cast_mem_realSpan p) γ))

theorem lieEnvelopeReduction_holds : LieEnvelopeReduction := fun lv _ hLevelStep hTenStep _ _ defectIdeal D => by
  obtain ⟨c, defectIdeal⟩ := defectIdeal D
  refine ⟨2 * c, fun G _ ρ 𝒯 _ B F _ hB s hs τ hτ U N v U' N' ha p ⟨x, hxBound, hxAux⟩ ha' hd hN hn => ?_⟩
  have hDiagonalCondition : ∀ {U y}, D.TorsionMatrixCompatibility U y → D.IsAdmissibleExtension (commutatorPreimage D U U) y := fun o => ⟨o.1, commutatorPreimage_isSub, mem_commutatorPreimage_iff2.2 o.2.2⟩
  obtain ⟨W, le, mem, hWSpec⟩ := exists_le_and_torsionMatrixCompatibility lv F hs (hDiagonalCondition (compatible_of_admissible ha.1))
  obtain ⟨V, hVLe, hVCondition, hLower⟩ := (hTenStep D W _).1 (hWSpec s hs)
  have pf := ((hTenStep D V _).2 hVCondition).2.1
  have hInfLeReduceV : project2 W ⊓ D.pp (s false) ≤ project2 V := (Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (lie_image_span_mono hVLe)) (by
    rw [finrank_inf_pp_eq_two_mul (hWSpec s hs), finrank_inf_pp_eq_two_mul hVCondition.1]
    exact Nat.mul_le_mul_left 2 ((hLevelStep D W _ (hWSpec s hs)).2.1 V hVCondition.1 hLower.ge).1)).ge.trans inf_le_left
  have m1 : V ≤ D.partner (s false) := hVCondition.2 _ (admissible_minimal_subspace hn.1).2.1 ((inf_le_inf_right _ (lie_image_span_mono (hVLe.trans le))).trans (tripleUltrafilter ha.1 ha.2))
  have o' := compatible_of_admissible ha'.1
  have m0 := (((hLevelStep D U' _ o').2.1 _ (compatible_of_admissible (hDiagonalCondition o')) fun _ m => ⟨m.1, lie_image_span_mono (fun a q => mem_commutatorPreimage_iff.2 fun b r => o'.2.1 b r a q) m.2⟩).2
    (Nat.div_le_div_right (Submodule.finrank_mono (le_inf (tripleUltrafilter ha'.1 o'.2.1) inf_le_right)))).ge
      ⟨hn.1, sub_mem (hDiagonalCondition hn).2.2 (hDiagonalCondition o').2.2⟩
  have rho_inv_mul_rho : V ≤ U' := m1.trans (sInf_le ⟨o'.2.1, sub_add_cancel (s false) (τ false) ▸ add_mem m0.2 ha'.1.2.2⟩)
  have base_ad_cube_mul_vec : D.partner (τ false) ≤ commutatorPreimage D W W := sInf_le (hDiagonalCondition (hWSpec τ hτ)).2
  obtain ⟨M, n1, hNewLevelSpec⟩ := defectIdeal U' V _ N' hn hVCondition.1 rho_inv_mul_rho (fun z q => ad_mem_of_mem_commutatorPreimage pf le_rfl fun a h => le_of_compatible hVCondition (hWSpec s hs) hVLe hInfLeReduceV
    (ad_mem_of_mem_commutatorPreimage pf hVLe (fun a h => base_ad_cube_mul_vec (ha'.2 z q a (rho_inv_mul_rho h))) a h)) pf hd
  refine ⟨V, M, fun h0 => hxAux ?_, hVCondition, m1, hNewLevelSpec, (Nat.cast_le.2 n1).trans ?_⟩
  · refine (realSpan_le_iff (U := V) (W := ⊥)).2 (fun w k => ?_) (hInfLeReduceV ⟨PrimeFiltrationFamily.ad_mulVec_mem_real_span (hWSpec s hs) (mem x fun γ =>
      mem_commutatorPreimage_iff2.2 ((diffOp_self_eq_zero_iff p (compatible_of_admissible ha.1) _).1 (hxBound γ))), _, rfl⟩)
    rw [h0, Submodule.mem_bot] at k
    exact k ▸ funext fun _ => Rat.cast_zero
  · push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) c

end PureShimura2.FinitenessEstimates.Ab
