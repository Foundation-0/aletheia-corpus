/- Reading edition
Bounds p-adic torus elements and their conjugates on weight spaces using bounded weight
projectors from the adjoint algebra, then derives a bounded diagonalization statement from
a projector realization hypothesis.
-/

import Mathlib
import P.PureShimura.P.PadicLieGroupUnipotentApproximationFramework

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds
open Matrix
open L (harm)

section gen
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] {v : Val K}

theorem matrix_eq_of_mulVec_eq4 {A B : SquareMatrix n K} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun y => by simpa [Matrix.toLin'_apply] using h y)

theorem matBound_mono {ι κ : Type} {r s : ℝ} {A : Matrix ι κ K} (h : RationalPeriodMap v r A) (e : r ≤ s) : RationalPeriodMap v s A :=
  fun i j => (h i j).trans e
theorem vecBound_mono2 {ι : Type} {r s : ℝ} {x : ι → K} (h : logT v r x) (e : r ≤ s) : logT v s x := fun i => (h i).trans e
theorem vecBound_sub3 {ι : Type} {r : ℝ} {x y : ι → K} (a : logT v r x) (b : logT v r y) : logT v r (x - y) := by
  rw [sub_eq_add_neg]; exact logT.add a fun i => by simpa using b i
theorem vecBound_zero {ι : Type} {r : ℝ} (h : 0 ≤ r) : logT v r (0 : ι → K) := fun i => by simpa using h

theorem mem_weightSpace_iff3 {h y : Vec2 n K} {i : ℤ} : y ∈ wt L h i ↔ ad L K h *ᵥ y = (i : K) • y := by
  simp [wt, Module.End.mem_eigenspace_iff]

theorem mem_lowerWeight_of_le {h y : Vec2 n K} {i j : ℤ} (hj : j ≤ i) (hy : y ∈ wt L h j) : y ∈ lo L h i :=
  (le_iSup₂ (f := fun j (_ : j ≤ i) => wt L h j) j hj) hy

theorem mulVec_mem_weight_of_commute {h : Vec2 n K} {M : SquareMatrix n K} (hM : M * ad L K h = ad L K h * M) {j : ℤ} {y : Vec2 n K}
    (hy : y ∈ wt L h j) : M *ᵥ y ∈ wt L h j := by
  rw [mem_weightSpace_iff3] at *
  rw [mulVec_mulVec, ← hM, ← mulVec_mulVec, hy, mulVec_smul]

theorem mulVec_mem_lower_of_commute {h : Vec2 n K} {M : SquareMatrix n K} (hM : M * ad L K h = ad L K h * M) (i : ℤ) {y : Vec2 n K}
    (hy : y ∈ lo L h i) : M *ᵥ y ∈ lo L h i := by
  have : lo L h i ≤ (lo L h i).comap M.mulVecLin := iSup₂_le fun j hj z hz => by
    simp only [Submodule.mem_comap, Matrix.mulVecLin_apply]
    exact mem_lowerWeight_of_le hj (mulVec_mem_weight_of_commute hM hz)
  exact this hy

theorem matrix_eq_of_eq_on_weights {c : ℕ} {h : Vec2 n K} (hz : residualTerm2 L c h) {A B : SquareMatrix n K}
    (e : ∀ i ∈ Set.Icc (-c : ℤ) c, ∀ y ∈ wt L h i, A *ᵥ y = B *ᵥ y) : A = B := by
  apply matrix_eq_of_mulVec_eq4
  intro y
  have hle : (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L h i) ≤ LinearMap.ker (A - B).mulVecLin :=
    iSup₂_le fun i hi z hz => by simp [sub_mulVec, e i hi z hz]
  have : y ∈ LinearMap.ker (A - B).mulVecLin := hle (by unfold residualTerm2 at hz; rw [hz]; exact Submodule.mem_top)
  simpa [sub_mulVec, sub_eq_zero] using this

theorem weightsSpan_mono2 {c c' : ℕ} {h : Vec2 n K} (hz : residualTerm2 L c h) (hc : c ≤ c') : residualTerm2 L c' h := by
  unfold residualTerm2 at *
  exact top_unique (hz.symm.le.trans (biSup_mono fun i hi => ⟨by have := hi.1; omega, by have := hi.2; omega⟩))

theorem ad_center_mulVec {z : SquareMatrix n K} (hz : z ∈ lieCenter L K) (a : Vec2 n K) : ad L K (z *ᵥ a) = z * ad L K a := matrix_eq_of_mulVec_eq4 fun y => by
  have hz' : ∀ x, z * ad L K x = ad L K x * z := hz
  rw [PureShimura2.L.ad_mul_vec_antisymm, mulVec_mulVec, ← hz' y, ← mulVec_mulVec, PureShimura2.L.ad_mul_vec_antisymm y a, mulVec_neg, neg_neg, mulVec_mulVec]

theorem mem_G_preserves_and_centralizes {g : GL (Fin n) K} (h : g ∈ G L K) : (harm L g.1 ∧ harm L g⁻¹.1) ∧
    (∀ z ∈ lieCenter L K, z * g.1 = g.1 * z) ∧ (∀ z ∈ lieCenter L K, z * g⁻¹.1 = g⁻¹.1 * z) := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 h
  have a := (Submonoid.mem_units_iff _ _).1 h1
  have b := (Submonoid.mem_units_iff _ _).1 h2
  exact ⟨a, fun z hz => Submonoid.mem_centralizer_iff.1 b.1 z hz, fun z hz => Submonoid.mem_centralizer_iff.1 b.2 z hz⟩

theorem centralizer_commute {S : Set (SquareMatrix n K)} {g : GL (Fin n) K} (h : g ∈ genericFiberMap S) :
    (∀ z ∈ S, z * g.1 = g.1 * z) ∧ (∀ z ∈ S, z * g⁻¹.1 = g⁻¹.1 * z) := by
  have b := (Submonoid.mem_units_iff _ _).1 h
  exact ⟨fun z hz => Submonoid.mem_centralizer_iff.1 b.1 z hz, fun z hz => Submonoid.mem_centralizer_iff.1 b.2 z hz⟩

theorem centralizer_anti2 {S T : Set (SquareMatrix n K)} (hST : S ⊆ T) {g : GL (Fin n) K} (h : g ∈ genericFiberMap T) : g ∈ genericFiberMap S := by
  have b := (Submonoid.mem_units_iff _ _).1 h
  exact (Submonoid.mem_units_iff _ _).2 ⟨Submonoid.centralizer_le hST b.1, Submonoid.centralizer_le hST b.2⟩

theorem fixer_mulVec_eq {x : Vec2 n K} {g : GL (Fin n) K} (h : g ∈ vecStabilizer x) : g.1 *ᵥ x = x ∧ g⁻¹.1 *ᵥ x = x :=
  (Submonoid.mem_units_iff _ _).1 h

theorem congruence_mem_props {r : ℝ} {g : GL (Fin n) K} (h : g ∈ congruenceSubgroup3 L v r) : g ∈ G L K ∧ RationalPeriodMap v 1 g.1 ∧ RationalPeriodMap v 1 g⁻¹.1 := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 h
  have b := (Submonoid.mem_units_iff _ _).1 h2
  exact ⟨h1, b.1.1, b.2.1⟩

theorem flagApprox_mem_spec {h : Vec2 n K} {r : ℝ} {g : GL (Fin n) K} (hg : g ∈ filtrationApproxSubgroup L v h r) : ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s →
    logT v s x → ∃ y ∈ lo L h i, logT v s y ∧ logT v (|r| * s) (g.1 *ᵥ x - y) := ((Submonoid.mem_units_iff _ _).1 hg).1.2

end gen

section Reduction7
variable {l : ℕ} [Fact l.Prime]
theorem prime_cast_ne_zero5 : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
theorem one_le_prime_real : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
theorem one_le_prime_pow2 (β : ℕ) : (1 : ℝ) ≤ (l : ℝ) ^ β := one_le_pow₀ one_le_prime_real
end Reduction7

section exists_iterated_contraction
variable {n : ℕ} {L : LieLattice2 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : padicGL n l}
  (d : SameWeightHeightLe L l c a β B δ w t)

theorem ad_x_eq_e1_mul : ad L ℚ_[l] d.x = d.e₁ * ad L ℚ_[l] d.x := by
  conv_lhs => rw [← d.cut.2.2.2.1]
  exact ad_center_mulVec d.cut.1 d.x

theorem mem_weight_zero_of_e1_kills {y : Vec2 n ℚ_[l]} (hy : d.e₁ *ᵥ y = 0) : y ∈ wt L d.x 0 := by
  rw [mem_weightSpace_iff3]
  have hc : ∀ x, d.e₁ * ad L ℚ_[l] x = ad L ℚ_[l] x * d.e₁ := d.cut.1
  rw [ad_x_eq_e1_mul d, hc, ← mulVec_mulVec, hy, mulVec_zero]; simp

theorem ad_x_commute_ad_hPrime : ad L ℚ_[l] d.x * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * ad L ℚ_[l] d.x := by
  have h0 : ad L ℚ_[l] d.x *ᵥ d.h' = 0 := by simpa [mem_weightSpace_iff3] using mem_weight_zero_of_e1_kills d d.cut.2.2.2.2
  have := PureShimura2.L.ad_bracket_eq_commutator (L := L) d.x d.h'
  rw [h0, PureShimura2.L.ad_zero] at this
  exact sub_eq_zero.1 this.symm

theorem ad_hPrime_mul_e1_eq_zero : ad L ℚ_[l] d.h' * d.e₁ = 0 := by
  have hc : ∀ x, d.e₁ * ad L ℚ_[l] x = ad L ℚ_[l] x * d.e₁ := d.cut.1
  rw [← hc, ← ad_center_mulVec d.cut.1, d.cut.2.2.2.2, PureShimura2.L.ad_zero]

theorem torus_mulVec_weight {i : ℤ} {y : Vec2 n ℚ_[l]} (hy : y ∈ wt L d.x i) : d.t₀.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y :=
  d.tt.2.2 i y hy

theorem torus_inv_mulVec_weight {i : ℤ} {y : Vec2 n ℚ_[l]} (hy : y ∈ wt L d.x i) :
    d.t₀⁻¹.1 *ᵥ y = (l : ℚ_[l]) ^ (-((a : ℤ) * i)) • y := by
  have h1 : d.t₀⁻¹.1 *ᵥ (d.t₀.1 *ᵥ y) = y := by rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  rw [torus_mulVec_weight d hy, mulVec_smul] at h1
  conv_rhs => rw [← h1]
  rw [smul_smul, _root_.zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ prime_cast_ne_zero5), one_smul]

theorem torus_commute_of_commute_ad {M : SquareMatrix n ℚ_[l]} (hM : M * ad L ℚ_[l] d.x = ad L ℚ_[l] d.x * M) :
    Commute d.t₀.1 M ∧ Commute d.t₀⁻¹.1 M := by
  constructor <;> refine matrix_eq_of_eq_on_weights d.ty.1.isBounded_iff2.2.1 fun i _ y hy => ?_ <;> rw [← mulVec_mulVec, ← mulVec_mulVec]
  · rw [torus_mulVec_weight d (mulVec_mem_weight_of_commute hM hy), torus_mulVec_weight d hy, mulVec_smul]
  · rw [torus_inv_mulVec_weight d (mulVec_mem_weight_of_commute hM hy), torus_inv_mulVec_weight d hy, mulVec_smul]

theorem torus_fixes_complement_e1 : d.t₀.1 * (1 - d.e₁) = 1 - d.e₁ ∧ d.t₀⁻¹.1 * (1 - d.e₁) = 1 - d.e₁ := by
  have hk : ∀ y, (1 - d.e₁) *ᵥ y ∈ wt L d.x 0 := fun y => mem_weight_zero_of_e1_kills d (by
    rw [mulVec_mulVec, mul_sub, mul_one, d.cut.2.1, sub_self, zero_mulVec])
  constructor <;> refine matrix_eq_of_mulVec_eq4 fun y => ?_ <;> rw [← mulVec_mulVec]
  · rw [torus_mulVec_weight d (hk y)]; simp
  · rw [torus_inv_mulVec_weight d (hk y)]; simp

end exists_iterated_contraction

section Lifting2
variable {n : ℕ} {L : LieLattice2 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : padicGL n l}
  (d : SameWeightHeightLe L l c a β B δ w t)

variable (L) in
def BoundedWeightProjectors (l β depth9 c : ℕ) [Fact l.Prime] : Prop := ∀ h, residualTerm2 L c h → logT (padicVal l) ((l : ℝ) ^ β) h → ∀ S : Set ℤ,
  ∃ π ∈ Algebra.adjoin ℚ {ad L ℚ_[l] h}, RationalPeriodMap (padicVal l) (((l : ℝ) ^ β) ^ depth9) π ∧
    ∀ i, ∀ y ∈ wt L h i, (i ∈ S → π *ᵥ y = y) ∧ (i ∉ S → π *ᵥ y = (0 : Vec2 n ℚ_[l]))

theorem exists_weight_projectors {depth9 : ℕ} (hg : BoundedWeightProjectors L l β depth9 c) : ∃ π : ℤ → SquareMatrix n ℚ_[l], ∀ i,
    π i ∈ Algebra.adjoin ℚ {ad L ℚ_[l] d.x} ∧ RationalPeriodMap (padicVal l) (((l : ℝ) ^ β) ^ depth9) (π i) ∧
    ∀ j, ∀ y ∈ wt L d.x j, (j = i → π i *ᵥ y = y) ∧ (j ≠ i → π i *ᵥ y = 0) := by
  have hc : n + 2 ≤ c := d.ok.1.1
  have hz : residualTerm2 L c d.x := weightsSpan_mono2 d.ty.1.isBounded_iff2.2.1 (by omega)
  have hb : logT (padicVal l) ((l : ℝ) ^ β) d.x := d.rowSchedule.1 d.x (by simp)
  choose π hπ using fun i : ℤ => hg d.x hz hb {i}
  exact ⟨π, fun i => ⟨(hπ i).1, (hπ i).2.1, fun j y hy =>
    ⟨fun e => ((hπ i).2.2 j y hy).1 (by simp [e]), fun e => ((hπ i).2.2 j y hy).2 (by simpa using e)⟩⟩⟩

theorem matrix_eq_sum_projectors (π : ℤ → SquareMatrix n ℚ_[l]) (hπ : ∀ i j, ∀ y ∈ wt L d.x j, (j = i → π i *ᵥ y = y) ∧ (j ≠ i → π i *ᵥ y = 0))
    (f : ℤ → ℚ_[l]) {M : SquareMatrix n ℚ_[l]} (hM : ∀ j, ∀ y ∈ wt L d.x j, M *ᵥ y = f j • y) :
    M = ∑ i ∈ Finset.Icc (-2 : ℤ) 2, f i • π i := by
  refine matrix_eq_of_eq_on_weights d.ty.1.isBounded_iff2.2.1 fun j hj y hy => ?_
  rw [hM j y hy, Matrix.sum_mulVec, Finset.sum_eq_single j]
  · rw [smul_mulVec, (hπ j j y hy).1 rfl]
  · intro i _ hij; rw [smul_mulVec, (hπ i j y hy).2 (Ne.symm hij), smul_zero]
  · intro hj'; exact absurd (Finset.mem_Icc.2 (by simpa using hj)) hj'

theorem matBound_sum_smul {ι : Type} (s : Finset ι) (f : ι → ℚ_[l]) (π : ι → SquareMatrix n ℚ_[l]) {R r : ℝ} (hR : 0 ≤ R)
    (hr : 0 ≤ r) (hf : ∀ i ∈ s, ‖f i‖ ≤ R) (hπ : ∀ i ∈ s, RationalPeriodMap (padicVal l) r (π i)) :
    RationalPeriodMap (padicVal l) (R * r) (∑ i ∈ s, f i • π i) := fun p q => by
  rw [Matrix.sum_apply]
  exact nu_sum_le s (mul_nonneg hR hr) fun i hi => by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact (map_mul _ _ _).trans_le (mul_le_mul (hf i hi) (hπ i hi p q) ((padicVal l).ν.nonneg _) hR)

theorem norm_prime_zpow_le {i : ℤ} (hi : i ∈ Finset.Icc (-2 : ℤ) 2) (s : ℤ) (hs : s = (a : ℤ) * i ∨ s = -((a : ℤ) * i)) :
    ‖(l : ℚ_[l]) ^ s‖ ≤ ((l : ℝ) ^ a) ^ 2 := by
  rw [Padic.norm_p_zpow, ← pow_mul, ← zpow_natCast]
  apply zpow_le_zpow_right₀ one_le_prime_real
  have := Finset.mem_Icc.1 hi
  have ha : (0 : ℤ) ≤ a := by positivity
  push_cast
  rcases hs with rfl | rfl <;> nlinarith

theorem torus_matBound2 {depth9 : ℕ} (hg : BoundedWeightProjectors L l β depth9 c) :
    RationalPeriodMap (padicVal l) (((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ depth9) d.t₀.1 ∧
    RationalPeriodMap (padicVal l) (((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ depth9) d.t₀⁻¹.1 := by
  obtain ⟨π, hπ⟩ := exists_weight_projectors d hg
  have hs := matrix_eq_sum_projectors d π (fun i j y hy => (hπ i).2.2 j y hy)
  refine ⟨?_, ?_⟩
  · rw [hs (fun i => (l : ℚ_[l]) ^ ((a : ℤ) * i)) (fun j y hy => torus_mulVec_weight d hy)]
    exact matBound_sum_smul _ _ _ (by positivity) (by positivity) (fun i hi => norm_prime_zpow_le hi _ (Or.inl rfl))
      (fun i _ => (hπ i).2.1)
  · rw [hs (fun i => (l : ℚ_[l]) ^ (-((a : ℤ) * i))) (fun j y hy => torus_inv_mulVec_weight d hy)]
    exact matBound_sum_smul _ _ _ (by positivity) (by positivity) (fun i hi => norm_prime_zpow_le hi _ (Or.inr rfl))
      (fun i _ => (hπ i).2.1)

theorem mem_P_props {C : ℕ} {k : padicGL n l} (hk : k ∈ d.P C) : k ∈ congruenceSubgroup3 L (padicVal l) ((l : ℝ) ^ (C * β))⁻¹ ∧ k ∈ genericFiberMap {d.e, w.1} ∧
    k ∈ filtrationApproxSubgroup L (padicVal l) d.h' ((l : ℝ) ^ (a + C * β))⁻¹ ∧ k ∈ vecStabilizer (d.x - d.e *ᵥ d.x) := by
  simp only [SameWeightHeightLe.P, Subgroup.mem_inf] at hk
  exact ⟨hk.1.1.1.1, hk.1.1.1.2, hk.2, hk.1.1.2⟩

theorem mem_Kprime_props {κ : padicGL n l} (hκ : κ ∈ d.K') :
    κ ∈ congruenceSubgroup3 L (padicVal l) ‖(3 : ℚ_[l])‖ ∧ κ ∈ filtrationApproxSubgroup L (padicVal l) d.h' ((l : ℝ) ^ a)⁻¹ := Subgroup.mem_inf.1 hκ

theorem t_mem_G_fixes_hPrime : t ∈ G L ℚ_[l] ∧ t.1 *ᵥ d.h' = d.h' := by
  have h1 := Subgroup.mem_inf.1 d.tt.1
  have h2 : t ∈ genericFiberMap {δ.1} := centralizer_anti2 (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) h1.2
  exact ⟨h1.1, (fixer_mulVec_eq (Subgroup.mem_inf.1 ((d.ww.2.2 t h1.1).2.1 h2)).2).1⟩

end Lifting2

section Galois2
variable {n : ℕ} {L : LieLattice2 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : padicGL n l}
  (d : SameWeightHeightLe L l c a β B δ w t)

theorem ad_x_mul_e_eq : ad L ℚ_[l] d.x * d.e = d.e * ad L ℚ_[l] (d.e *ᵥ d.x) := by
  have h1 := d.ty.1.mem.2.2.2.1
  rw [PureShimura2.L.ad_sub, sub_mul, sub_eq_zero] at h1
  rw [h1]
  exact (d.ty.1.main_of_bounds.2.2 (d.e *ᵥ d.x) (by rw [mulVec_mulVec, d.ty.1.main_of_bounds.1])).1

theorem ad_ad_x_mul_e_eq_zero {z : Vec2 n ℚ_[l]} (hz : ad L ℚ_[l] z * d.e = 0) :
    ad L ℚ_[l] (ad L ℚ_[l] d.x *ᵥ z) * d.e = 0 := by
  rw [PureShimura2.L.ad_bracket_eq_commutator, sub_mul, mul_assoc, hz, mul_assoc, ad_x_mul_e_eq d, ← mul_assoc (ad L ℚ_[l] z), hz]; simp

theorem ad_ex_mulVec_eq_zero {z : Vec2 n ℚ_[l]} (hz : ad L ℚ_[l] z * d.e = 0) : ad L ℚ_[l] (d.e *ᵥ d.x) *ᵥ z = 0 := by
  rw [PureShimura2.L.ad_mul_vec_antisymm, mulVec_mulVec, hz, zero_mulVec, neg_zero]

theorem adjoin_preserves_e_annihilator {p : SquareMatrix n ℚ_[l]} (hp : p ∈ Algebra.adjoin ℚ {ad L ℚ_[l] d.x}) :
    ∀ z, ad L ℚ_[l] z * d.e = 0 → ad L ℚ_[l] (p *ᵥ z) * d.e = 0 := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx; subst hx
    exact fun z hz => ad_ad_x_mul_e_eq_zero d hz
  | algebraMap r =>
    intro z hz
    rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, PureShimura2.L.ad_eq_ad_linear, LinearMap.map_smul_of_tower,
      ← PureShimura2.L.ad_eq_ad_linear, smul_mul_assoc, hz, smul_zero]
  | add x y _ _ hx hy =>
    intro z hz; rw [add_mulVec, PureShimura2.L.ad_add, add_mul, hx z hz, hy z hz, add_zero]
  | mul x y _ _ hx hy =>
    intro z hz; rw [← mulVec_mulVec]; exact hx _ (hy z hz)

theorem torus_inv_vecBound_of_kt {depth9 C : ℕ} (hg : BoundedWeightProjectors L l β depth9 c) {k : padicGL n l} (hk : k ∈ d.P C) (y : Vec2 n ℚ_[l])
    (hy : ad L ℚ_[l] y * d.e = 0) (hb : logT (padicVal l) 1 ((k * t)⁻¹.1 *ᵥ y)) :
    logT (padicVal l) ((l : ℝ) ^ β) (d.t₀⁻¹.1 *ᵥ y) := by
  obtain ⟨hkPrime3, hkProp, -, hkSpec⟩ := mem_P_props d hk
  obtain ⟨hPrime19, hPos39, -⟩ := congruence_mem_props hkPrime3
  obtain ⟨⟨hkAdEquiv, hkInvAdEquiv⟩, -, -⟩ := mem_G_preserves_and_centralizes hPrime19
  have hce := centralizer_commute hkProp
  have heCommK : d.e * k.1 = k.1 * d.e := hce.1 _ (by simp)
  have heCommKInv : d.e * k⁻¹.1 = k⁻¹.1 * d.e := hce.2 _ (by simp)
  have hx1 : k.1 *ᵥ (d.x - d.e *ᵥ d.x) = d.x - d.e *ᵥ d.x := (fixer_mulVec_eq hkSpec).1
  have hkAdMulZero : ∀ z, ad L ℚ_[l] z * d.e = 0 → ad L ℚ_[l] (k.1 *ᵥ z) * d.e = 0 := fun z hz => by
    rw [hkAdEquiv.ad_mulVec_eq_conj (Units.mul_inv k) z, mul_assoc, ← heCommKInv, ← mul_assoc, mul_assoc k.1, hz]; simp
  have hAdZero3 : ad L ℚ_[l] (k⁻¹.1 *ᵥ y) * d.e = 0 := by
    rw [hkInvAdEquiv.ad_mulVec_eq_conj (Units.inv_mul k) y, mul_assoc, ← heCommK, ← mul_assoc, mul_assoc k⁻¹.1, hy]; simp
  have hkMemWt : ∀ i z, ad L ℚ_[l] z * d.e = 0 → z ∈ wt L d.x i → k.1 *ᵥ z ∈ wt L d.x i := fun i z hz hzi => by
    rw [mem_weightSpace_iff3] at *
    have hsplit : ad L ℚ_[l] d.x = ad L ℚ_[l] (d.x - d.e *ᵥ d.x) + ad L ℚ_[l] (d.e *ᵥ d.x) := by
      rw [← PureShimura2.L.ad_add, sub_add_cancel]
    have hc1 : k.1 * ad L ℚ_[l] (d.x - d.e *ᵥ d.x) = ad L ℚ_[l] (d.x - d.e *ᵥ d.x) * k.1 := by
      rw [hkAdEquiv, hx1]
    rw [hsplit, add_mulVec, ad_ex_mulVec_eq_zero d (hkAdMulZero z hz), add_zero, mulVec_mulVec, ← hc1, ← mulVec_mulVec,
      PureShimura2.L.ad_sub, sub_mulVec, ad_ex_mulVec_eq_zero d hz, sub_zero, hzi, mulVec_smul]
  obtain ⟨π, hπ⟩ := exists_weight_projectors d hg
  have hs := matrix_eq_sum_projectors d π (fun i j y hy => (hπ i).2.2 j y hy)
  have h1 : (1 : SquareMatrix n ℚ_[l]) = ∑ i ∈ Finset.Icc (-2 : ℤ) 2, (1 : ℚ_[l]) • π i :=
    hs (fun _ => 1) (fun j y _ => by rw [one_mulVec, one_smul])
  have hPiMemWt : ∀ i z, π i *ᵥ z ∈ wt L d.x i := fun i z => by
    have : ad L ℚ_[l] d.x * π i = (i : ℚ_[l]) • π i := matrix_eq_of_eq_on_weights d.ty.1.isBounded_iff2.2.1 fun j _ y hy => by
      rw [← mulVec_mulVec, smul_mulVec]
      by_cases hji : j = i
      · subst hji; rw [(hπ j).2.2 j y hy |>.1 rfl]; exact (mem_weightSpace_iff3.1 hy)
      · rw [((hπ i).2.2 j y hy).2 hji, mulVec_zero, smul_zero]
    rw [mem_weightSpace_iff3, mulVec_mulVec, this, smul_mulVec]
  have hcomm : ∀ z, ad L ℚ_[l] z * d.e = 0 → d.t₀⁻¹.1 *ᵥ (k.1 *ᵥ z) = k.1 *ᵥ (d.t₀⁻¹.1 *ᵥ z) := fun z hz => by
    have hz' : z = ∑ i ∈ Finset.Icc (-2 : ℤ) 2, π i *ᵥ z := by
      conv_lhs => rw [← one_mulVec z, h1]
      rw [Matrix.sum_mulVec]; simp only [one_smul]
    rw [hz', Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [torus_inv_mulVec_weight d (hkMemWt i _ (adjoin_preserves_e_annihilator d (hπ i).1 z hz) (hPiMemWt i z)), torus_inv_mulVec_weight d (hPiMemWt i z), mulVec_smul]
  have hm := d.rowSchedule.2.2.2.1
  have heq : d.t₀⁻¹.1 *ᵥ (k⁻¹.1 *ᵥ y) = (d.t₀⁻¹ * t).1 *ᵥ ((k * t)⁻¹.1 *ᵥ y) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul]
    congr 2; group
  have hy' : y = k.1 *ᵥ (k⁻¹.1 *ᵥ y) := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  rw [hy', hcomm _ hAdZero3, heq]
  have := hPos39.mul_vec_eq_of_cm_fixed_torsion (hm.mul_vec_eq_of_cm_fixed_torsion hb (by positivity) zero_le_one) zero_le_one (by positivity)
  simpa using this

end Galois2

section Torus
variable {n : ℕ} {L : LieLattice2 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : padicGL n l}
  (d : SameWeightHeightLe L l c a β B δ w t)

theorem matBound_sub {r : ℝ} {A B' : SquareMatrix n ℚ_[l]} (ha : RationalPeriodMap (padicVal l) r A) (hb : RationalPeriodMap (padicVal l) r B') : RationalPeriodMap (padicVal l) r (A - B') :=
  fun i => vecBound_sub3 (ha i) (hb i)

variable (L) in
def approxByLowerZero (h' y : Vec2 n ℚ_[l]) (s e : ℝ) : Prop := ∃ z ∈ lo L h' 0, logT (padicVal l) s z ∧ logT (padicVal l) e (y - z)

theorem approxLowerZero_flag_mulVec {h' : Vec2 n ℚ_[l]} {g : padicGL n l} {r ρ s e : ℝ} {y : Vec2 n ℚ_[l]} (hg : g ∈ filtrationApproxSubgroup L (padicVal l) h' r)
    (hg1 : RationalPeriodMap (padicVal l) 1 g.1) (hr : |r| ≤ ρ) (hs : 0 ≤ s) (he : ρ * s ≤ e) (h : approxByLowerZero L h' y s e) :
    approxByLowerZero L h' (g.1 *ᵥ y) s e := by
  obtain ⟨z, hz, hzs, hyz⟩ := h
  obtain ⟨z', hz', hzProp, hzCond⟩ := flagApprox_mem_spec hg 0 z hz s hs hzs
  have he0 : 0 ≤ e := le_trans (mul_nonneg ((abs_nonneg r).trans hr) hs) he
  refine ⟨z', hz', hzProp, ?_⟩
  have : g.1 *ᵥ y - z' = g.1 *ᵥ (y - z) + (g.1 *ᵥ z - z') := by rw [mulVec_sub]; abel
  rw [this]
  refine logT.add ?_ (vecBound_mono2 hzCond ((mul_le_mul_of_nonneg_right hr hs).trans he))
  simpa using hg1.mul_vec_eq_of_cm_fixed_torsion hyz zero_le_one he0

theorem approxLowerZero_commute_mulVec {h' : Vec2 n ℚ_[l]} {M : SquareMatrix n ℚ_[l]} {b s e : ℝ} {y : Vec2 n ℚ_[l]}
    (hM : M * ad L ℚ_[l] h' = ad L ℚ_[l] h' * M) (hMb : RationalPeriodMap (padicVal l) b M) (hb : 0 ≤ b) (hs : 0 ≤ s) (he : 0 ≤ e)
    (h : approxByLowerZero L h' y s e) : approxByLowerZero L h' (M *ᵥ y) (b * s) (b * e) := by
  obtain ⟨z, hz, hzs, hyz⟩ := h
  exact ⟨M *ᵥ z, mulVec_mem_lower_of_commute hM 0 hz, hMb.mul_vec_eq_of_cm_fixed_torsion hzs hb hs, by rw [← mulVec_sub]; exact hMb.mul_vec_eq_of_cm_fixed_torsion hyz hb he⟩

theorem conjugate_bounds_combined {depth9 C : ℕ} (hg : BoundedWeightProjectors L l β depth9 c) {k k' κ : padicGL n l} (hk : k ∈ d.P C) (hk' : k' ∈ d.P C)
    (hκ : κ ∈ d.K') :
    Control (padicVal l) (((l : ℝ) ^ a) ^ 4 * ((l : ℝ) ^ β) ^ (2 * depth9 + 3)) ((k * t) * κ * (k' * t)⁻¹) ∧
    RationalPeriodMap (padicVal l) (((l : ℝ) ^ β) ^ 3) (((k * t) * κ * (k' * t)⁻¹).1 * (1 - d.e₁)) ∧
    ∀ y ∈ lo L d.h' 0, logT (padicVal l) 1 y → ∃ y' ∈ lo L d.h' 0,
      logT (padicVal l) (((l : ℝ) ^ β) ^ 3 / (l : ℝ) ^ a) (((k * t) * κ * (k' * t)⁻¹).1 *ᵥ y - y') := by
  set g := (k * t) * κ * (k' * t)⁻¹ with hgDef
  have hb1 : (1 : ℝ) ≤ (l : ℝ) ^ β := one_le_prime_pow2 β
  have hlPowNonneg : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  obtain ⟨hkPrime3, -, hkp, -⟩ := mem_P_props d hk
  obtain ⟨hkNext, -, hKappaSpec5, -⟩ := mem_P_props d hk'
  obtain ⟨hKappaSpec, hKappaProp⟩ := mem_Kprime_props d hκ
  obtain ⟨hPrime19, hPos39, hki⟩ := congruence_mem_props hkPrime3
  obtain ⟨hkNextMem, hkNextBound, hDecomp14⟩ := congruence_mem_props hkNext
  obtain ⟨hKappaMem, hKappaBound, hKappaInvBound⟩ := congruence_mem_props hKappaSpec
  obtain ⟨htMem, htFixH⟩ := t_mem_G_fixes_hPrime d
  obtain ⟨⟨htAdEquiv, hSubmoduleSpec⟩, htc, hTComm⟩ := mem_G_preserves_and_centralizes htMem
  have hkComm := (mem_G_preserves_and_centralizes hPrime19).2
  have hkNextComm := (mem_G_preserves_and_centralizes hkNextMem).2
  have hKappaComm := (mem_G_preserves_and_centralizes hKappaMem).2
  have ce : ∀ {M : SquareMatrix n ℚ_[l]}, (∀ z ∈ lieCenter L ℚ_[l], z * M = M * z) → Commute d.e₁ M := fun h => h _ d.cut.1
  have hE1Comm : d.e₁ * ad L ℚ_[l] d.x = ad L ℚ_[l] d.x * d.e₁ := d.cut.1 d.x
  have hCommPair := torus_commute_of_commute_ad d hE1Comm
  have hValMulT : (d.t₀⁻¹ * t).1 = d.t₀⁻¹.1 * t.1 := Units.val_mul _ _
  have hInvVal2 : (d.t₀⁻¹ * t)⁻¹.1 = t⁻¹.1 * d.t₀.1 := by rw [_root_.mul_inv_rev, inv_inv, Units.val_mul]
  have ht : t.1 = d.t₀.1 * (d.t₀⁻¹ * t).1 := by rw [← Units.val_mul, mul_inv_cancel_left]
  have hti : t⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 := by rw [← Units.val_mul]; congr 1; group
  have hCommET : Commute d.e₁ (d.t₀⁻¹ * t).1 := by rw [hValMulT]; exact hCommPair.2.symm.mul_right (ce htc)
  have hE1CommInv : Commute d.e₁ (d.t₀⁻¹ * t)⁻¹.1 := by rw [hInvVal2]; exact (ce hTComm).mul_right hCommPair.1.symm
  have hm := d.rowSchedule.2.2.2.1
  have hmi := d.rowSchedule.2.2.2.2
  have hgSpec := torus_matBound2 d hg
  have htBound : RationalPeriodMap (padicVal l) (((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ depth9 * (l : ℝ) ^ β) t.1 := by
    rw [ht]; exact hgSpec.1.mul hm (by positivity) hlPowNonneg
  have hTInvBound : RationalPeriodMap (padicVal l) ((l : ℝ) ^ β * (((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ depth9)) t⁻¹.1 := by
    rw [hti]; exact hmi.mul hgSpec.2 hlPowNonneg (by positivity)
  have hg1 : g.1 = k.1 * t.1 * κ.1 * (t⁻¹.1 * k'⁻¹.1) := by rw [hgDef]; simp only [_root_.mul_inv_rev, Units.val_mul]
  have hgInvEq : g⁻¹.1 = k'.1 * t.1 * κ⁻¹.1 * (t⁻¹.1 * k⁻¹.1) := by
    rw [hgDef]; simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul, mul_assoc]
  have hProdBound : ∀ {P Q R S U : SquareMatrix n ℚ_[l]} {X Y : ℝ}, 0 ≤ X → 0 ≤ Y → RationalPeriodMap (padicVal l) 1 P → RationalPeriodMap (padicVal l) X Q →
      RationalPeriodMap (padicVal l) 1 R → RationalPeriodMap (padicVal l) Y S → RationalPeriodMap (padicVal l) 1 U → RationalPeriodMap (padicVal l) (X * Y) (P * Q * R * (S * U)) :=
    fun hX hY hP hQ hR hS hU => by
      simpa using ((hP.mul hQ zero_le_one hX).mul hR (mul_nonneg zero_le_one hX) zero_le_one).mul
        (hS.mul hU hY zero_le_one) (mul_nonneg (mul_nonneg zero_le_one hX) zero_le_one) (mul_nonneg hY zero_le_one)
  have hXY : ((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ depth9 * (l : ℝ) ^ β * ((l : ℝ) ^ β * (((l : ℝ) ^ a) ^ 2 *
      ((l : ℝ) ^ β) ^ depth9)) ≤ ((l : ℝ) ^ a) ^ 4 * ((l : ℝ) ^ β) ^ (2 * depth9 + 3) := by
    have : ((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ depth9 * (l : ℝ) ^ β * ((l : ℝ) ^ β * (((l : ℝ) ^ a) ^ 2 *
      ((l : ℝ) ^ β) ^ depth9)) = ((l : ℝ) ^ a) ^ 4 * ((l : ℝ) ^ β) ^ (2 * depth9 + 2) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 (by omega)) (by positivity)
  have hCommOneSub : ∀ {M : SquareMatrix n ℚ_[l]}, Commute d.e₁ M → Commute (1 - d.e₁) M := fun h => (Commute.one_left _).sub_left h
  have hY : Commute (1 - d.e₁) ((d.t₀⁻¹ * t).1 * κ.1 * (d.t₀⁻¹ * t)⁻¹.1 * k'⁻¹.1) :=
    hCommOneSub (((hCommET.mul_right (ce hKappaComm.1)).mul_right hE1CommInv).mul_right (ce hkNextComm.2))
  have h1 : d.t₀⁻¹.1 * (k'⁻¹.1 * (1 - d.e₁)) = k'⁻¹.1 * (1 - d.e₁) := by
    rw [← (hCommOneSub (ce hkNextComm.2)).eq, ← mul_assoc, (torus_fixes_complement_e1 d).2]
  have hE : g.1 * (1 - d.e₁) = k.1 * ((d.t₀⁻¹ * t).1 * κ.1 * (d.t₀⁻¹ * t)⁻¹.1) * (k'⁻¹.1 * (1 - d.e₁)) := by
    calc _ = k.1 * (d.t₀.1 * (((d.t₀⁻¹ * t).1 * κ.1 * (d.t₀⁻¹ * t)⁻¹.1 * k'⁻¹.1) * (1 - d.e₁))) := by
          rw [hg1, ht, hti]; simp only [mul_assoc]; rw [h1]
      _ = k.1 * (((d.t₀⁻¹ * t).1 * κ.1 * (d.t₀⁻¹ * t)⁻¹.1 * k'⁻¹.1) * (1 - d.e₁)) := by
          rw [← hY.eq, ← mul_assoc d.t₀.1, (torus_fixes_complement_e1 d).1]
      _ = _ := by simp only [mul_assoc]
  have hOneSubBound : RationalPeriodMap (padicVal l) ((l : ℝ) ^ β) (1 - d.e₁) := matBound_sub (matBound_mono entryBound_one hb1) d.rowSchedule.2.2.1
  have hConjBound : RationalPeriodMap (padicVal l) ((l : ℝ) ^ β * 1 * (l : ℝ) ^ β) ((d.t₀⁻¹ * t).1 * κ.1 * (d.t₀⁻¹ * t)⁻¹.1) :=
    (hm.mul hKappaBound hlPowNonneg zero_le_one).mul hmi (by positivity) hlPowNonneg
  have hkInvOneSubBound : RationalPeriodMap (padicVal l) (1 * (l : ℝ) ^ β) (k'⁻¹.1 * (1 - d.e₁)) := hDecomp14.mul hOneSubBound zero_le_one hlPowNonneg
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hg1]; exact matBound_mono (hProdBound (by positivity) (by positivity) hPos39 htBound hKappaBound hTInvBound hDecomp14) hXY
  · rw [hgInvEq]; exact matBound_mono (hProdBound (by positivity) (by positivity) hkNextBound htBound hKappaInvBound hTInvBound hki) hXY
  · rw [hE]
    exact matBound_mono ((hPos39.mul hConjBound zero_le_one (by positivity)).mul hkInvOneSubBound (by positivity) (by positivity))
      (le_of_eq (by ring))
  · intro y hy hy1
    have hlPos : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
    have hr1 : |((l : ℝ) ^ a)⁻¹| ≤ ((l : ℝ) ^ a)⁻¹ := le_of_eq (abs_of_pos (inv_pos.2 (pow_pos hlPos _)))
    have hAbsInvPowLe : |((l : ℝ) ^ (a + C * β))⁻¹| ≤ ((l : ℝ) ^ a)⁻¹ := by
      rw [abs_of_pos (inv_pos.2 (pow_pos hlPos _))]; exact inv_anti₀ (pow_pos hlPos _) (pow_le_pow_right₀ one_le_prime_real (by omega))
    have hw0 : ∀ u : Vec2 n ℚ_[l], d.e₁ *ᵥ u ∈ lo L d.h' 0 := fun u =>
      mem_lowerWeight_of_le le_rfl (by rw [mem_weightSpace_iff3, mulVec_mulVec, ad_hPrime_mul_e1_eq_zero d, zero_mulVec]; simp)
    have hOneSubMemLo : (1 - d.e₁) *ᵥ y ∈ lo L d.h' 0 := by
      rw [sub_mulVec, one_mulVec]; exact Submodule.sub_mem _ hy (hw0 y)
    have hLogTBound3 : logT (padicVal l) ((l : ℝ) ^ β * 1) ((1 - d.e₁) *ᵥ y) := hOneSubBound.mul_vec_eq_of_cm_fixed_torsion hy1 hlPowNonneg zero_le_one
    have s0 : approxByLowerZero L d.h' ((1 - d.e₁) *ᵥ y) ((l : ℝ) ^ β) (((l : ℝ) ^ a)⁻¹ * (l : ℝ) ^ β) :=
      ⟨_, hOneSubMemLo, by simpa using hLogTBound3, by rw [sub_self]; exact vecBound_zero (by positivity)⟩
    have hCommTAdH : Commute t.1 (ad L ℚ_[l] d.h') := by show _ = _; rw [htAdEquiv, htFixH]
    have htInvFixH : t⁻¹.1 *ᵥ d.h' = d.h' := by
      conv_lhs => rw [← htFixH]
      rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
    have hCommTInvAdH : Commute t⁻¹.1 (ad L ℚ_[l] d.h') := by show _ = _; rw [hSubmoduleSpec, htInvFixH]
    have hCommTZeroAdH := torus_commute_of_commute_ad d (M := ad L ℚ_[l] d.h') (ad_x_commute_ad_hPrime d).symm
    have hCommProdTAdH : Commute (d.t₀⁻¹ * t).1 (ad L ℚ_[l] d.h') := by rw [hValMulT]; exact hCommTZeroAdH.2.mul_left hCommTAdH
    have hCommProdTInvAdH : Commute (d.t₀⁻¹ * t)⁻¹.1 (ad L ℚ_[l] d.h') := by rw [hInvVal2]; exact hCommTInvAdH.mul_left hCommTZeroAdH.1
    have s1 := approxLowerZero_flag_mulVec (Subgroup.inv_mem _ hKappaSpec5) hDecomp14 hAbsInvPowLe hlPowNonneg le_rfl s0
    have s2 := approxLowerZero_commute_mulVec hCommProdTInvAdH.eq hmi hlPowNonneg hlPowNonneg (by positivity) s1
    have hKappaStep := approxLowerZero_flag_mulVec hKappaProp hKappaBound hr1 (by positivity) (le_of_eq (by ring)) s2
    have hMulStep := approxLowerZero_commute_mulVec hCommProdTAdH.eq hm hlPowNonneg (by positivity) (by positivity) hKappaStep
    have hkStep := approxLowerZero_flag_mulVec hkp hPos39 hAbsInvPowLe (by positivity) (le_of_eq (by ring)) hMulStep
    obtain ⟨z, hz, -, hwz⟩ := hkStep
    have hw : k.1 *ᵥ ((d.t₀⁻¹ * t).1 *ᵥ (κ.1 *ᵥ ((d.t₀⁻¹ * t)⁻¹.1 *ᵥ (k'⁻¹.1 *ᵥ ((1 - d.e₁) *ᵥ y))))) =
        (g.1 * (1 - d.e₁)) *ᵥ y := by rw [hE]; simp only [mulVec_mulVec, mul_assoc]
    have hCommEG : Commute d.e₁ g.1 := by
      rw [hg1]
      exact (((ce hkComm.1).mul_right (ce htc)).mul_right (ce hKappaComm.1)).mul_right ((ce hTComm).mul_right (ce hkNextComm.2))
    refine ⟨g.1 *ᵥ (d.e₁ *ᵥ y) + z, Submodule.add_mem _ ?_ hz, ?_⟩
    · rw [mulVec_mulVec, ← hCommEG.eq, ← mulVec_mulVec]; exact hw0 _
    · have : g.1 *ᵥ y - (g.1 *ᵥ (d.e₁ *ᵥ y) + z) = (g.1 * (1 - d.e₁)) *ᵥ y - z := by
        rw [← mulVec_mulVec, sub_mulVec, one_mulVec, mulVec_sub]; abel
      rw [this, ← hw]
      exact vecBound_mono2 hwz (le_of_eq (by ring))

end Torus

theorem bounded_diagonalization_of_projectors (hG : GoodReductionBound2) : BoundedSymplecticDiagonalization := by
  intro c
  obtain ⟨depth9, hGSpec⟩ := hG c
  refine ⟨0, fun C _ => ⟨2 * depth9 + 3, fun n L l _ a β B δ w t d => ?_⟩⟩
  have hg : BoundedWeightProjectors L l β depth9 c := hGSpec n L ℚ_[l] (padicVal l) _ d.ok.1
  have hb1 : (1 : ℝ) ≤ (l : ℝ) ^ β := one_le_prime_pow2 β
  have e1 : (l : ℝ) ^ (4 * a + (2 * depth9 + 3) * β) = ((l : ℝ) ^ a) ^ 4 * ((l : ℝ) ^ β) ^ (2 * depth9 + 3) := by
    rw [pow_add, pow_mul', pow_mul']
  have e2 : (l : ℝ) ^ ((2 * depth9 + 3) * β) = ((l : ℝ) ^ β) ^ (2 * depth9 + 3) := by rw [pow_mul']
  intro k hk
  refine ⟨fun k' hk' κ hκ => ?_, fun y hy hb => ?_⟩
  · try intro g
    obtain ⟨h1, h2, h3⟩ := conjugate_bounds_combined d hg hk hk' hκ
    refine ⟨by rw [e1]; exact h1, by rw [e2]; exact matBound_mono h2 (pow_le_pow_right₀ hb1 (by omega)),
      fun y hy hy1 => ?_⟩
    obtain ⟨y', hy', h⟩ := h3 y hy hy1
    refine ⟨y', hy', vecBound_mono2 h ?_⟩
    rw [e2]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hb1 (by omega)) (by positivity)
  · rw [e2]; exact vecBound_mono2 (torus_inv_vecBound_of_kt d hg hk y hy hb) (le_self_pow₀ hb1 (by omega))

end PureShimura2.PadicLevelBounds
