/- Reading edition
Defines GradedSubmoduleFamily and IsAdditiveRelation, proving membership for products,
powers, and differences. For unit-constant MvPolynomials with weightedCoeffBound P and
cross-term P', shows (∏ Q i).coeff I - ∑ (Q i).coeff I ∈ F.G (P' I) for I ≠ 0.
-/

module
public import Mathlib

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.GradedFamilies
open MvPolynomial

structure GradedSubmoduleFamily (K A W : Type) [CommRing K] [CommRing A] [Algebra K A] [AddCommMonoid W] where
  G : (W → Prop) → Submodule K A
  mono : ∀ {S S' : W → Prop}, (∀ w, S w → S' w) → G S ≤ G S'
  one : ∀ {S : W → Prop}, S 0 → 1 ∈ G S
  mul : ∀ {S S' S'' : W → Prop}, (∀ w w', S w → S' w' → S'' (w + w')) → ∀ {x y : A}, x ∈ G S → y ∈ G S' →
    x * y ∈ G S''

variable {K A W : Type} [CommRing K] [CommRing A] [Algebra K A] [AddCommMonoid W]

structure IsAdditiveRelation {M W : Type} [AddCommMonoid M] [AddCommMonoid W] (R : M → W → Prop) : Prop where
  zero : R 0 0
  add : ∀ a b w w', R a w → R b w' → R (a + b) (w + w')

theorem eq_isAdditiveRelation : IsAdditiveRelation fun a w : W => w = a := ⟨rfl, fun _ _ _ _ h h' => by rw [h, h']⟩

namespace GradedSubmoduleFamily
variable (F : GradedSubmoduleFamily K A W) {M : Type} [AddCommMonoid M] {R : M → W → Prop}

def comap2 {W' : Type} [AddCommMonoid W'] (φ : W' →+ W) : GradedSubmoduleFamily K A W' where
  G S := F.G fun w => ∃ s, S s ∧ w = φ s
  mono h := F.mono fun _ ⟨s, hs, e⟩ => ⟨s, h s hs, e⟩
  one h := F.one ⟨0, h, (map_zero φ).symm⟩
  mul h _ _ := F.mul fun _ _ ⟨s, hs, e⟩ ⟨s', hs', e'⟩ => ⟨s + s', h s s' hs hs', by rw [e, e', map_add]⟩

theorem prod_mem2 (hR : IsAdditiveRelation R) {α : Type} (s : Finset α) {a : α → M} {x : α → A}
    (h : ∀ i ∈ s, x i ∈ F.G (R (a i))) : ∏ i ∈ s, x i ∈ F.G (R (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using F.one hR.zero
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact F.mul (hR.add _ _) (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem pow_mem_nsmul (hR : IsAdditiveRelation R) {a : M} {x : A} (h : x ∈ F.G (R a)) (n : ℕ) : x ^ n ∈ F.G (R (n • a)) := by
  simpa using F.prod_mem2 hR (Finset.range n) (a := fun _ => a) (x := fun _ => x) fun _ _ => h

theorem natCast_mul_mem {S : W → Prop} {x : A} (h : x ∈ F.G S) (z : ℕ) : (z : A) * x ∈ F.G S := by
  rw [← nsmul_eq_mul]
  exact nsmul_mem h z

theorem prod_mem_true {α : Type} (s : Finset α) {x : α → A} (h : ∀ i ∈ s, x i ∈ F.G fun _ => True) :
    ∏ i ∈ s, x i ∈ F.G fun _ => True :=
  F.prod_mem2 (R := fun (_ : ℕ) _ => True) ⟨trivial, fun _ _ _ _ _ _ => trivial⟩ s (a := fun _ => 0) h

theorem pow_mem_true {x : A} (h : x ∈ F.G fun _ => True) (n : ℕ) : x ^ n ∈ F.G fun _ => True :=
  F.pow_mem_nsmul (R := fun (_ : ℕ) _ => True) ⟨trivial, fun _ _ _ _ _ _ => trivial⟩ (a := 0) h n

theorem prod_sub_one_mem {S : W → Prop} (hS : ∀ w w', S w → S (w + w')) {α : Type} (s : Finset α) {x : α → A}
    (h : ∀ i ∈ s, x i - 1 ∈ F.G S) : ∏ i ∈ s, x i - 1 ∈ F.G S := by
  refine Finset.prod_induction x (fun y => y - 1 ∈ F.G S) (fun y y' hy hy' => ?_) (by simp) h
  have : y * y' - 1 = (y - 1) * (y' - 1) + (y - 1) + (y' - 1) := by ring
  rw [this]
  exact add_mem (add_mem (F.mul (fun w w' hw _ => hS w w' hw) hy hy') hy) hy'

theorem prod_sub_prod_mem {R' : M → W → Prop} (hR : IsAdditiveRelation R) (hle : ∀ a w, R' a w → R a w)
    (hR' : ∀ a b w w', R' a w → R b w' → R' (a + b) (w + w')) {α : Type} (s : Finset α) {a : α → M}
    {x y : α → A} (hy : ∀ i ∈ s, y i ∈ F.G (R (a i))) (hxy : ∀ i ∈ s, x i - y i ∈ F.G (R' (a i))) :
    ∏ i ∈ s, x i - ∏ i ∈ s, y i ∈ F.G (R' (∑ i ∈ s, a i)) := by
  classical
  have hx : ∀ i ∈ s, x i ∈ F.G (R (a i)) := fun i hi => by
    simpa using add_mem (F.mono (hle _) (hxy i hi)) (hy i hi)
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hm := Finset.mem_insert_self i s
    have hs : ∀ j ∈ s, j ∈ insert i s := fun j hj => Finset.mem_insert_of_mem hj
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have : x i * ∏ j ∈ s, x j - y i * ∏ j ∈ s, y j =
        (x i - y i) * ∏ j ∈ s, x j + (∏ j ∈ s, x j - ∏ j ∈ s, y j) * y i := by ring
    rw [this]
    refine add_mem (F.mul (hR' _ _) (hxy i hm) (F.prod_mem2 hR s fun j hj => hx j (hs j hj))) ?_
    rw [add_comm (a i)]
    exact F.mul (hR' _ _) (ih (fun j hj => hy j (hs j hj)) (fun j hj => hxy j (hs j hj))
      fun j hj => hx j (hs j hj)) (hy i hm)

theorem pow_sub_pow_mem {R' : M → W → Prop} (hR : IsAdditiveRelation R) (hle : ∀ a w, R' a w → R a w)
    (hR' : ∀ a b w w', R' a w → R b w' → R' (a + b) (w + w')) {a : M} {x y : A} (hy : y ∈ F.G (R a))
    (hxy : x - y ∈ F.G (R' a)) (n : ℕ) : x ^ n - y ^ n ∈ F.G (R' (n • a)) := by
  simpa using F.prod_sub_prod_mem hR hle hR' (Finset.range n) (a := fun _ => a) (x := fun _ => x) (y := fun _ => y)
    (fun _ _ => hy) fun _ _ => hxy

variable {σ : Type} {P P' : (σ →₀ ℕ) → W → Prop}

def weightedCoeffBound (P : (σ →₀ ℕ) → W → Prop) (Q : MvPolynomial σ A) : Prop := ∀ I, Q.coeff I ∈ F.G (P I)

variable {F}

theorem weightedCoeffBound.mul (hP : IsAdditiveRelation P) {Q Q' : MvPolynomial σ A} (h : F.weightedCoeffBound P Q)
    (h' : F.weightedCoeffBound P Q') :
    F.weightedCoeffBound P (Q * Q') := fun I => by
  classical
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq]
  exact F.mul (hP.add _ _) (h _) (h' _)

theorem weightedCoeffBound_one2 (hP : IsAdditiveRelation P) : F.weightedCoeffBound P 1 := fun I => by
  classical
  rw [coeff_one]
  split_ifs with h
  · exact h ▸ F.one hP.zero
  · exact zero_mem _

theorem weightedCoeffBound.finset_prod (hP : IsAdditiveRelation P) {α : Type} (s : Finset α) {Q : α → MvPolynomial σ A}
    (h : ∀ i ∈ s, F.weightedCoeffBound P (Q i)) : F.weightedCoeffBound P (∏ i ∈ s, Q i) :=
  Finset.prod_induction Q (F.weightedCoeffBound P) (fun _ _ => weightedCoeffBound.mul hP) (weightedCoeffBound_one2 hP) h

theorem weightedCoeffBound.coeff_mul_sub_add_mem (hP' : ∀ I J w w', I ≠ 0 → J ≠ 0 → P I w → P J w' → P' (I + J) (w + w'))
    {Q Q' : MvPolynomial σ A} (h : F.weightedCoeffBound P Q) (h' : F.weightedCoeffBound P Q') (h0 : constantCoeff Q = 1)
    (hConstOneRight : constantCoeff Q' = 1) {I : σ →₀ ℕ} (hI : I ≠ 0) :
    (Q * Q').coeff I - (Q.coeff I + Q'.coeff I) ∈ F.G (P' I) := by
  classical
  have hPairSwapNe : ((I, 0) : (σ →₀ ℕ) × (σ →₀ ℕ)) ≠ (0, I) := fun e => hI (Prod.ext_iff.1 e).1
  have hsub : ({(I, 0), (0, I)} : Finset ((σ →₀ ℕ) × (σ →₀ ℕ))) ⊆
      Finset.HasAntidiagonal.antidiagonal I := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> simp
  rw [constantCoeff_eq] at h0 hConstOneRight
  rw [coeff_mul, ← Finset.sum_sdiff hsub, Finset.sum_pair hPairSwapNe]
  simp only [h0, hConstOneRight, mul_one, one_mul, add_sub_cancel_right]
  refine Submodule.sum_mem _ fun q hq => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hq
  have he := Finset.HasAntidiagonal.mem_antidiagonal.1 h1
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
  rw [← he]
  refine F.mul (fun w w' => hP' _ _ w w' (fun e => h2.2 ?_) fun e => h2.1 ?_) (h _) (h' _)
  · exact Prod.ext e (by simpa [e] using he)
  · exact Prod.ext (by simpa [e] using he) e

theorem weightedCoeffBound.coeff_prod_sub_sum_mem (hP : IsAdditiveRelation P)
    (hP' : ∀ I J w w', I ≠ 0 → J ≠ 0 → P I w → P J w' → P' (I + J) (w + w')) {α : Type} (s : Finset α)
    {Q : α → MvPolynomial σ A} (h : ∀ i ∈ s, F.weightedCoeffBound P (Q i)) (h0 : ∀ i ∈ s, constantCoeff (Q i) = 1)
    {I : σ →₀ ℕ} (hI : I ≠ 0) : (∏ i ∈ s, Q i).coeff I - ∑ i ∈ s, (Q i).coeff I ∈ F.G (P' I) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one, hI.symm]
  | insert i s hi ih =>
    have hm := Finset.mem_insert_self i s
    have hs : ∀ j ∈ s, j ∈ insert i s := fun j hj => Finset.mem_insert_of_mem hj
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have h1 := weightedCoeffBound.coeff_mul_sub_add_mem hP' (h i hm) (weightedCoeffBound.finset_prod hP s fun j hj =>
        h j (hs j hj)) (h0 i hm)
      (by rw [map_prod]; exact Finset.prod_eq_one fun j hj => h0 j (hs j hj)) hI
    have h2 := ih (fun j hj => h j (hs j hj)) fun j hj => h0 j (hs j hj)
    convert add_mem h1 h2 using 1
    ring

end GradedSubmoduleFamily

end AuxiliaryTheory.CoordinateModels.WittPolynomials.GradedFamilies
