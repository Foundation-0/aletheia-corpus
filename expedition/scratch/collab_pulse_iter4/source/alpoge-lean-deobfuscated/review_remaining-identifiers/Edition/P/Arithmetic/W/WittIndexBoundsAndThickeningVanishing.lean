/- Reading edition
Bounds twice the sum of slot degrees by the index and derives polynomial vanishing under a
unit Jacobian hypothesis when the thickening threshold exceeds the weight bound.
-/

import P.Arithmetic.W.WittDirectionalAndRescalingReductions
import P.Arithmetic.W.WittInverseWeightClearingCondition
import P.Arithmetic.W.WittSpecialisationAndIndexBounds
import P.Arithmetic.W.WittSlotAndEvaluatedWeightBounds

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial evalWittPolynomial)

namespace LinearSubstitutionIndexBound

section Eval
variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] {n : ℕ}

theorem ev_map_algHom {R R' : Type} [CommRing R] [CommRing R'] [Algebra K R] [Algebra K R']
    (φ : R →ₐ[K] R') (z : CoordinateFamily p ι R) (Q : CoordPolynomial K fun _ : ι => n) :
    φ (ev K (fun _ : ι => n) z Q) =
      ev K (fun _ : ι => n) (fun l => WittVector.map φ.toRingHom (z l)) Q := by
  simp only [ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

omit [Fact p.Prime] in
theorem ev_eq_of_truncate_eq {R : Type} [CommRing R] [Algebra K R] {z z' : CoordinateFamily p ι R}
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) (Q : CoordPolynomial K fun _ : ι => n) :
    ev K (fun _ : ι => n) z Q = ev K (fun _ : ι => n) z' Q := by
  have e : (fun v : CoordIndex fun _ : ι => n => (z v.1.1).coeff v.1.2) =
      fun v => (z' v.1.1).coeff v.1.2 := funext fun v => h _ _ v.2
  simp only [ev, e]
end Eval

section PrimeChar
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem truncate_eq_iff_coeff {R : Type} [CommRing R] {a b : WittVector p R} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (fun t => TruncatedWittVector.coeff ⟨j, hj⟩ t) h
    simpa [WittVector.coeff_truncate] using this
  · intro h
    ext i
    simp [WittVector.coeff_truncate, h i i.2]

theorem truncate_eval_eq_of_truncate_eq {R R' α : Type} [CommRing R] [CommRing R']
    (f : WittVector p R →+* WittVector p R') {z z' : α → WittVector p R'}
    (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (z' l))
    (P : MvPolynomial α (WittVector p R)) :
    WittVector.truncate n (eval₂ f z P) = WittVector.truncate n (eval₂ f z' P) := by
  rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
  congr 1
  funext l
  exact h l
end PrimeChar

section Grading
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ}

omit [Fact p.Prime] in
theorem index_add {κ : Type} (I J : WittMultiIndex fun _ : κ => m + 1) :
    index p m Γ (I + J) = index p m Γ I + index p m Γ J := by
  simp only [index, map_add]

variable (p m Γ) in
def indexAtLeastIdeal (L : ℕ) (S κ : Type) [CommRing S] : Ideal (CoordPolynomial S fun _ : κ => m + 1) where
  carrier := {f | ∀ I, index p m Γ I < L → f.coeff I = 0}
  add_mem' := by
    intro f g hf hg I hI
    simp [hf I hI, hg I hI]
  zero_mem' := by
    intro I _
    simp
  smul_mem' := by
    classical
    intro c f hf I hI
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun ij hij => ?_
    have hle : index p m Γ ij.2 ≤ index p m Γ I := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      rw [← hij, index_add]
      omega
    rw [hf _ (lt_of_le_of_lt hle hI), mul_zero]

omit [Fact p.Prime] in
theorem mem_high_index_ideal_iff {L : ℕ} {S κ : Type} [CommRing S] {f : CoordPolynomial S fun _ : κ => m + 1} :
    f ∈ indexAtLeastIdeal p m Γ L S κ ↔ ∀ I, index p m Γ I < L → f.coeff I = 0 :=
  Iff.rfl

def trivialFiltration (K R : Type) [Field K] [AddCommGroup R] [Module K R] (n : ℤ) : Submodule K R :=
  if 0 ≤ n then ⊤ else ⊥

variable {K S κ : Type} [Field K] [CommRing S] [Algebra K S]

theorem mem_trivial_filtration_iff {x : S} {n : ℤ} : x ∈ trivialFiltration K S n ↔ (n < 0 → x = 0) := by
  by_cases h : 0 ≤ n
  · simp [trivialFiltration, h, not_lt.2 h]
  · simp [trivialFiltration, h, lt_of_not_ge h]

omit [Fact p.Prime] in
theorem trivial_filtration_properties : Monotone (trivialFiltration K S) ∧ (1 : S) ∈ trivialFiltration K S 0 ∧
    ∀ a b, trivialFiltration K S a * trivialFiltration K S b ≤ trivialFiltration K S (a + b) := by
  refine ⟨fun a b hab => ?_, by simp [trivialFiltration], fun a b => ?_⟩
  · unfold trivialFiltration
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega
  · unfold trivialFiltration
    split_ifs <;> simp_all [Submodule.bot_mul, Submodule.mul_bot]; omega

def coordIndexWeight2 (p m Γ : ℕ) {κ : Type} (v : CoordIndex fun _ : κ => m + 1) : ℤ :=
  ((p ^ v.1.2 * (Γ - 2 * v.1.2) : ℕ) : ℤ)

omit [Fact p.Prime] in
theorem coordinate_weight_eq_index (I : WittMultiIndex fun _ : κ => m + 1) :
    Finsupp.weight (coordIndexWeight2 p m Γ) I = (index p m Γ I : ℤ) := by
  simp only [index, coordIndexWeight2, Finsupp.weight_apply, Finsupp.sum]
  push_cast
  rfl

variable (p m Γ K) in
def WittIndexBound (γ : ℤ) (a : WittVector p (CoordPolynomial S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈
    trivialFiltration K S (Finsupp.weight (coordIndexWeight2 p m Γ) I - p ^ j * (γ - 2 * j))

theorem witt_index_bound_zero (γ : ℤ) : WittIndexBound p m Γ K γ
    (0 : WittVector p (CoordPolynomial S fun _ : κ => m + 1)) := by
  intro j _ I
  simp

omit [Fact p.Prime] in
theorem WittIndexBound.mono {γ γ' : ℤ} (h : γ' ≤ γ) {a : WittVector p (CoordPolynomial S fun _ : κ => m + 1)}
    (ha : WittIndexBound p m Γ K γ a) : WittIndexBound p m Γ K γ' a := by
  intro j hj I
  have := ha j hj I
  rw [mem_trivial_filtration_iff] at this ⊢
  intro hn
  refine this ?_
  have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
  nlinarith

omit [Fact p.Prime] in
theorem coordinate_weight_nonneg (I : WittMultiIndex fun _ : κ => m + 1) :
    0 ≤ Finsupp.weight (coordIndexWeight2 p m Γ) I := by
  rw [coordinate_weight_eq_index]
  exact Int.natCast_nonneg _

theorem witt_index_bound_map_constant (s : WittVector p S) :
    WittIndexBound p m Γ K 0 (WittVector.map (C : S →+* CoordPolynomial S fun _ : κ => m + 1) s) := by
  classical
  intro j _ I
  rw [WittVector.map_coeff, coeff_C, mem_trivial_filtration_iff]
  intro hn
  split_ifs with hI
  · subst hI
    exfalso
    have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
    simp only [map_zero] at hn
    nlinarith
  · rfl

theorem witt_index_bound_one : WittIndexBound p m Γ K 0 (1 : WittVector p (CoordPolynomial S fun _ : κ => m + 1)) := by
  simpa using witt_index_bound_map_constant (p := p) (m := m) (Γ := Γ) (K := K) (κ := κ) (1 : WittVector p S)

omit [Fact p.Prime] in
theorem witt_index_bound_variable (a : κ) : WittIndexBound p m Γ K Γ (wittVariables p (fun _ : κ => m + 1) S a) := by
  classical
  intro j hj I
  simp only [wittVariables, WittVector.coeff_mk, Nat.lt_succ_of_le hj, dite_true, X, coeff_monomial]
  rw [mem_trivial_filtration_iff]
  intro hn
  split_ifs with hI
  · exfalso
    subst hI
    have hw : Finsupp.weight (coordIndexWeight2 p m Γ)
        (Finsupp.single (⟨(a, j), Nat.lt_succ_of_le hj⟩ : CoordIndex fun _ : κ => m + 1) 1) =
        coordIndexWeight2 p m Γ (⟨(a, j), Nat.lt_succ_of_le hj⟩ : CoordIndex fun _ : κ => m + 1) := by
      rw [Finsupp.weight_apply]
      exact (Finsupp.sum_single_index (by simp)).trans (one_smul ℕ _)
    rw [hw] at hn
    simp only [coordIndexWeight2] at hn
    have h0 : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
    have h1 : (Γ : ℤ) - 2 * j ≤ ((Γ - 2 * j : ℕ) : ℤ) := by omega
    push_cast at hn
    nlinarith [mul_le_mul_of_nonneg_left h1 h0]
  · rfl
end Grading

section CharPFields
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S]

theorem witt_index_bound_add_mul (hSub : WittFiltrationCriterion) :
    (∀ γ (a b : WittVector p (CoordPolynomial S fun _ : κ => m + 1)), WittIndexBound p m Γ K γ a →
      WittIndexBound p m Γ K γ b → WittIndexBound p m Γ K γ (a + b)) ∧
    ∀ γ γ' (a b : WittVector p (CoordPolynomial S fun _ : κ => m + 1)), WittIndexBound p m Γ K γ a →
      WittIndexBound p m Γ K γ' b → WittIndexBound p m Γ K (γ + γ') (a * b) := by
  obtain ⟨hmono, h1, hmul⟩ := trivial_filtration_properties (K := K) (S := S)
  obtain ⟨hFiltMono, hFiltMul, -⟩ := hSub p m K S κ (trivialFiltration K S) (coordIndexWeight2 p m Γ) hmono h1 hmul
  exact ⟨fun γ a b ha hb => (hFiltMono γ a b ha hb).1, hFiltMul⟩

theorem witt_index_bound_sum (hSub : WittFiltrationCriterion) {α : Type} (s : Finset α)
    (f : α → WittVector p (CoordPolynomial S fun _ : κ => m + 1)) (γ : ℤ)
    (h : ∀ i ∈ s, WittIndexBound p m Γ K γ (f i)) : WittIndexBound p m Γ K γ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_index_bound_zero γ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (witt_index_bound_add_mul hSub).1 _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem witt_index_bound_prod (hSub : WittFiltrationCriterion) {α : Type} (s : Finset α)
    (f : α → WittVector p (CoordPolynomial S fun _ : κ => m + 1)) (γ : α → ℤ)
    (h : ∀ i ∈ s, WittIndexBound p m Γ K (γ i) (f i)) :
    WittIndexBound p m Γ K (∑ i ∈ s, γ i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_index_bound_one (p := p) (m := m) (Γ := Γ) (K := K) (S := S) (κ := κ)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (witt_index_bound_add_mul hSub).2 _ _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem witt_index_bound_pow (hSub : WittFiltrationCriterion) {γ : ℤ} {a : WittVector p (CoordPolynomial S fun _ : κ => m + 1)}
    (ha : WittIndexBound p m Γ K γ a) (n : ℕ) : WittIndexBound p m Γ K (n * γ) (a ^ n) := by
  induction n with
  | zero => simpa using witt_index_bound_one (p := p) (m := m) (Γ := Γ) (K := K) (S := S) (κ := κ)
  | succ n ih =>
    rw [pow_succ]
    have := (witt_index_bound_add_mul hSub).2 _ _ _ _ ih ha
    convert this using 1
    push_cast
    ring

theorem witt_index_bound_eval_of_degree_ge (hSub : WittFiltrationCriterion) {α : Type}
    (z : α → WittVector p (CoordPolynomial S fun _ : κ => m + 1)) (hz : ∀ l, WittIndexBound p m Γ K Γ (z l))
    (P : MvPolynomial α (WittVector p S)) (D : ℕ) (hP : ∀ e ∈ P.support, D ≤ e.degree) :
    WittIndexBound p m Γ K (D * Γ) (eval₂ (WittVector.map C) z P) := by
  classical
  rw [eval₂_eq]
  refine witt_index_bound_sum hSub _ _ _ fun e he => ?_
  have hCoeffMem := (witt_index_bound_add_mul hSub).2 _ _ _ _ (witt_index_bound_map_constant (P.coeff e))
    (witt_index_bound_prod hSub e.support (fun i => z i ^ e i) _ fun i _ =>
        witt_index_bound_pow hSub (hz i) (e i))
  refine hCoeffMem.mono ?_
  have hDegLeSum : (D : ℤ) ≤ ∑ i ∈ e.support, (e i : ℤ) := by
    have := hP e he
    rw [Finsupp.degree_apply] at this
    exact_mod_cast this
  rw [zero_add, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hDegLeSum (Int.natCast_nonneg Γ)

theorem witt_index_bound_linear_form (hSub : WittFiltrationCriterion) {σ ν : Type} [Fintype κ]
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (l : σ ⊕ ν) :
    WittIndexBound p m Γ K Γ (linearWittDirections p m v l) := by
  refine witt_index_bound_sum hSub _ _ _ fun a _ => ?_
  simpa using (witt_index_bound_add_mul hSub).2 _ _ _ _ (witt_index_bound_map_constant (v l a)) (witt_index_bound_variable a)
end CharPFields

end LinearSubstitutionIndexBound

open LinearSubstitutionIndexBound in
theorem linear_substitution_index_bound : LinearSubstitutionIndexBound := by
  intro _ hSub p _ m Γ θ k d K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ Q x g v w I hΓ hk _ _ hg hI
  classical
  obtain ⟨r, hr⟩ : ∃ r : σ ⊕ ν → WittVector p (CoordPolynomial S fun _ : κ => m + 1), ∀ l, r l =
      eval₂ (WittVector.map C) (linearWittDirections p m v) (aeval (translatedWittCoordinates p ρ x) (g l) - X l) :=
    ⟨_, fun _ => rfl⟩
  have hgy : ∀ l, eval₂ (WittVector.map C) (translatedCoordinateDirections p m ρ x v) (g l) =
      linearWittDirections p m v l + r l := by
    intro l
    have e := eval₂Hom_bind₁ (WittVector.map (C : S →+* CoordPolynomial S fun _ : κ => m + 1))
      (linearWittDirections p m v) (translatedWittCoordinates p ρ x) (g l)
    simp only [coe_eval₂Hom, ← aeval_eq_bind₁] at e
    rw [hr, eval₂_sub, eval₂_X, e]
    show _ = _ + (eval₂ _ (translatedCoordinateDirections p m ρ x v) (g l) - _)
    abel
  have hCoeffMemAll : ∀ l, ∀ j < m + 1, (r l).coeff j ∈ indexAtLeastIdeal p m Γ ((θ + 1) * p ^ m) S κ := by
    intro l j hj
    rw [mem_high_index_ideal_iff]
    intro I' hI'
    have hH := witt_index_bound_eval_of_degree_ge (m := m) (Γ := Γ) (K := K) hSub (linearWittDirections p m v)
      (fun l => witt_index_bound_linear_form hSub v l) (aeval (translatedWittCoordinates p ρ x) (g l) - X l)
      ((θ + k + 1) * p ^ m + 1) (fun e he => (hg l).2.2.2 e he)
    have hm := hH j (Nat.lt_succ_iff.1 hj) I'
    rw [mem_trivial_filtration_iff, coordinate_weight_eq_index] at hm
    rw [hr]
    refine hm ?_
    have hP : 1 ≤ p ^ m := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have hKLeMul : k ≤ k * p ^ m := Nat.le_mul_of_pos_right _ hP
    have h2 : ((θ + k + 1) * p ^ m + 1) * 2 ≤ ((θ + k + 1) * p ^ m + 1) * Γ :=
      Nat.mul_le_mul_left _ (by omega)
    have h0 := Nat.zero_le (θ * p ^ m)
    have hIndexBound : (θ + 1) * p ^ m + 2 * m ≤ ((θ + k + 1) * p ^ m + 1) * Γ := by nlinarith
    have hjm : (j : ℤ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 hj
    have hpj : (1 : ℤ) ≤ (p : ℤ) ^ j :=
      one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    have hIndexBoundInt : (((θ + 1) * p ^ m : ℕ) : ℤ) + 2 * m ≤
        (((θ + k + 1) * p ^ m + 1 : ℕ) : ℤ) * Γ := by exact_mod_cast hIndexBound
    have hIndexLt : (index p m Γ I' : ℤ) < (((θ + 1) * p ^ m : ℕ) : ℤ) := by exact_mod_cast hI'
    have hD : (0 : ℤ) ≤ (((θ + k + 1) * p ^ m + 1 : ℕ) : ℤ) * Γ - 2 * j := by
      have := Int.natCast_nonneg ((θ + 1) * p ^ m)
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hpj hD]
  have hB : ev S (fun _ : σ ⊕ ν => m + 1) (translatedCoordinateDirections p m ρ x v) (shiftedWittJetSubstitution p m x g Q) =
      ev K (fun _ : σ ⊕ ν => m + 1) (fun l => WittVector.map C (x l) + (linearWittDirections p m v l + r l))
        Q := by
    set ψ := (ev S (fun _ : σ ⊕ ν => m + 1) (translatedCoordinateDirections p m ρ x v)).restrictScalars K
      with hψ
    have hPsiC : ∀ s : S, ψ (C s) = C s := fun s => by
      simp [hψ, ev, algebraMap_eq]
    have hMapComp : (WittVector.map (p := p) ψ.toRingHom).comp
        (WittVector.map (C : S →+* CoordPolynomial S fun _ : σ ⊕ ν => m + 1)) =
          WittVector.map (p := p) (C : S →+* CoordPolynomial S fun _ : κ => m + 1) := by
      ext s n
      simp [WittVector.map_coeff, hPsiC]
    rw [shiftedWittJetSubstitution, show (ev S (fun _ : σ ⊕ ν => m + 1) (translatedCoordinateDirections p m ρ x v))
      (ev K _ _ Q) = ψ (ev K _ _ Q) from rfl, ev_map_algHom]
    refine ev_eq_of_truncate_eq (fun l j hj => ?_) Q
    have e1 : WittVector.map ψ.toRingHom (WittVector.map C (x l)) =
        WittVector.map (p := p) (C : S →+* CoordPolynomial S fun _ : κ => m + 1) (x l) := by
      rw [← RingHom.comp_apply, hMapComp]
    have e2 : WittVector.truncate (m + 1) (eval₂ (WittVector.map C)
        (fun i => WittVector.map ψ.toRingHom (wittVariables p (fun _ : σ ⊕ ν => m + 1) S i)) (g l)) =
        WittVector.truncate (m + 1)
          (eval₂ (WittVector.map C) (translatedCoordinateDirections p m ρ x v) (g l)) := by
      refine truncate_eval_eq_of_truncate_eq _ (fun l' => ?_) _
      rw [truncate_eq_iff_coeff]
      intro i hi
      simp only [WittVector.map_coeff, wittVariables, WittVector.coeff_mk, hi, dite_true, hψ, ev,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.coe_restrictScalars']
      exact aeval_X _ (⟨(l', i), hi⟩ : CoordIndex fun _ : σ ⊕ ν => m + 1)
    rw [← hgy l]
    refine (truncate_eq_iff_coeff (n := m + 1)).1 ?_ j hj
    rw [map_add, map_add, map_add, coe_eval₂Hom, MvPolynomial.hom_eval₂, hMapComp, e1, e2]
  have hD : ev K (fun _ : σ ⊕ ν => m + 1) (fun l => WittVector.map C (x l) +
      (linearWittDirections p m v l + r l)) Q - segmentPoint p m x v Q ∈ indexAtLeastIdeal p m Γ
          ((θ + 1) * p ^ m) S κ := by
    rw [← Ideal.Quotient.eq, ← Ideal.Quotient.mkₐ_eq_mk K, show segmentPoint p m x v Q =
      ev K (fun _ : σ ⊕ ν => m + 1) (fun l => WittVector.map C (x l) + linearWittDirections p m v l) Q from rfl,
      ev_map_algHom, ev_map_algHom]
    refine ev_eq_of_truncate_eq (fun l j hj => ?_) Q
    refine (truncate_eq_iff_coeff (n := m + 1)).1 ?_ j hj
    rw [← add_assoc, map_add, map_add (WittVector.truncate (m + 1))]
    have h0 : WittVector.truncate (m + 1)
        (WittVector.map (Ideal.Quotient.mkₐ K
            (indexAtLeastIdeal p m Γ ((θ + 1) * p ^ m) S κ)).toRingHom
          (r l)) = WittVector.truncate (m + 1) 0 := by
      rw [truncate_eq_iff_coeff]
      intro i hi
      simp [WittVector.map_coeff, Ideal.Quotient.eq_zero_iff_mem.2 (hCoeffMemAll l i hi)]
    rw [h0, map_zero, add_zero]
  have hc := (mem_high_index_ideal_iff.1 hD) I hI
  rw [coeff_sub, sub_eq_zero] at hc
  rw [hB, hc]

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial evalWittPolynomial)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open Fintype (card)
open WittGroundRelation

private theorem sum_slotDegree_eq_weight2 {p : ℕ} {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (I : WittMultiIndex fun _ : ι => m + 1) :
    ∑ l, slotDegree p I l = Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => p ^ v.1.2) I := by
  simp only [slotDegree, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem twice_sum_slot_degree_le_index {p : ℕ} {m Γ : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (hΓ : 2 * m + 2 ≤ Γ) (I : WittMultiIndex fun _ : κ => m + 1) : 2 * ∑ k, slotDegree p I k ≤ index p m Γ I := by
  rw [sum_slotDegree_eq_weight2, index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  simp only [smul_eq_mul]
  have : 2 ≤ Γ - 2 * v.1.2 := by omega
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)

theorem specialization_bound_of_filtration : DirectionalMonomialCoeffReduction := by
  intro hSuper hSub p _ m Γ θ c k K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ x v A w I' I hΓ hk hρ hx hI
  rw [ev_monomial_coeff_eq_specialization ρ x v A I' I]
  refine specialise_mem_iSup_weight_mul ρ x v A _ _ _ fun d hd => ⟨⟨index_le hSub hΓ ρ x v A I' I d hd,
    aux_weight_le_sum_slotDegree hSub ρ x v A I' I d hd⟩, coeff_mem_coord_filtration hSuper hSub w ρ x v A I' I d
      (by omega) hρ hx ?_⟩
  have h1 := index_le hSub hΓ ρ x v A I' I d hd
  have h2 := aux_weight_le_sum_slotDegree hSub ρ x v A I' I d hd
  have h3 := twice_sum_slot_degree_le_index (p := p) hΓ I
  have h4 := twice_sum_slot_degree_le_index (p := p) hΓ I'
  rw [sum_slotDegree_eq_weight2] at h4
  have h5 := Finset.sum_compl_add_sum A (fun a => slotDegree p I a)
  have hPowLe2 : (θ + 1) * p ^ m ≤ k * p ^ m := Nat.mul_le_mul_right _ (by omega)
  generalize (θ + 1) * p ^ m = B at hI hPowLe2
  generalize k * p ^ m = C at hPowLe2 ⊢
  omega

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial evalWittPolynomial squareThickening)

private lemma square_thickening_eq_bot_of_lt (p : ℕ) {K : Type} [Field K] (n : ℕ) {ι κ : Type}
    {t : ℝ} {k : ℕ} (r : CoordinateFamily p κ (WittCoordinatePolynomial K n ι)) (hkBound7 : (k : ℝ) < t) :
    squareThickening p K n t k r = ⊥ := by
  have h : (weightAtLeast p (fun _ : κ => n) K 1 t ⊓ weightAtMost p (fun _ : κ => n) K 1 k) = ⊥ := by
    rw [eq_bot_iff]
    intro P hP
    rw [Submodule.mem_inf] at hP
    obtain ⟨h₁, h₂⟩ := hP
    rw [weightAtLeast, mem_restrictSupport_iff] at h₁
    rw [weightAtMost, mem_restrictSupport_iff] at h₂
    rw [Submodule.mem_bot, ← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro a ha
    have e₁ : t ≤ indexWeight p 1 a := h₁ ha
    have e₂ : indexWeight p 1 a ≤ k := h₂ ha
    linarith
  rw [squareThickening, h, Submodule.map_bot]

private lemma ev_witt_eval_coeff_zero2 (p : ℕ) [Fact p.Prime] (m : ℕ) {K S ι : Type}
    [Field K] [CommRing S] [Algebra K S] (x : CoordinateFamily p ι S) (P : MvPolynomial ι (WittVector p K)) :
    ev K _ x ((evalWittPolynomial p K (wittVariables p (fun _ : ι => m + 1) K) P).coeff 0) =
      (evalWittPolynomial p K x P).coeff 0 := by
  let f : WittCoordinatePolynomial K (m + 1) ι →+* S := (ev K (fun _ : ι => m + 1) x).toRingHom
  let φ : MvPolynomial ι (WittVector p K) →+* S :=
    (WittVector.constantCoeff (p := p) (R := S)).comp
      ((WittVector.map f).comp (evalWittPolynomial p K (wittVariables p (fun _ : ι => m + 1) K)))
  let ψ : MvPolynomial ι (WittVector p K) →+* S :=
    (WittVector.constantCoeff (p := p) (R := S)).comp (evalWittPolynomial p K x)
  have key : φ = ψ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [φ, ψ, f, RingHom.comp_apply, evalWittPolynomial, coe_eval₂Hom, eval₂_C,
        WittVector.constantCoeff_apply, WittVector.map_coeff]
      simp
    · intro i
      simp only [φ, ψ, f, RingHom.comp_apply, evalWittPolynomial, coe_eval₂Hom, eval₂_X,
        WittVector.constantCoeff_apply, WittVector.map_coeff]
      simp only [ev, AlgHom.toRingHom_eq_coe, wittVariables, Order.lt_add_one_iff, WittVector.coeff_mk,
        zero_le, ↓reduceDIte, RingHom.coe_coe]
      exact MvPolynomial.aeval_X _ _
  have h := congrArg (fun g => g P) key
  simpa [φ, ψ, f, WittVector.constantCoeff_apply, WittVector.map_coeff] using h

theorem eq_zero_of_lt_and_unit_jacobian : JacobianThickeningVanishing := by
  intro p _ m t k K S σ ν _ _ _ _ _ _ _ _ ρ Q x hkBound7 hQ hunit
  obtain ⟨E, -, hE⟩ := hQ
  rw [square_thickening_eq_bot_of_lt p (m + 1) _ (by exact_mod_cast hkBound7), Submodule.bot_mul,
    Submodule.mem_bot] at hE
  have hCoeffNe : (evalWittPolynomial p K (wittVariables p (fun _ : σ ⊕ ν => m + 1) K) (jacobianDet9 ρ)).coeff 0 ≠ 0 := by
    intro h0
    have h1 := ev_witt_eval_coeff_zero2 p m x (jacobianDet9 ρ)
    rw [h0, map_zero] at h1
    have hu := hunit.map (WittVector.constantCoeff (p := p) (R := S))
    rw [WittVector.constantCoeff_apply, ← h1] at hu
    exact not_isUnit_zero hu
  exact (mul_eq_zero.mp hE).resolve_left (pow_ne_zero _ hCoeffNe)

end ArithmeticCore.FixedDegree2

end
