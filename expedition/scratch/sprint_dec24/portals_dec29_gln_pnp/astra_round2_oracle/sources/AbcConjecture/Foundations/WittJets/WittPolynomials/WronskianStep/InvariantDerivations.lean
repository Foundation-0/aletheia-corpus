module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.WronskianStep.Expansion

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials.WronskianStep
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

section ring
variable {K : Type} [CommRing K] {y : Var dep}

theorem D_single_mul (x : Var dep) (Q R : O K dep) :
    D p K (Finsupp.single x 1) (Q * R) = Q * D p K (Finsupp.single x 1) R + R * D p K (Finsupp.single x 1) Q := by
  rw [D_single_eq x (Q * R), D_single_eq x Q, D_single_eq x R, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [pderiv_mul]
  ring

omit [Fintype ι] in
theorem D_single_X_mem (hy : y.1.2 + 1 = dep y.1.1) (x u : Var dep) :
    D p K (Finsupp.single x 1) (X u) ∈ Off K y := by
  refine supported_mono ?_ (D_single_X x u).2.2
  rintro t ⟨h1, h2⟩ rfl
  have := u.2
  rw [← h1] at this
  omega

theorem D_single_mem (hy : y.1.2 + 1 = dep y.1.1) (x : Var dep) {a : O K dep} (ha : a ∈ Off K y) :
    D p K (Finsupp.single x 1) a ∈ Off K y := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨u, -, rfl⟩ := ha; exact D_single_X_mem hy x u
  | algebraMap c =>
    rw [D_single_eq]
    exact sum_mem fun u _ => by rw [algebraMap_eq, pderiv_C, mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b ha' hb' ha hb => rw [D_single_mul]; exact add_mem (mul_mem ha' hb) (mul_mem hb' ha)

theorem D_single_top (hy : y.1.2 + 1 = dep y.1.1) (Q : O K dep) : D p K (Finsupp.single y 1) Q = pderiv y Q := by
  rw [D_single_eq, Finset.sum_eq_single y, (D_single_X y y).1 rfl, one_mul]
  · intro u _ hu
    rw [(D_single_X y u).2.1, zero_mul]
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    have h1 : u.1.1 = y.1.1 := not_not.1 h1
    have := u.2
    rw [h1] at this
    exact hu (Subtype.ext (Prod.ext h1 (by omega)))
  · simp

variable (K y) in
def conj (E : Module.End K (O K dep)) : Polynomial (Off K y) →+ Polynomial (Off K y) :=
  AddMonoidHom.mk' (fun f => θ K y (E (ε K y f))) fun f g => by rw [map_add, map_add, map_add]

omit [Fintype ι] in
theorem conj_apply (E : Module.End K (O K dep)) (f : Polynomial (Off K y)) :
    conj K y E f = θ K y (E (ε K y f)) := rfl

omit [Fintype ι] in
theorem conj_iterate (E : Module.End K (O K dep)) (i : ℕ) (Q : O K dep) :
    (conj K y E)^[i] (θ K y Q) = θ K y ((E ^ i) Q) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, conj_apply, ε_θ, pow_succ', Module.End.mul_apply]

theorem tri_conj (hy : y.1.2 + 1 = dep y.1.1) (x : Var dep) : Tri (conj K y (D p K (Finsupp.single x 1))) where
  mul f g := by
    rw [conj_apply, conj_apply, conj_apply, map_mul, D_single_mul, map_add, map_mul, map_mul, θ_ε, θ_ε]
  const a := ⟨⟨_, D_single_mem hy x a.2⟩, by rw [conj_apply, ε_C]; exact θ_coe ⟨_, D_single_mem hy x a.2⟩⟩
  var := ⟨⟨_, D_single_X_mem hy x y⟩, by rw [conj_apply, ε_X]; exact θ_coe ⟨_, D_single_X_mem hy x y⟩⟩

theorem D_pow_mem_dEq {ω : ι → ℝ} {γ : ℝ} {Q : O K dep} (h : Q ∈ dEq p dep K ω γ) (I : Mon dep) (i : ℕ) :
    (D p K I ^ i) Q ∈ dEq p dep K ω (γ - i * deg p ω I) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact D_dEq I ih

omit [Fintype ι] [DecidableEq ι] in
theorem varDegree_eq_one_of_top (hy : y.1.2 + 1 = dep y.1.1) : dv p y = 1 := by
  rw [dv, hy, div_self (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]

theorem deg_eq_of_tw {ω : ι → ℝ} {I J : Mon dep} {k : ℕ} (h : tw p J = k • tw p I) :
    deg p ω J = k * deg p ω I := by
  rw [deg_eq_tw, deg_eq_tw, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
  ring
end ring

variable {K : Type} [Field K] [Infinite K]

theorem D_pow_mem_ideal (I : Mon dep) (i : ℕ) {c : ℝ} (h : i * deg p 1 I ≤ c) (Q : O K dep) :
    (D p K I ^ i) Q ∈ Ideal.span {x | ∃ J : Mon dep, deg p 1 J ≤ c ∧ x = D p K J Q} := by
  have hE := D_pow_mem (p := p) (K := K) I i
  generalize D p K I ^ i = E at hE
  induction hE using Submodule.span_induction with
  | mem E hE =>
    obtain ⟨J, hJ, rfl⟩ := hE
    exact Ideal.subset_span ⟨J, (deg_eq_of_tw hJ).trans_le h, rfl⟩
  | zero => exact zero_mem _
  | add E E' _ _ hE hE' => exact add_mem hE hE'
  | smul a E _ hE =>
    rw [LinearMap.smul_apply, smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ hE

theorem exists_root [CharP K p] {y : Var dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0) :
    ∃ x : Var dep, dv p x * p = 1 ∧ ∀ Q : O K dep, (D p K (Finsupp.single x 1) ^ p) Q = pderiv y Q := by
  obtain ⟨⟨l, j⟩, hj⟩ := y
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy0
  refine ⟨⟨(l, j), by dsimp only at hj ⊢; omega⟩, ?_, fun Q => ?_⟩
  · have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    have hy' : j + 1 + 1 = dep l := hy
    change (p : ℝ) ^ (j + 1) / (p : ℝ) ^ dep l * p = 1
    rw [← hy', div_mul_eq_mul_div, ← pow_succ, div_self (pow_ne_zero _ hp)]
  · rw [D_single_pow l j 1 hj]
    exact D_single_top hy Q

end AbcFoundations.WittJets.WittPolynomials.WronskianStep
