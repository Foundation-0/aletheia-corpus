/- Reading edition
Constructs a directional Taylor homomorphism using divided iterated derivations and proves
that its Hankel determinants are homogeneous of degree D² with coefficients in the
designated subfield.
-/

module
public import P.Consequences.C.CurveDifferentialsAndTaylorDeterminants

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open MvPolynomial Finset

namespace TaylorHomAndHankelProperties

section ForGenericSequence

variable {k L σ : Type} [Field k] [Field L] [Algebra k L]

def coeffDerivation4 (d : Derivation k L L) (p : MvPolynomial σ L) : MvPolynomial σ L :=
  ∑ β ∈ p.support, monomial β (d (p.coeff β))

theorem coeff_coeff_derivation (d : Derivation k L L) (p : MvPolynomial σ L) (γ : σ →₀ ℕ) :
    (coeffDerivation4 d p).coeff γ = d (p.coeff γ) := by
  classical
  rw [coeffDerivation4, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

theorem coeff_deriv_add (d : Derivation k L L) (p q : MvPolynomial σ L) :
    coeffDerivation4 d (p + q) = coeffDerivation4 d p + coeffDerivation4 d q := by
  ext γ; simp [coeff_coeff_derivation]

theorem coeff_deriv_smul (d : Derivation k L L) (c : k) (p : MvPolynomial σ L) :
    coeffDerivation4 d (c • p) = c • coeffDerivation4 d p := by
  ext γ; simp [coeff_coeff_derivation]

theorem coeff_deriv_C (d : Derivation k L L) (c : L) :
    coeffDerivation4 d (C c : MvPolynomial σ L) = C (d c) := by
  classical
  ext γ; simp only [coeff_coeff_derivation, coeff_C]; split_ifs <;> simp

theorem coeff_deriv_C_mul (d : Derivation k L L) (c : L) (p : MvPolynomial σ L) :
    coeffDerivation4 d (C c * p) = C (d c) * p + C c * coeffDerivation4 d p := by
  ext γ; simp [coeff_coeff_derivation, coeff_C_mul, Derivation.leibniz]; ring

theorem coeff_deriv_X_mul (d : Derivation k L L) (i : σ) (p : MvPolynomial σ L) :
    coeffDerivation4 d (X i * p) = X i * coeffDerivation4 d p := by
  classical
  ext γ; simp only [coeff_coeff_derivation, coeff_X_mul']; split_ifs <;> simp

theorem coeff_deriv_mul (d : Derivation k L L) (p q : MvPolynomial σ L) :
    coeffDerivation4 d (p * q) = p * coeffDerivation4 d q + q * coeffDerivation4 d p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [coeff_deriv_C_mul, coeff_deriv_C]; ring
  | add p₁ p₂ h₁ h₂ => rw [add_mul, coeff_deriv_add, coeff_deriv_add, h₁, h₂]; ring
  | mul_X p i h =>
    rw [show p * X i * q = X i * (p * q) by ring, coeff_deriv_X_mul, h, mul_comm p (X i), coeff_deriv_X_mul]
    ring

theorem coeff_deriv_one (d : Derivation k L L) : coeffDerivation4 d (1 : MvPolynomial σ L) = 0 := by
  rw [← C_1, coeff_deriv_C, Derivation.map_one_eq_zero, C_0]

theorem iterate_derivation_sum2 (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (n : ℕ) {A : Type} (s : Finset A)
    (g : A → MvPolynomial σ L) : δ^[n] (∑ a ∈ s, g a) = ∑ a ∈ s, δ^[n] (g a) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sum]

theorem iterate_derivation_mul (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (n : ℕ) (p q : MvPolynomial σ L) :
    δ^[n] (p * q) = ∑ ij ∈ antidiagonal n, n.choose ij.1 • (δ^[ij.1] p * δ^[ij.2] q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := MvPolynomial σ L) (fun i j => δ^[i] p * δ^[j] q) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, Derivation.leibniz, smul_add,
      sum_add_distrib, smul_eq_mul]
    congr 1
    refine sum_congr rfl fun ij hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm, mul_comm]

def dividedIterate (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (n : ℕ) (p : MvPolynomial σ L) :
    MvPolynomial σ L :=
  ((n.factorial : L)⁻¹) • δ^[n] p

theorem inv_factorial_mul_choose [CharZero L] {n i j : ℕ} (h : i + j = n) :
    (n.factorial : L)⁻¹ * (n.choose i : L) = (i.factorial : L)⁻¹ * (j.factorial : L)⁻¹ := by
  subst h
  have e := congrArg (Nat.cast (R := L)) (Nat.add_choose_mul_factorial_mul_factorial j i)
  rw [add_comm j i] at e
  push_cast at e
  have hi : (i.factorial : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hj : (j.factorial : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hn : ((i + j).factorial : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  field_simp
  rw [← e]; ring

theorem divided_iterate_mul [CharZero L] (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (n : ℕ)
    (p q : MvPolynomial σ L) :
    dividedIterate δ n (p * q) = ∑ ij ∈ antidiagonal n, dividedIterate δ ij.1 p * dividedIterate δ ij.2 q := by
  rw [dividedIterate, iterate_derivation_mul, Finset.smul_sum]
  refine sum_congr rfl fun ij hij => ?_
  rw [dividedIterate, dividedIterate, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul L, smul_smul,
    inv_factorial_mul_choose (mem_antidiagonal.1 hij)]

theorem divided_iterate_one (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (n : ℕ) :
    dividedIterate δ n 1 = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [dividedIterate]
  | succ n =>
    rw [dividedIterate, Function.iterate_succ_apply, Derivation.map_one_eq_zero, iterate_map_zero, smul_zero]
    simp

def taylorHom [CharZero L] (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) :
    L →+* PowerSeries (MvPolynomial σ L) where
  toFun f := PowerSeries.mk fun m => dividedIterate δ m (C f)
  map_one' := by ext m; simp [divided_iterate_one, PowerSeries.coeff_one]
  map_mul' f g := by ext m; simp [PowerSeries.coeff_mul, divided_iterate_mul]
  map_zero' := by ext m; simp [dividedIterate]
  map_add' f g := by ext m; simp [dividedIterate, iterate_map_add]

theorem coeff_taylor_hom [CharZero L] (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (f : L) (m : ℕ) :
    PowerSeries.coeff m (taylorHom δ f) = dividedIterate δ m (C f) :=
  PowerSeries.coeff_mk m fun m => dividedIterate δ m (C f)

theorem coeff_deriv_is_homogeneous (d : Derivation k L L) {p : MvPolynomial σ L} {n : ℕ} (hp : p.IsHomogeneous n) :
    (coeffDerivation4 d p).IsHomogeneous n := by
  intro γ hγ
  rw [coeff_coeff_derivation] at hγ
  exact hp fun h => hγ (by rw [h, map_zero])

theorem sum_hankel_indices_eq_sq (D : ℕ) (τ : Equiv.Perm (Fin D)) : ∑ i, ((τ i : ℕ) + i + 1) = D ^ 2 := by
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp τ (fun i : Fin D => (i : ℕ)),
    Fin.sum_univ_eq_sum_range (fun i => i) D]
  have := Finset.sum_range_id_mul_two D
  cases D with
  | zero => simp
  | succ D => simp at this ⊢; nlinarith

theorem hankel_det_is_homogeneous {c : ℕ → MvPolynomial σ L} (hc : ∀ m, (c m).IsHomogeneous m) (D : ℕ) :
    (shiftedHankelDet c D).IsHomogeneous (D ^ 2) := by
  rw [shiftedHankelDet, Matrix.det_apply, ← mem_homogeneousSubmodule]
  refine Submodule.sum_mem _ fun τ _ => ?_
  rw [Units.smul_def]
  refine Submodule.smul_of_tower_mem _ _ ?_
  rw [mem_homogeneousSubmodule, ← sum_hankel_indices_eq_sq D τ]
  exact IsHomogeneous.prod _ _ _ fun i _ => hc _

variable (F : IntermediateField k L)

theorem mem_map_range_iff_coeff_mem2 (p : MvPolynomial σ L) :
    p ∈ (MvPolynomial.map (algebraMap F L)).range ↔ ∀ β, p.coeff β ∈ F := by
  constructor
  · rintro ⟨q, rfl⟩ β
    rw [coeff_map]
    exact (q.coeff β).2
  · intro h
    have := (mem_range_map_iff_coeffs_subset (f := algebraMap F L) (x := p)).2 fun c hc => by
      obtain ⟨β, -, rfl⟩ := mem_coeffs_iff.1 hc
      exact ⟨⟨_, h β⟩, rfl⟩
    exact this

theorem hankel_det_mem_map_range {c : ℕ → MvPolynomial σ L} (hc : ∀ m, c m ∈ (MvPolynomial.map (algebraMap F L)).range) (D : ℕ) :
    shiftedHankelDet c D ∈ (MvPolynomial.map (algebraMap F L)).range := by
  rw [shiftedHankelDet, Matrix.det_apply]
  refine Subring.sum_mem _ fun τ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (Subring.prod_mem _ fun i _ => hc _) _


variable [Fintype σ]

def directionalDerivation2 (d : σ → Derivation k L L) : Derivation k (MvPolynomial σ L) (MvPolynomial σ L) where
  toFun p := ∑ a, X a * coeffDerivation4 (d a) p
  map_add' p q := by simp only [coeff_deriv_add, mul_add, sum_add_distrib]
  map_smul' c p := by simp only [coeff_deriv_smul, mul_smul_comm, RingHom.id_apply, Finset.smul_sum]
  map_one_eq_zero' := by simp [coeff_deriv_one]
  leibniz' p q := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_deriv_mul, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring

theorem directional_derivation_apply (d : σ → Derivation k L L) (p : MvPolynomial σ L) :
    directionalDerivation2 d p = ∑ a, X a * coeffDerivation4 (d a) p := rfl

theorem directional_derivation_C (d : σ → Derivation k L L) (c : L) :
    directionalDerivation2 d (C c) = ∑ a, X a * C (d a c) := by
  simp only [directional_derivation_apply, coeff_deriv_C]

theorem directional_derivation_X (d : σ → Derivation k L L) (i : σ) : directionalDerivation2 d (X i) = 0 := by
  rw [directional_derivation_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [show (X i : MvPolynomial σ L) = X i * 1 from (mul_one _).symm, coeff_deriv_X_mul, coeff_deriv_one, mul_zero,
    mul_zero]

theorem iterate_directional_deriv_X_mul (d : σ → Derivation k L L) (i : σ) (n : ℕ) (p : MvPolynomial σ L) :
    (directionalDerivation2 d)^[n] (X i * p) = X i * (directionalDerivation2 d)^[n] p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Derivation.leibniz,
      directional_derivation_X, smul_zero, add_zero, smul_eq_mul]


theorem derivative_directional_taylor [CharZero L] (d : σ → Derivation k L L) (f : L) :
    PowerSeries.derivative (R := MvPolynomial σ L) (taylorHom (directionalDerivation2 d) f) =
      ∑ a, PowerSeries.C (X a) * taylorHom (directionalDerivation2 d) (d a f) := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_derivative, map_sum]
  simp only [PowerSeries.coeff_C_mul, taylorHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk]
  rw [dividedIterate, Function.iterate_succ_apply, directional_derivation_C, iterate_derivation_sum2]
  simp only [iterate_directional_deriv_X_mul, dividedIterate, Finset.smul_sum, Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  have hc : ((n : MvPolynomial σ L) + 1) = C ((n : L) + 1) := by simp
  have hn : (n.factorial : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hs : ((n : L) + 1) * ((n + 1).factorial : L)⁻¹ = (n.factorial : L)⁻¹ := by
    rw [Nat.factorial_succ]; push_cast; field_simp
  rw [hc, mul_comm, ← smul_eq_C_mul, smul_smul, hs, mul_smul_comm]

theorem directional_deriv_is_homogeneous (d : σ → Derivation k L L) {p : MvPolynomial σ L} {n : ℕ}
    (hp : p.IsHomogeneous n) : (directionalDerivation2 d p).IsHomogeneous (n + 1) := by
  rw [directional_derivation_apply]
  refine IsHomogeneous.sum _ _ _ fun a _ => ?_
  rw [add_comm]
  exact (isHomogeneous_X L a).mul (coeff_deriv_is_homogeneous _ hp)

theorem divided_iterate_C_is_homogeneous (d : σ → Derivation k L L) (f : L) (n : ℕ) :
    (dividedIterate (directionalDerivation2 d) n (C f)).IsHomogeneous n := by
  have h : ((directionalDerivation2 d)^[n] (C f)).IsHomogeneous n := by
    induction n with
    | zero => exact isHomogeneous_C (σ := σ) f
    | succ n ih => rw [Function.iterate_succ_apply']; exact directional_deriv_is_homogeneous d ih
  have := (isHomogeneous_C (σ := σ) ((n.factorial : L)⁻¹)).mul h
  rwa [zero_add, ← smul_eq_C_mul] at this


theorem divided_iterate_C_mem_map_range (d : σ → Derivation k L L) (hd : ∀ a, ∀ y ∈ F, d a y ∈ F) {f : L} (hf : f ∈ F) (n : ℕ) :
    dividedIterate (directionalDerivation2 d) n (C f) ∈ (MvPolynomial.map (algebraMap F L)).range := by
  have hC : ∀ c ∈ F, (C c : MvPolynomial σ L) ∈ (MvPolynomial.map (algebraMap F L)).range :=
    fun c hc => ⟨C ⟨c, hc⟩, map_C _ _⟩
  have h : (directionalDerivation2 d)^[n] (C f) ∈ (MvPolynomial.map (algebraMap F L)).range := by
    induction n with
    | zero => exact hC f hf
    | succ n ih =>
      rw [Function.iterate_succ_apply', directional_derivation_apply]
      refine Subring.sum_mem _ fun a _ => Subring.mul_mem _ ⟨X a, map_X _ _⟩ ?_
      rw [mem_map_range_iff_coeff_mem2]
      intro γ
      rw [coeff_coeff_derivation]
      exact hd a _ ((mem_map_range_iff_coeff_mem2 F _).1 ih γ)
  rw [dividedIterate, smul_eq_C_mul]
  exact Subring.mul_mem _ (hC _ (inv_mem (natCast_mem F _))) h

end ForGenericSequence


section Flow

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : IntegralBasisData k K} {ι : Type} [DecidableEq ι]
  (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι))

theorem x_inl_mem_sub (j : 𝓑.Index2) (f : K) : P.x (.inl j) f ∈ P.sub2 (Set.range Sum.inl) :=
  IntermediateField.subset_adjoin _ _ (Set.mem_iUnion₂.2 ⟨.inl j, ⟨j, rfl⟩, f, rfl⟩)

theorem deriv_mem_left_sub_of_generators (d : Derivation k P.L P.L)
    (hd : ∀ j f, d (P.x (.inl j) f) ∈ P.sub2 (Set.range Sum.inl)) {y : P.L}
    (hy : y ∈ P.sub2 (Set.range Sum.inl)) : d y ∈ P.sub2 (Set.range Sum.inl) := by
  induction hy using IntermediateField.adjoin_induction with
  | mem y hy =>
    simp only [Set.mem_iUnion, Set.mem_range] at hy
    obtain ⟨_, ⟨j, rfl⟩, f, rfl⟩ := hy
    exact hd j f
  | algebraMap c => rw [Derivation.map_algebraMap]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | inv y hy h =>
    rw [Derivation.leibniz_inv, smul_eq_mul, neg_mul]
    exact neg_mem (mul_mem (pow_mem (inv_mem hy) 2) h)
  | mul y z hy hz h₁ h₂ =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hy h₂) (mul_mem hz h₁)

theorem partial_deriv_mem_left_sub (i : 𝓑.Index2 ⊕ ι) {y : P.L} (hy : y ∈ P.sub2 (Set.range Sum.inl)) :
    P.pd i y ∈ P.sub2 (Set.range Sum.inl) := by
  refine deriv_mem_left_sub_of_generators P _ (fun j f => ?_) hy
  rw [P.pdOnVars]
  split_ifs with h
  · subst h; exact x_inl_mem_sub P j _
  · exact zero_mem _

theorem inverse_eval_matrix_mem_left_sub (a j : 𝓑.Index2) :
    (Matrix.of fun j b => coordinateValue P (.inl j) b)⁻¹ a j ∈ P.sub2 (Set.range Sum.inl) := by
  let M : Matrix 𝓑.Index2 𝓑.Index2 (P.sub2 (Set.range Sum.inl)) :=
    Matrix.of fun j b => ⟨coordinateValue P (.inl j) b, x_inl_mem_sub P j _⟩
  have hM : (Matrix.of fun j b => coordinateValue P (.inl j) b) = (algebraMap _ P.L).mapMatrix M := by ext; rfl
  rw [hM, Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate, Matrix.smul_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, smul_eq_mul, Ring.inverse_eq_inv', ← map_inv₀, ← map_mul]
  exact (M.det⁻¹ * M.adjugate a j).2

theorem dual_derivation_mem_left_sub (a : 𝓑.Index2) {y : P.L} (hy : y ∈ P.sub2 (Set.range Sum.inl)) :
    coordinateDerivation P a y ∈ P.sub2 (Set.range Sum.inl) := by
  simp only [coordinateDerivation, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  refine sum_mem fun j _ => ?_
  simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_mem (inverse_eval_matrix_mem_left_sub P a j) (partial_deriv_mem_left_sub P _ hy)

theorem shifted_product_mem_left_sub (e : ℕ) : shiftedParameterProduct P e ∈ P.sub2 (Set.range Sum.inl) :=
  prod_mem fun j _ => sub_mem (natCast_mem _ e) (x_inl_mem_sub P j _)

end Flow

end TaylorHomAndHankelProperties

open TaylorHomAndHankelProperties in
theorem taylor_hom_and_hankel_properties : TaylorHomAndHankelProperties := by
  intro k K _ _ _ 𝓑 ι _ P
  refine ⟨⟨taylorHom (directionalDerivation2 (coordinateDerivation P)), fun f m => coeff_taylor_hom _ f m,
    fun f => derivative_directional_taylor (coordinateDerivation P) f⟩, fun e D => ⟨?_, fun β => ?_⟩⟩
  · exact hankel_det_is_homogeneous (fun m => divided_iterate_C_is_homogeneous (coordinateDerivation P) _ m) D
  · have hf : shiftedParameterProduct P e / shiftedParameterProduct P 0 ∈ P.sub2 (Set.range Sum.inl) := div_mem (shifted_product_mem_left_sub P e) (shifted_product_mem_left_sub P 0)
    exact (mem_map_range_iff_coeff_mem2 _ _).1
      (hankel_det_mem_map_range _ (fun m => divided_iterate_C_mem_map_range _ (coordinateDerivation P) (fun a _ hy => dual_derivation_mem_left_sub P a hy) hf m) D) β

end ArithmeticResults.Curves2
