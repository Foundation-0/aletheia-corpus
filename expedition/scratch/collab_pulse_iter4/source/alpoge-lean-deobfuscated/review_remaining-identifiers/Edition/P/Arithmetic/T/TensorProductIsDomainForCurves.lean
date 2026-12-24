/- Reading edition
Proves L ⊗ K is a domain for every extension L when constants of K are algebraically
closed, first for finite extensions then for all, via coordinates in a basis.
-/

module
public import P.Arithmetic.B.BaseChangeCurveStatements
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.RingTheory.Jacobson.Ring

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
namespace TensorProductIsDomain
open Polynomial IntermediateField
open scoped TensorProduct

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem nat_degree_minpoly_eq_of_rel_alg_closed {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra K Ω] [IsScalarTower k K Ω]
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x) {β : Ω} (hβ : IsIntegral k β) :
    (minpoly K β).natDegree = (minpoly k β).natDegree := by
  have hdvd := minpoly.dvd_map_of_isScalarTower k K β
  have hIntK : IsIntegral K β := hβ.tower_top
  have hcoeff := isIntegral_coeff_of_dvd (minpoly k β) (minpoly K β) (minpoly.monic hβ)
    (minpoly.monic hIntK) hdvd
  have hlifts : minpoly K β ∈ lifts (algebraMap k K) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    obtain ⟨c, hc⟩ := hK _ (hcoeff i).isAlgebraic
    exact ⟨c, hc⟩
  obtain ⟨r, hr, hDegEq, hrMonic⟩ := lifts_and_natDegree_eq_and_monic hlifts (minpoly.monic hIntK)
  have hr0 : aeval β r = 0 := by
    rw [← aeval_map_algebraMap K, hr, minpoly.aeval]
  have h1 : (minpoly k β).natDegree ≤ r.natDegree :=
    natDegree_le_of_dvd (minpoly.dvd k β hr0) hrMonic.ne_zero
  have h2 : (minpoly K β).natDegree ≤ ((minpoly k β).map (algebraMap k K)).natDegree :=
    natDegree_le_of_dvd hdvd ((minpoly.monic hβ).map _).ne_zero
  rw [(minpoly.monic hβ).natDegree_map] at h2
  omega

theorem isDomain_tensor_finite_ext [CharZero k] (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    (k' : Type) [Field k'] [Algebra k k'] [FiniteDimensional k k'] : IsDomain (k' ⊗[k] K) := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element k k'
  let ι : k' →ₐ[k] AlgebraicClosure K := IsAlgClosed.lift
  have hβ : IsIntegral k (ι α) := (Algebra.IsIntegral.isIntegral α).map ι
  let A : IntermediateField k (AlgebraicClosure K) := k⟮ι α⟯
  have hA : A = ι.fieldRange := by
    rw [AlgHom.fieldRange_eq_map, ← hα, IntermediateField.adjoin_map, Set.image_singleton]
  have hLinDisj : A.LinearDisjoint K := by
    refine IntermediateField.LinearDisjoint.of_basis_left (IntermediateField.adjoin.powerBasis hβ).basis ?_
    have h := nat_degree_minpoly_eq_of_rel_alg_closed (K := K) hK hβ
    have hli := linearIndependent_pow (K := K) (ι α)
    have hb : ⇑A.val ∘ ⇑(IntermediateField.adjoin.powerBasis hβ).basis =
        fun i : Fin (minpoly k (ι α)).natDegree => ι α ^ (i : ℕ) := by
      ext i
      simp [A]
    rw [hb]
    exact hli.comp (Fin.cast h.symm) (Fin.cast_injective h.symm)
  have hdom := hLinDisj.isDomain
  let e : k' ≃ₐ[k] A := (AlgEquiv.ofInjectiveField ι).trans (IntermediateField.equivOfEq hA.symm)
  exact (Algebra.TensorProduct.congr e (AlgEquiv.refl : K ≃ₐ[k] K)).toMulEquiv.isDomain

theorem equivFinsupp_map_tensor {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    {κ : Type} [DecidableEq κ] (𝒞 : Module.Basis κ k K) (f : A →ₐ[k] B) (x : A ⊗[k] K) :
    TensorProduct.equivFinsuppOfBasisRight 𝒞 (Algebra.TensorProduct.map f (AlgHom.id k K) x) =
      Finsupp.mapRange f (map_zero f) (TensorProduct.equivFinsuppOfBasisRight 𝒞 x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a y =>
    ext i
    simp [map_smul]
  | add x y hx hy => simp [hx, hy, Finsupp.mapRange_add]

theorem mul_ne_zero_of_nonzero_coords
    (hfin : ∀ (k' : Type) [Field k'] [Algebra k k'] [FiniteDimensional k k'], IsDomain (k' ⊗[k] K))
    {B : Type} [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    {κ : Type} [DecidableEq κ] (𝒞 : Module.Basis κ k K) (x y : B ⊗[k] K) (i j : κ)
    (hx : TensorProduct.equivFinsuppOfBasisRight 𝒞 x i ≠ 0)
    (hy : TensorProduct.equivFinsuppOfBasisRight 𝒞 y j ≠ 0) : x * y ≠ 0 := by
  let eB := TensorProduct.equivFinsuppOfBasisRight (M := B) 𝒞
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
  obtain ⟨m, hm, hProdNotMem2⟩ : ∃ m : Ideal B, m.IsMaximal ∧ eB x i * eB y j ∉ m := by
    have hcj : eB x i * eB y j ∉ (⊥ : Ideal B).jacobson := by
      rw [IsJacobsonRing.out' ⊥ Ideal.isRadical_bot]
      simpa using mul_ne_zero hx hy
    simp only [Ideal.jacobson, Submodule.mem_sInf, Set.mem_ofPred_eq, not_forall] at hcj
    obtain ⟨m, ⟨-, hm⟩, hProdNotMem2⟩ := hcj
    exact ⟨m, hm, hProdNotMem2⟩
  have hdom : NoZeroDivisors ((B ⧸ m) ⊗[k] K) := by
    let : Field (B ⧸ m) := Ideal.Quotient.field m
    have : Algebra.FiniteType k (B ⧸ m) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m) (Ideal.Quotient.mkₐ_surjective k m)
    have : FiniteDimensional k (B ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ m)
    have := hfin (B ⧸ m)
    infer_instance
  let ψ : B ⊗[k] K →ₐ[k] (B ⧸ m) ⊗[k] K := Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k m) (AlgHom.id k K)
  let tensorEquiv := TensorProduct.equivFinsuppOfBasisRight (M := B ⧸ m) 𝒞
  have hψ : ∀ z : B ⊗[k] K, ∀ l, eB z l ∉ m → ψ z ≠ 0 := by
    intro z l hz h
    have := congrArg (fun w => tensorEquiv w l) h
    simp only [ψ, tensorEquiv, equivFinsupp_map_tensor, map_zero, Finsupp.coe_zero, Pi.zero_apply,
      Finsupp.mapRange_apply] at this
    exact hz (Ideal.Quotient.eq_zero_iff_mem.1 this)
  have h1 : ψ x ≠ 0 := hψ x i fun h => hProdNotMem2 (m.mul_mem_right _ h)
  have h2 : ψ y ≠ 0 := hψ y j fun h => hProdNotMem2 (m.mul_mem_left _ h)
  intro hxy
  exact mul_ne_zero h1 h2 (by rw [← map_mul, hxy, map_zero])

theorem isDomain_tensor_of_finite
    (hfin : ∀ (k' : Type) [Field k'] [Algebra k k'] [FiniteDimensional k k'], IsDomain (k' ⊗[k] K))
    (L : Type) [Field L] [Algebra k L] : IsDomain (L ⊗[k] K) := by
  classical
  have : Nontrivial (L ⊗[k] K) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain k L K
      (algebraMap k L).injective (algebraMap k K).injective
  have : NoZeroDivisors (L ⊗[k] K) := by
    refine ⟨fun {a b} hab => ?_⟩
    by_contra hNonzero
    push Not at hNonzero
    obtain ⟨ha, hb⟩ := hNonzero
    let 𝒞 := Module.Basis.ofVectorSpace k K
    let eL := TensorProduct.equivFinsuppOfBasisRight (M := L) 𝒞
    obtain ⟨i, hi⟩ : ∃ i, eL a i ≠ 0 := by
      by_contra h
      push Not at h
      exact ha (eL.injective (by ext i; simp [h i]))
    obtain ⟨j, hj⟩ : ∃ j, eL b j ≠ 0 := by
      by_contra h
      push Not at h
      exact hb (eL.injective (by ext j; simp [h j]))
    let S : Finset L := (eL a).support.image (eL a) ∪ (eL b).support.image (eL b)
    let A : Subalgebra k L := Algebra.adjoin k (S : Set L)
    have hmem : ∀ (x : L ⊗[k] K), (x = a ∨ x = b) → ∀ i, eL x i ∈ A := by
      rintro x hx i
      by_cases h0 : eL x i = 0
      · rw [h0]; exact zero_mem A
      · refine Algebra.subset_adjoin ?_
        rcases hx with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 h0))
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 h0))
    let eA := TensorProduct.equivFinsuppOfBasisRight (M := A) 𝒞
    let lift : ∀ x : L ⊗[k] K, (x = a ∨ x = b) → A ⊗[k] K := fun x hx =>
      eA.symm (Finsupp.onFinset (eL x).support (fun i => ⟨eL x i, hmem x hx i⟩) (fun i h =>
        Finsupp.mem_support_iff.2 fun h' => h (Subtype.ext h')))
    have hlift : ∀ (x) (hx : x = a ∨ x = b), eA (lift x hx) = Finsupp.onFinset (eL x).support (fun i => ⟨eL x i, hmem x hx i⟩)
        (fun i h => Finsupp.mem_support_iff.2 fun h' => h (Subtype.ext h')) := fun x hx => eA.apply_symm_apply _
    let φ : A ⊗[k] K →ₐ[k] L ⊗[k] K := Algebra.TensorProduct.map A.val (AlgHom.id k K)
    have hφ : Function.Injective φ := by
      intro x y hxy
      apply eA.injective
      have := congrArg eL hxy
      simp only [φ, eL, equivFinsupp_map_tensor] at this
      exact Finsupp.mapRange_injective _ _ Subtype.val_injective this
    have hLift : ∀ (x) (hx : x = a ∨ x = b), φ (lift x hx) = x := by
      intro x hx
      apply eL.injective
      simp only [φ, eL, equivFinsupp_map_tensor]
      rw [hlift x hx]
      ext i
      simp [eL]
    let a' := lift a (Or.inl rfl)
    let b' := lift b (Or.inr rfl)
    have hab' : a' * b' = 0 := hφ (by rw [map_mul, hLift a (Or.inl rfl), hLift b (Or.inr rfl), hab, map_zero])
    have hca : eA a' i = ⟨eL a i, hmem a (Or.inl rfl) i⟩ := by rw [hlift a (Or.inl rfl)]; simp
    have hcb : eA b' j = ⟨eL b j, hmem b (Or.inr rfl) j⟩ := by rw [hlift b (Or.inr rfl)]; simp
    have hEaNe : eA a' i ≠ 0 := by rw [hca]; exact fun h => hi (congrArg Subtype.val h)
    have hEbNe : eA b' j ≠ 0 := by rw [hcb]; exact fun h => hj (congrArg Subtype.val h)
    have : Algebra.FiniteType k A :=
      (Subalgebra.fg_iff_finiteType A).1 (Subalgebra.fg_adjoin_finset S)
    exact mul_ne_zero_of_nonzero_coords hfin 𝒞 a' b' i j hEaNe hEbNe hab'
  exact NoZeroDivisors.to_isDomain _

end TensorProductIsDomain

theorem tensor_isDomain_of_curve : TensorProductIsDomain := by
  intro k K L _ _ _ _ _ _ hK
  exact TensorProductIsDomain.isDomain_tensor_of_finite (fun k' _ _ _ => TensorProductIsDomain.isDomain_tensor_finite_ext hK.2 k') L
end ArithmeticCore.HankelDeterminantsAndCurves
