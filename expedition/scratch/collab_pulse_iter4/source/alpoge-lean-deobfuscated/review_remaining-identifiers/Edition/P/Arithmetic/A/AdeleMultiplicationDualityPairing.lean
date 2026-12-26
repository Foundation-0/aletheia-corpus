/- Reading edition
Builds multiplication of adele-like families by a function, checks it preserves bounded,
diagonal and sum subspaces, and uses it to define an injective pairing from Riemann–Roch
spaces into duals, assembling a duality statement.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private noncomputable def mulAdele (x : F) : (Place5 k F → F) →ₗ[k] (Place5 k F → F) where
  toFun α := fun P => x * α P
  map_add' α β := by funext P; simp [mul_add]
  map_smul' c α := by funext P; simp

private theorem mulAdele_apply (x : F) (α : Place5 k F → F) :
    mulAdele x α = fun P => x * α P := rfl

private theorem mulAdele_mem_adeles [IsCurveFunctionField k F] (hM : OrderMul) (hDataZ : orderFiniteSupport) (x : F)
    {α : Place5 k F → F} (hα : α ∈ repartitionSpace k F) : mulAdele x α ∈ repartitionSpace k F := by
  by_cases hx : x = 0
  · have h0 : mulAdele x α = 0 := by funext P; simp [mulAdele_apply, hx]
    rw [h0]
    exact Submodule.zero_mem _
  have hle : repartitionSpace k F ≤ (repartitionSpace k F).comap (mulAdele x) := by
    unfold repartitionSpace
    refine Submodule.span_le.mpr fun β hβ => ?_
    refine Submodule.subset_span ?_
    show {P : Place5 k F | ¬ P.OrderAtLeast3 0 (x * β P)}.Finite
    have hβ' : {P : Place5 k F | ¬ P.OrderAtLeast3 0 (β P)}.Finite := hβ
    refine ((hDataZ k F x hx).union hβ').subset fun P hP => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    apply hP
    have hx0 : P.OrderAtLeast3 0 x := Or.inr (by omega)
    simpa using P.bounded_mul67 hM hx0 h.2
  exact hle hα

private theorem mulAdele_mem_bounded [IsCurveFunctionField k F] (hM : OrderMul) {x : F} {D E : Divisor2 k F}
    (hx : ∀ P : Place5 k F, P.OrderAtLeast3 (-(D P)) x) {α : Place5 k F → F} (hα : α ∈ boundedRepartitions E) :
    mulAdele x α ∈ boundedRepartitions (D + E) := by
  have hle : boundedRepartitions E ≤ (boundedRepartitions (D + E)).comap (mulAdele x) := by
    unfold boundedRepartitions
    refine Submodule.span_le.mpr fun β hβ => ?_
    refine Submodule.subset_span ?_
    intro P
    have hβ' : P.OrderAtLeast3 (-(E P)) (β P) := hβ P
    refine P.bounded_mono232 ?_ (P.bounded_mul67 hM (hx P) hβ')
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega
  exact hle hα

private theorem mulAdele_mem_diagonal (x : F) {α : Place5 k F → F} (hα : α ∈ diagonalSubmodule k F) :
    mulAdele x α ∈ diagonalSubmodule k F := by
  simp only [diagonalSubmodule, LinearMap.mem_range] at hα ⊢
  obtain ⟨f, rfl⟩ := hα
  exact ⟨x * f, by funext P; simp [mulAdele_apply]⟩

private theorem mulAdele_mem_sup [IsCurveFunctionField k F] (hM : OrderMul) {x : F} {D E : Divisor2 k F}
    (hx : ∀ P : Place5 k F, P.OrderAtLeast3 (-(D P)) x) {α : Place5 k F → F} (hα : α ∈ boundedRepartitions E ⊔ diagonalSubmodule k F) :
    mulAdele x α ∈ boundedRepartitions (D + E) ⊔ diagonalSubmodule k F := by
  have hle : boundedRepartitions E ⊔ diagonalSubmodule k F ≤ (boundedRepartitions (D + E) ⊔ diagonalSubmodule k F).comap (mulAdele x) :=
    sup_le (fun β hβ => Submodule.mem_sup_left (mulAdele_mem_bounded hM hx hβ))
      (fun β hβ => Submodule.mem_sup_right (mulAdele_mem_diagonal x hβ))
  exact hle hα

private noncomputable def sectionToQuotientDual [IsCurveFunctionField k F] (hI : memRRSpaceIff) (hM : OrderMul)
    (lam : (Place5 k F → F) →ₗ[k] k) (E B : Divisor2 k F)
    (hLamZero : ∀ α ∈ boundedRepartitions E ⊔ diagonalSubmodule k F, lam α = 0) :
    riemannRochSpace2 k (E + B) →ₗ[k] Module.Dual k (closureRing k (-B)) where
  toFun x := Submodule.liftQ _ (lam ∘ₗ mulAdele (x : F) ∘ₗ (repartitionSpace k F).subtype) (by
    intro β hβ
    rw [LinearMap.mem_ker]
    have h := mulAdele_mem_sup hM ((hI k F (E + B) x).mp x.2) (Submodule.mem_comap.mp hβ)
    rw [add_neg_cancel_right] at h
    exact hLamZero _ h)
  map_add' x y := by
    refine LinearMap.ext fun q => ?_
    obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [Submodule.liftQ_apply, LinearMap.add_apply, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.coe_add, mulAdele_apply]
    rw [← map_add]
    congr 1
    funext P
    simp [add_mul]
  map_smul' c x := by
    refine LinearMap.ext fun q => ?_
    obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [Submodule.liftQ_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      Submodule.coe_subtype, SetLike.val_smul, mulAdele_apply, RingHom.id_apply]
    rw [← map_smul]
    congr 1
    funext P
    simp

private theorem pairing_apply [IsCurveFunctionField k F] (hI : memRRSpaceIff) (hM : OrderMul)
    (lam : (Place5 k F → F) →ₗ[k] k) (E B : Divisor2 k F)
    (hLamZero : ∀ α ∈ boundedRepartitions E ⊔ diagonalSubmodule k F, lam α = 0) (x : riemannRochSpace2 k (E + B)) (β : repartitionSpace k F) :
    sectionToQuotientDual hI hM lam E B hLamZero x (Submodule.Quotient.mk β) = lam (mulAdele (x : F) β) := rfl

private theorem pairing_injective [IsCurveFunctionField k F] (hI : memRRSpaceIff) (hM : OrderMul) (hDataZ : orderFiniteSupport)
    (lam : (Place5 k F → F) →ₗ[k] k) (E B : Divisor2 k F)
    (hLamZero : ∀ α ∈ boundedRepartitions E ⊔ diagonalSubmodule k F, lam α = 0) (hNonzero : ∃ α ∈ repartitionSpace k F, lam α ≠ 0) :
    Function.Injective (sectionToQuotientDual hI hM lam E B hLamZero) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  by_contra h0
  have hx0 : (x : F) ≠ 0 := fun h => h0 (Subtype.ext h)
  obtain ⟨α, hα, hAlphaSpec6⟩ := hNonzero
  apply hAlphaSpec6
  have hβ : mulAdele (x : F)⁻¹ α ∈ repartitionSpace k F := mulAdele_mem_adeles hM hDataZ _ hα
  have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) (Submodule.Quotient.mk ⟨_, hβ⟩)
  rw [pairing_apply, LinearMap.zero_apply] at h
  simpa [mulAdele_apply, mul_inv_cancel_left₀ hx0] using h

private theorem rrSpace_neg_eq_bot [IsCurveFunctionField k F] (hI : memRRSpaceIff) (hDataZ : orderFiniteSupport) (hD : principalDegreeZero)
    {B : Divisor2 k F} (hB : 0 < B.indexWeight) : riemannRochSpace2 k (-B) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  by_contra h0
  rw [hI k F] at hf
  have hle : ∀ P : Place5 k F, B P ≤ principalDivisor k f P := by
    intro P
    rw [principal_divisor_apply2 hDataZ h0]
    have h := (P.upperTail_iff_of_ne_zero h0).mp (hf P)
    simp only [Finsupp.coe_neg, Pi.neg_apply, neg_neg] at h
    exact h
  have hnn : 0 ≤ (principalDivisor k f - B).indexWeight := by
    unfold Divisor2.indexWeight
    rw [Finsupp.sum]
    exact Finset.sum_nonneg fun P _ => by
      simp only [Finsupp.coe_sub, Pi.sub_apply]
      linarith [hle P]
  rw [Divisor2.degree_sub, hD k F f h0] at hnn
  omega

theorem duality_statement_proof : WeilDifferentialsStep := by
  intro hBase _ _ hI hD hDataZ hM _ _ _ k F _ _ _ _ lam mu E E' hLamZero hMuBound hNonzero
  by_cases hMuZero2 : ∀ α ∈ repartitionSpace k F, mu α = 0
  · refine ⟨0, fun α hα => ?_⟩
    have h0 : (fun P : Place5 k F => (0 : F) * α P) = 0 := by funext P; simp
    rw [hMuZero2 α hα, h0, map_zero]
  push Not at hMuZero2
  have hP : Nonempty (Place5 k F) := by
    by_contra h
    rw [not_nonempty_iff] at h
    obtain ⟨α, _, hα0⟩ := hNonzero
    apply hα0
    have h0 : α = 0 := funext fun P => (IsEmpty.false P).elim
    rw [h0, map_zero]
  obtain ⟨γ, hγ⟩ := hBase k F
  set n : ℕ := (3 * γ - E.indexWeight - E'.indexWeight).toNat + 1 with hn
  have hn' : 3 * γ - E.indexWeight - E'.indexWeight ≤ ((3 * γ - E.indexWeight - E'.indexWeight).toNat : ℤ) := Int.self_le_toNat _
  set B : Divisor2 k F := Finsupp.single (Classical.arbitrary (Place5 k F)) (n : ℤ) with hBDef
  have hIndexWeight : B.indexWeight = n := by
    unfold Divisor2.indexWeight
    rw [hBDef, Finsupp.sum_single_index rfl]
  have hNegStageBot : riemannRochSpace2 k (-B) = ⊥ := rrSpace_neg_eq_bot hI hDataZ hD (by rw [hIndexWeight]; omega)
  have : FiniteDimensional k (closureRing k (-B)) := (hγ (-B)).1
  have hd : (Module.finrank k (Module.Dual k (closureRing k (-B))) : ℤ) = n + γ - 1 := by
    rw [Subspace.dual_finrank_eq]
    have h := (hγ (-B)).2
    rw [hNegStageBot, finrank_bot, Divisor2.degree_neg2, hIndexWeight] at h
    unfold cohomologyDim at h
    push_cast at h
    omega
  have h1 : E.indexWeight + n + 1 - γ ≤ (Module.finrank k (riemannRochSpace2 k (E + B)) : ℤ) := by
    have h := (hγ (E + B)).2
    rw [Divisor2.degree_add3, hIndexWeight] at h
    have : (0 : ℤ) ≤ cohomologyDim k (E + B) := Int.natCast_nonneg _
    omega
  have h2 : E'.indexWeight + n + 1 - γ ≤ (Module.finrank k (riemannRochSpace2 k (E' + B)) : ℤ) := by
    have h := (hγ (E' + B)).2
    rw [Divisor2.degree_add3, hIndexWeight] at h
    have : (0 : ℤ) ≤ cohomologyDim k (E' + B) := Int.natCast_nonneg _
    omega
  have hi1 := pairing_injective hI hM hDataZ lam E B hLamZero hNonzero
  have hRangeAux := pairing_injective hI hM hDataZ mu E' B hMuBound hMuZero2
  set s := LinearMap.range (sectionToQuotientDual hI hM lam E B hLamZero)
  set t := LinearMap.range (sectionToQuotientDual hI hM mu E' B hMuBound)
  have hs : Module.finrank k s = Module.finrank k (riemannRochSpace2 k (E + B)) :=
    LinearMap.finrank_range_of_inj hi1
  have ht : Module.finrank k t = Module.finrank k (riemannRochSpace2 k (E' + B)) :=
    LinearMap.finrank_range_of_inj hRangeAux
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq s t
  have hsup : Module.finrank k ↥(s ⊔ t) ≤ Module.finrank k (Module.Dual k (closureRing k (-B))) :=
    Submodule.finrank_le _
  have hinf : s ⊓ t ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hsum
    have hsum' : (Module.finrank k ↥(s ⊔ t) : ℤ) =
        Module.finrank k (riemannRochSpace2 k (E + B)) + Module.finrank k (riemannRochSpace2 k (E' + B)) := by
      rw [← hs, ← ht]
      exact_mod_cast hsum
    have hFinrankLe : (Module.finrank k ↥(s ⊔ t) : ℤ) ≤ Module.finrank k (Module.Dual k (closureRing k (-B))) :=
      by exact_mod_cast hsup
    omega
  obtain ⟨v, hvMem, hvNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ := Submodule.mem_inf.mp hvMem
  have hx2Ne : (x₂ : F) ≠ 0 := by
    intro h
    have : x₂ = 0 := Subtype.ext h
    rw [this, map_zero] at hx₂
    exact hvNe hx₂.symm
  refine ⟨x₁ / x₂, fun α hα => ?_⟩
  have hβ : mulAdele (x₂ : F)⁻¹ α ∈ repartitionSpace k F := mulAdele_mem_adeles hM hDataZ _ hα
  have h := LinearMap.congr_fun (hx₁.trans hx₂.symm) (Submodule.Quotient.mk ⟨_, hβ⟩)
  rw [pairing_apply, pairing_apply] at h
  have e1 : mulAdele (x₂ : F) (mulAdele (x₂ : F)⁻¹ α) = α := by
    funext P
    simp [mulAdele_apply, mul_inv_cancel_left₀ hx2Ne]
  have e2 : mulAdele (x₁ : F) (mulAdele (x₂ : F)⁻¹ α) = fun P => (x₁ : F) / x₂ * α P := by
    funext P
    simp only [mulAdele_apply]
    rw [div_eq_mul_inv, mul_assoc]
  rw [e1, e2] at h
  exact h.symm

end ArithmeticCore.ValuedFunctionFields
