/- Reading edition
Studies intertwiners between pairs of rational representation data, showing they form a
submodule, compose and invert, induce an equivalence relation, and are characterized
through local p-adic conjugations and centralizer commutation.
-/

import P.PureShimura.U.UniformBoundStatementsForRepresentations

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion
open Matrix BinaryPolynomial2 Polynomial
open Siegel2 (MatrixFamily CoordinateFamily SymplecticIndex hcLe2 extendModuli siegelProof)
variable {D : Datum2} {g : ℕ} {y : Vec2 D.n ℝ} {U : RationalSubspace D.n} {ρ : Vec2 D.n ℚ →ₗ[ℚ] MatrixFamily g ℚ} {τ : CoordinateFamily g} {i : MatrixFamily g ℚ}
  {c c₁ c₂ c₃ : HasBoundedDuplicationModel y U ρ i}

theorem exists_fin_injection_of_bounded {Y : Type} {b : ℕ} {S : Y → Prop} (h : ApproximableFamily b S) :
    ∃ f : Y → Fin (b + 1), ∀ x y, S x → S y → f x = f y → x = y := by
  obtain ⟨F, a, e⟩ := h
  obtain ⟨f, -, k⟩ := F.finite_toSet.exists_injOn_of_encard_le (t := (Set.univ : Set (Fin (b + 1)))) (by
    simp only [Set.encard_coe_eq_coe_finsetCard, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact_mod_cast a.trans b.le_succ)
  exact ⟨f, fun x y p q => k (e x p) (e y q)⟩
theorem rep {X C : Type} {E R : X → X → Prop} (e : Equivalence E)
    (h : ∀ o, ∃ f : X → C, ∀ x y, E o x → E o y → f x = f y → R x y) : ∃ f : X → C, ∀ x y, f x = f y → E x y → R x y := by
  choose F h using h
  refine ⟨fun x => F (Quotient.mk ⟨E, e⟩ x).out x, fun x y p q => h _ x y (Quotient.mk_out (s := ⟨E, e⟩) x)
    (e.trans (Quotient.mk_out (s := ⟨E, e⟩) x) q) (p.trans ?_)⟩
  rw [Quotient.sound (s := ⟨E, e⟩) q]
theorem conj_semiconj_iff {M : Type} [Monoid M] (u v : Mˣ) (n a b : M) :
    v.1 * n * u⁻¹.1 * (u.1 * a * u⁻¹.1) = v.1 * b * v⁻¹.1 * (v.1 * n * u⁻¹.1) ↔ n * a = b * n := by
  simp only [mul_assoc, Units.inv_mul_cancel_left, Units.mul_right_inj]
  simp only [← mul_assoc, Units.mul_left_inj]
theorem adjoin_mem_comm_centralizer_mem {a b : MatrixFamily g ℚ} (p : a ∈ adjoinGenerators U ρ i) (q : b ∈ centralizerAlgebra U ρ i) : a * b = b * a := commute_of_mem_adjoin p q
theorem UniformResiduesBelowDepth.hBIndepPair (h : UniformResiduesBelowDepth y U ρ τ i) : i ∈ centralizerAlgebra U ρ i := Set.forall_mem_insert.2 ⟨rfl, Set.forall_mem_image.2 fun x m =>
  (h.im.2.2 x m).symm⟩

section
variable {K : Type} [Field K] [CharZero K] {φ ψ : MatrixFamily g K}
theorem intertwines_iff_on_span {ρ₁ ρ₂ : Vec2 D.n ℚ →ₗ[ℚ] MatrixFamily g ℚ} : (∀ x ∈ U, φ * auxWidth K (ρ₁ x) = auxWidth K (ρ₂ x) * φ) ↔
    ∀ x ∈ scalarExtensionSpan U K, φ * guardedPhi ρ₁ K x = guardedPhi ρ₂ K x * φ :=
  ⟨fun h => LinearMap.eqOn_span (f := LinearMap.mulLeft K φ ∘ₗ guardedPhi ρ₁ K) (g := LinearMap.mulRight K φ ∘ₗ guardedPhi ρ₂ K)
    (Set.forall_mem_image.2 fun x m => show φ * _ = _ * φ by rw [linearExtension_ratCast, linearExtension_ratCast]; exact h x m), fun h x m => by
      have := h _ (Submodule.subset_span ⟨x, m, rfl⟩)
      rwa [linearExtension_ratCast, linearExtension_ratCast] at this⟩
theorem map_mem_of_generators_mem {S : Submodule K (MatrixFamily g K)} (h : ∀ x ∈ U, auxWidth K (ρ x) ∈ S) : ∀ x ∈ scalarExtensionSpan U K, guardedPhi ρ K x ∈ S :=
  (Submodule.span_le (p := S.comap (guardedPhi ρ K))).2 (Set.image_subset_iff.2 fun x m => (congrArg (· ∈ S) (linearExtension_ratCast ρ K x)).mpr (h x m))
theorem IsIntertwiner2.mul (p : IsIntertwiner2 c₂ c₃ ψ) (q : IsIntertwiner2 c₁ c₂ φ) : IsIntertwiner2 c₁ c₃ (ψ * φ) :=
  ⟨fun x m => SemiconjBy.mul_left (p.1 x m) (q.1 x m), fun x m => SemiconjBy.mul_left (p.2 x m) (q.2 x m)⟩
theorem IsIntertwiner2.inv2 {u : (MatrixFamily g K)ˣ} (p : IsIntertwiner2 c₁ c₂ u.1) : IsIntertwiner2 c₂ c₁ u⁻¹.1 :=
  ⟨fun x m => SemiconjBy.units_inv_symm_left (p.1 x m), fun x m => SemiconjBy.units_inv_symm_left (p.2 x m)⟩
variable (c₁ c₂ K) in
def intertwinerSubmodule : Submodule K (MatrixFamily g K) where
  carrier := {φ | IsIntertwiner2 c₁ c₂ φ}
  add_mem' p q := ⟨fun x m => SemiconjBy.add_left (p.1 x m) (q.1 x m), fun x m => SemiconjBy.add_left (p.2 x m) (q.2 x m)⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' t _ p := ⟨fun x m => SemiconjBy.smul_left (p.1 x m) t, fun x m => SemiconjBy.smul_left (p.2 x m) t⟩
variable (K) in
theorem IsIntertwiner2.auxWidth {φ : MatrixFamily g ℚ} (p : IsIntertwiner2 c₁ c₂ φ) : IsIntertwiner2 c₁ c₂ (auxWidth K φ) :=
  ⟨fun x m => SemiconjBy.map (p.1 x m) (HasPermutationExpansion.auxWidth K), fun x m => SemiconjBy.map (p.2 x m) (HasPermutationExpansion.auxWidth K)⟩
theorem IsIntertwiner2.toFamily2 (p : IsIntertwiner2 c₁ c₂ φ) : φ ∈ Submodule.span K (HasPermutationExpansion.auxWidth K '' (intertwinerSubmodule c₁ c₂ ℚ)) := mem_span_cast_iff.2 fun f =>
  ⟨fun x m => (map_mul_cast2 f _ φ).symm.trans ((congrArg (·.map f) (p.1 x m)).trans (map_cast_mul f _ φ)),
    fun x m => (map_mul_cast2 f _ φ).symm.trans ((congrArg (·.map f) (p.2 x m)).trans (map_cast_mul f _ φ))⟩
theorem SemisimpleAdjointConditions.mem_hom_iff_intertwines (z : SemisimpleAdjointConditions U ρ τ i) : φ ∈ scalarExtension K (adjoinGenerators U ρ i) ↔ ∀ b ∈ centralizerAlgebra U ρ i, φ * auxWidth K b = auxWidth K b * φ :=
  ⟨fun h b m => commute_of_mem_adjoin h (Set.forall_mem_image.2 fun _ p => by rw [← map_mul, adjoin_mem_comm_centralizer_mem p m, map_mul]),
    fun h => let ⟨_, _, d⟩ := z.dA; d.mem_baseChange_of_double_centralizer fun b m => h b fun _ p => m _ (Algebra.subset_adjoin p)⟩
theorem SemisimpleAdjointConditions.commute_of_center_conditions (z : SemisimpleAdjointConditions U ρ τ i) (h : i ∈ centralizerAlgebra U ρ i) : φ ∈ subalgebraCenter (scalarExtension K (adjoinGenerators U ρ i)) ↔
    (∀ x ∈ scalarExtensionSpan U K, φ * guardedPhi ρ K x = guardedPhi ρ K x * φ) ∧ ∀ b ∈ centralizerAlgebra U ρ i, φ * auxWidth K b = auxWidth K b * φ :=
  ⟨fun p => ⟨intertwines_iff_on_span.1 fun x m => (p.2 _ (Algebra.subset_adjoin ⟨_, Algebra.subset_adjoin (.inr ⟨x, m, rfl⟩), rfl⟩)).symm,
    z.mem_hom_iff_intertwines.1 p.1⟩, fun p => ⟨z.mem_hom_iff_intertwines.2 p.2, fun _ m => commute_of_mem_adjoin m (Set.forall_mem_image.2 fun _ q => (ratCast_mem_of_mem_adjoin
      (A := Subalgebra.centralizer K {φ}) (Set.forall_mem_insert.2 ⟨Set.forall_mem_singleton.2 (p.2 i h),
        Set.forall_mem_image.2 fun x m => Set.forall_mem_singleton.2 (intertwines_iff_on_span.2 p.1 x m)⟩) q φ rfl).symm)⟩⟩
end
theorem isEquivalence_unit_intertwining : Equivalence fun c₁ c₂ : HasBoundedDuplicationModel y U ρ i => ∃ φ : (MatrixFamily g ℚ)ˣ, IsIntertwiner2 c₁ c₂ φ.1 :=
  ⟨fun _ => ⟨1, by simp [IsIntertwiner2]⟩, fun ⟨_, p⟩ => ⟨_, p.inv2⟩, fun ⟨u, p⟩ ⟨v, q⟩ => ⟨v * u, q.mul p⟩⟩
theorem IsIntertwiner2.degree4 (z : SemisimpleAdjointConditions U ρ τ i) {φ : MatrixFamily g ℚ} (p : IsIntertwiner2 c₁ c₂ φ) : IsIntertwiner2 c₂ c₁ (degree4 φ) :=
  ⟨fun x m => neg_inj.1 ((mul_neg _ _).symm.trans ((adjoint_intertwine (p.1 x m) (isInfSymplectic_iff_adjoint_eq_neg.1 (c₁.re.2.2.2.1 x m).1)
    (isInfSymplectic_iff_adjoint_eq_neg.1 (c₂.re.2.2.2.1 x m).1)).trans (neg_mul _ _))), fun b m => symplecticAdjoint_involutive b ▸ adjoint_intertwine (p.2 _ (z.hCommute27 b m).2)
      (c₁.en _ (z.hCommute27 b m).2).2 (c₂.en _ (z.hCommute27 b m).2).2⟩

section
variable {l : ℕ} [Fact l.Prime] {n : MatrixFamily g ℚ_[l]}
theorem HasBoundedDuplicationModel.complexify_conj_eq_local_conj (c : HasBoundedDuplicationModel y U ρ i) {b} (m : b ∈ centralizerAlgebra U ρ i) : auxWidth ℚ_[l] (c.γ.1 * b * c.γ⁻¹.1) = (c.V l).1 * auxWidth _ b * (c.V l)⁻¹.1 :=
  Units.eq_mul_inv_iff_mul_eq _ |>.2 (c.vb l b m).symm
theorem HasBoundedDuplicationModel.localRep_eq_conj_twisted (c : HasBoundedDuplicationModel y U ρ i) {x} (m : x ∈ scalarExtensionSpan U ℚ_[l]) :
    guardedPhi c.ρ' _ x = (c.V l).1 * guardedPhi ρ _ ((c.w l)⁻¹.1 *ᵥ x) * (c.V l)⁻¹.1 := by
  rw [(c.exists_valuation_lt_one l _ (c.exists_valuation_lt_one l x m).1.2).2, mulVec_mulVec, Units.mul_inv, one_mulVec, Units.mul_inv_cancel_right]
theorem intertwines_local_conj_iff : IsIntertwiner2 c₁ c₂ ((c₂.V l).1 * n * (c₁.V l)⁻¹.1) ↔ (∀ x ∈ scalarExtensionSpan U ℚ_[l], n * guardedPhi ρ _ ((c₁.w l)⁻¹.1 *ᵥ x) =
    guardedPhi ρ _ ((c₂.w l)⁻¹.1 *ᵥ x) * n) ∧ ∀ b ∈ centralizerAlgebra U ρ i, n * auxWidth _ b = auxWidth _ b * n :=
  and_congr (intertwines_iff_on_span.trans (forall₂_congr fun x m => by rw [c₁.localRep_eq_conj_twisted m, c₂.localRep_eq_conj_twisted m, conj_semiconj_iff]))
    (forall₂_congr fun b m => by rw [c₁.complexify_conj_eq_local_conj m, c₂.complexify_conj_eq_local_conj m, conj_semiconj_iff])
theorem mem_center_adjoin_iff (z : SemisimpleAdjointConditions U ρ τ i) (h : i ∈ centralizerAlgebra U ρ i) : IsIntertwiner2 c c ((c.V l).1 * n * (c.V l)⁻¹.1) ↔ n ∈ subalgebraCenter (scalarExtension ℚ_[l] (adjoinGenerators U ρ i)) :=
  (intertwines_local_conj_iff.trans (and_congr_left' ⟨fun p x m => by
    simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec] using p _ (c.exists_valuation_lt_one l x m).1.1, fun p x m => p _ (c.exists_valuation_lt_one l x m).1.2⟩)).trans
      (z.commute_of_center_conditions h).symm
theorem HasBoundedDuplicationModel.conj_mem_scalarExtension (z : SemisimpleAdjointConditions U ρ τ i) (c : HasBoundedDuplicationModel y U ρ i) : auxWidth ℚ_[l] c.γ⁻¹.1 * (c.V l).1 ∈ scalarExtension _ (adjoinGenerators U ρ i) ∧
    (c.V l)⁻¹.1 * auxWidth ℚ_[l] c.γ.1 ∈ scalarExtension _ (adjoinGenerators U ρ i) :=
  ⟨z.mem_hom_iff_intertwines.2 fun b m => by simp only [mul_assoc, c.vb l b m]; simp only [← mul_assoc, ← map_mul, Units.inv_mul, one_mul],
    z.mem_hom_iff_intertwines.2 fun b m => by
      rw [mul_assoc, ← map_mul, ← c.γ.inv_mul_cancel_right (c.γ.1 * b), map_mul, c.complexify_conj_eq_local_conj m]
      simp only [← mul_assoc, Units.inv_mul, one_mul]⟩
end
theorem HasBoundedDuplicationModel.stabilizer_proj_eq_of_cond_indep (c : HasBoundedDuplicationModel y U ρ i) {b} (m : b ∈ centralizerAlgebra U ρ i) :
    ∀ x ∈ U, c.γ.1 * b * c.γ⁻¹.1 * c.ρ' x = c.ρ' x * (c.γ.1 * b * c.γ⁻¹.1) := fun x p => ratVecEmbed_injective (K := ℚ_[2]) (by
  rw [map_mul, map_mul _ (c.ρ' x)]
  refine intertwines_iff_on_span.2 (fun x p => ?_) x p
  rw [c.complexify_conj_eq_local_conj m, c.localRep_eq_conj_twisted p, conj_semiconj_iff]
  exact intertwines_iff_on_span.1 (fun x p => by rw [← map_mul, ← m _ (.inr ⟨x, p, rfl⟩), map_mul]) _ (c.exists_valuation_lt_one 2 x p).1.2)
theorem IsIntertwiner2.commute_of_center_conditions (z : SemisimpleAdjointConditions U ρ τ i) (h : i ∈ centralizerAlgebra U ρ i) {K : Type} [Field K] [CharZero K] {d j : MatrixFamily g K} (p : IsIntertwiner2 c c d)
    (q : ∀ b ∈ centralizerAlgebra U ρ i, HasPermutationExpansion.auxWidth K (c.γ.1 * b * c.γ⁻¹.1) * j = j * HasPermutationExpansion.auxWidth K (c.γ.1 * b * c.γ⁻¹.1)) : d * j = j * d := by
  refine LinearMap.eqOn_span (f := LinearMap.mulRight K j) (g := LinearMap.mulLeft K j)
    (Set.forall_mem_image.2 fun r m => ?_) p.toFamily2
  have k := (mem_center_adjoin_iff (c := c) (n := (c.V 2)⁻¹.1 * HasPermutationExpansion.auxWidth _ r * (c.V 2).1) z h).1 (by
    simpa only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] using IsIntertwiner2.auxWidth ℚ_[2] m)
  have e : HasPermutationExpansion.auxWidth _ (c.γ⁻¹.1 * r * c.γ.1) = (c.V 2)⁻¹.1 * HasPermutationExpansion.auxWidth _ r * (c.V 2).1 := by
    have := congrArg (· * ((c.V 2)⁻¹.1 * HasPermutationExpansion.auxWidth _ c.γ.1)) (k.2 _ (c.conj_mem_scalarExtension z).1)
    simpa only [mul_assoc, Units.mul_inv_cancel_left, ← map_mul, Units.inv_mul, map_one, mul_one] using this
  change HasPermutationExpansion.auxWidth K r * j = j * HasPermutationExpansion.auxWidth K r
  simpa only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] using q (c.γ⁻¹.1 * r * c.γ.1) fun a s =>
    ratVecEmbed_injective (K := ℚ_[2]) (by
      rw [map_mul, map_mul _ _ a, e]; exact k.2 _ (Algebra.subset_adjoin ⟨a, Algebra.subset_adjoin s, rfl⟩))

end PureShimura2.HasPermutationExpansion
