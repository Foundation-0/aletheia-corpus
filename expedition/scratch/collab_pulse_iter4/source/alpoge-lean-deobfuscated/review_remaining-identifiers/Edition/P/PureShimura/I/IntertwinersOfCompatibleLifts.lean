/- Reading edition
Develops intertwining matrices between compatible lifts, proving identity, composition,
inverse and scalar extension laws, and characterises the centre of the generated ℓ-adic
algebra by intertwining.
-/

import P.PureShimura.U.UniformBoundStatementsForRepresentations

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion.Intertwiners
open Matrix BinaryPolynomial2 Topology
open Siegel2 (MatrixFamily CoordinateFamily SymplecticIndex)

theorem slotDegree {R : Type} [Monoid R] {φ ψ a b c : R} (h : φ * a = b * φ) (k : ψ * b = c * ψ) : ψ * φ * a = c * (ψ * φ) := by
  rw [mul_assoc, h, ← mul_assoc, k, mul_assoc]
theorem inv_semiconj {R : Type} [Monoid R] {χ : Rˣ} {a b : R} (h : χ.1 * a = b * χ.1) : χ⁻¹.1 * b = a * χ⁻¹.1 := by
  rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, h, Units.mul_inv_cancel_right]
variable {D : Datum2} {g : ℕ} {y : Vec2 D.n ℝ} {U : RationalSubspace D.n} {ρ : Vec2 D.n ℚ →ₗ[ℚ] MatrixFamily g ℚ} {τ : CoordinateFamily g} {i : MatrixFamily g ℚ} {c₁ c₂ c₃ : HasBoundedDuplicationModel y U ρ i}
section
variable {K : Type} [Field K] [CharZero K] {φ ψ : MatrixFamily g K}
theorem intertwines_one : IsIntertwiner2 c₁ c₁ (1 : MatrixFamily g K) := ⟨fun _ _ => by rw [one_mul, mul_one], fun _ _ => by rw [one_mul, mul_one]⟩
theorem intertwines_comp (h : IsIntertwiner2 c₁ c₂ φ) (k : IsIntertwiner2 c₂ c₃ ψ) : IsIntertwiner2 c₁ c₃ (ψ * φ) :=
  ⟨fun x m => slotDegree (h.1 x m) (k.1 x m), fun b m => slotDegree (h.2 b m) (k.2 b m)⟩
theorem intertwines_inv {χ : (MatrixFamily g K)ˣ} (h : IsIntertwiner2 c₁ c₂ χ.1) : IsIntertwiner2 c₂ c₁ χ⁻¹.1 := ⟨fun x m => inv_semiconj (h.1 x m), fun b m => inv_semiconj (h.2 b m)⟩
theorem intertwines_cast {φ : MatrixFamily g ℚ} (h : IsIntertwiner2 c₁ c₂ φ) : IsIntertwiner2 c₁ c₂ (auxWidth K φ) :=
  ⟨fun x m => (map_mul _ _ _).symm.trans ((congrArg (auxWidth K) (h.1 x m)).trans (map_mul _ _ _)),
    fun x m => (map_mul _ _ _).symm.trans ((congrArg (auxWidth K) (h.2 x m)).trans (map_mul _ _ _))⟩
theorem intertwines_map_linear (h : IsIntertwiner2 c₁ c₂ φ) (f : K →ₗ[ℚ] ℚ) : IsIntertwiner2 c₁ c₂ (φ.map f) :=
  ⟨fun x m => (map_mul_cast2 f _ φ).symm.trans ((congrArg (·.map f) (h.1 x m)).trans (map_cast_mul f _ φ)),
    fun x m => (map_mul_cast2 f _ φ).symm.trans ((congrArg (·.map f) (h.2 x m)).trans (map_cast_mul f _ φ))⟩
theorem intertwines_extended_rep (h : IsIntertwiner2 c₁ c₂ φ) {x} (m : x ∈ scalarExtensionSpan U K) : φ * guardedPhi c₁.ρ' K x = guardedPhi c₂.ρ' K x * φ := by
  induction m using Submodule.span_induction with
  | mem _ m => obtain ⟨x, m, rfl⟩ := m; rw [linearExtension_ratCast, linearExtension_ratCast]; exact h.1 x m
  | zero => simp
  | add _ _ _ _ a b => rw [map_add, map_add, mul_add, add_mul, a, b]
  | smul c _ _ a => rw [map_smul, map_smul, mul_smul_comm, smul_mul_assoc, a]
theorem consequence_of_common_and_shared {T φ : MatrixFamily g ℚ} (h : IsTraceRepresentative c₁ c₂ T φ) (k : IsIntertwiner2 c₂ c₁ ψ) : (ψ * auxWidth K φ).trace = (ψ * auxWidth K T).trace := eq_of_rat_functionals_eq2 fun f => by
  have t : ∀ M : MatrixFamily g K, f M.trace = (M.map f).trace := fun M => map_sum f _ _
  rw [t, t, map_mul_cast2, map_mul_cast2, h.2 _ (intertwines_map_linear k f)]
theorem map_mem_scalarExtension {x} (m : x ∈ scalarExtensionSpan U K) : guardedPhi ρ K x ∈ scalarExtension K (adjoinGenerators U ρ i) :=
  (Submodule.span_le (p := (scalarExtension K (adjoinGenerators U ρ i)).toSubmodule.comap (guardedPhi ρ K))).2 (by
    rintro _ ⟨x, m, rfl⟩
    exact Algebra.subset_adjoin ⟨_, Algebra.subset_adjoin (.inr ⟨x, m, rfl⟩), (linearExtension_ratCast ρ K x).symm⟩) m
theorem cast_mem_center_adjoin {A : Subalgebra ℚ (MatrixFamily g ℚ)} {a} (h : a ∈ subalgebraCenter A) : auxWidth K a ∈ subalgebraCenter (scalarExtension K A) := ⟨Algebra.subset_adjoin ⟨a, h.1, rfl⟩,
  fun _ m => commute_of_mem_adjoin m (by rintro _ ⟨b, m, rfl⟩; rw [← map_mul, h.2 b m, map_mul])⟩
theorem map_mem_center_of_adjoin {A : Subalgebra ℚ (MatrixFamily g ℚ)} (h : φ ∈ subalgebraCenter (scalarExtension K A)) (f : K →ₗ[ℚ] ℚ) : φ.map f ∈ subalgebraCenter A :=
  ⟨mem_span_cast_iff.1 ((baseChange_toSubmodule_eq_span A).le h.1) f, fun a m => by rw [← map_cast_mul, h.2 _ (Algebra.subset_adjoin ⟨a, m, rfl⟩), map_mul_cast2]⟩
end
variable {l m : ℕ} [Fact l.Prime] {n n' χ : MatrixFamily g ℚ_[l]}
variable (c₁ c₂ n) in
def stepBound : Prop := (∀ b ∈ centralizerAlgebra U ρ i, n * auxWidth _ b = auxWidth _ b * n) ∧
  ∀ x ∈ scalarExtensionSpan U ℚ_[l], n * guardedPhi ρ _ ((c₁.w l)⁻¹.1 *ᵥ x) = guardedPhi ρ _ ((c₂.w l)⁻¹.1 *ᵥ x) * n
theorem exists_valuation_lt_one (c : HasBoundedDuplicationModel y U ρ i) {x} (h : x ∈ scalarExtensionSpan U ℚ_[l]) : (c.V l).1 * guardedPhi ρ _ ((c.w l)⁻¹.1 *ᵥ x) = guardedPhi c.ρ' _ x * (c.V l).1 := by
  rw [(c.exists_valuation_lt_one l _ (c.exists_valuation_lt_one l x h).1.2).2, mulVec_mulVec, Units.mul_inv, one_mulVec]
theorem down2 (h : IsIntertwiner2 c₁ c₂ χ) : stepBound c₁ c₂ ((c₂.V l)⁻¹.1 * (χ * (c₁.V l).1)) :=
  ⟨fun b m => slotDegree (slotDegree (c₁.vb l b m) (h.2 b m)) (inv_semiconj (c₂.vb l b m)), fun _ m => slotDegree (slotDegree (exists_valuation_lt_one c₁ m) (intertwines_extended_rep h m)) (inv_semiconj (exists_valuation_lt_one c₂ m))⟩
theorem up (h : stepBound c₁ c₂ n) : IsIntertwiner2 c₁ c₂ ((c₂.V l).1 * (n * (c₁.V l)⁻¹.1)) := ⟨fun x m => by
  have m' : (fun j => (x j : ℚ_[l])) ∈ scalarExtensionSpan U ℚ_[l] := Submodule.subset_span ⟨x, m, rfl⟩
  have := slotDegree (slotDegree (inv_semiconj (exists_valuation_lt_one c₁ m')) (h.2 _ m')) (exists_valuation_lt_one c₂ m')
  rwa [linearExtension_ratCast, linearExtension_ratCast] at this, fun b m => slotDegree (slotDegree (inv_semiconj (c₁.vb l b m)) (h.1 b m)) (c₂.vb l b m)⟩
theorem stepBound.guardedPhi (h : stepBound c₁ c₂ n) {x} (m : x ∈ scalarExtensionSpan U ℚ_[l]) : n * guardedPhi ρ _ x = guardedPhi ρ _ ((c₂.w l)⁻¹.1 *ᵥ (c₁.w l).1 *ᵥ x) * n := by
  rw [← h.2 _ (c₁.exists_valuation_lt_one l x m).1.1, mulVec_mulVec, Units.inv_mul, one_mulVec]
variable (u : UniformResiduesBelowDepth y U ρ τ i) (z : SemisimpleAdjointConditions U ρ τ i) (m0 : 0 < m)
include u
theorem hBIndepPair : i ∈ centralizerAlgebra U ρ i := by
  rintro _ (rfl | ⟨x, m, rfl⟩)
  exacts [rfl, (u.im.2.2 x m).symm]
theorem conj_mem_integralGenerators (h : stepBound c₁ c₂ n) (e : n * n' = 1) : ∀ a ∈ integralGeneratorsAt U ρ i m l, n * a * n' ∈ integralGeneratorsAt U ρ i m l := by
  rintro _ (rfl | ⟨x, ⟨a, b⟩, rfl⟩)
  · exact .inl (by rw [h.1 i (hBIndepPair u), mul_assoc, e, mul_one])
  exact .inr ⟨_, ⟨(c₂.exists_valuation_lt_one l _ (c₁.exists_valuation_lt_one l x a).1.1).1.2, mulVec_mem_subring (c₂.int l).2.2 (mulVec_mem_subring (c₁.int l).2.1 b)⟩, by
    simp only [mul_smul_comm, smul_mul_assoc, h.guardedPhi a, mul_assoc, e, mul_one]⟩
include z m0
omit u in
theorem mem_hom_iff_intertwines (h : stepBound c₁ c₂ n) : n ∈ Algebra.adjoin ℚ_[l] (integralGeneratorsAt U ρ i m l) := let ⟨_, _, d⟩ := z.dA
  (z.conj_mem_integralGenerators m l m0).ge (d.mem_baseChange_of_double_centralizer fun b c => h.1 b fun a k => c a (Algebra.subset_adjoin k))
theorem digitIndex {χ : (MatrixFamily g ℚ_[l])ˣ} (h : IsIntertwiner2 c₁ c₂ χ.1) : IsNormalizingPair (integralGeneratorsAt U ρ i m l) ((c₂.V l)⁻¹ * (χ * c₁.V l)).1 ((c₁.V l)⁻¹ * (χ⁻¹ * c₂.V l)).1 :=
  have e : ((c₂.V l)⁻¹ * (χ * c₁.V l)).1 * ((c₁.V l)⁻¹ * (χ⁻¹ * c₂.V l)).1 = 1 := by
    rw [← Units.val_mul, Units.val_eq_one]; group
  ⟨mem_hom_iff_intertwines z m0 (down2 h), mem_hom_iff_intertwines z m0 (down2 (intertwines_inv h)), e, fun a k => ⟨conj_mem_integralGenerators u (down2 h) e a k, conj_mem_integralGenerators u (down2 (intertwines_inv h)) (mul_eq_one_comm.1 e) a k⟩⟩
theorem mem_center_adjoin_iff : n ∈ subalgebraCenter (Algebra.adjoin ℚ_[l] (integralGeneratorsAt U ρ i m l)) ↔ stepBound c₁ c₁ n := by
  refine ⟨fun h => ?_, fun h => ⟨mem_hom_iff_intertwines z m0 h, fun a k => commute_of_mem_adjoin k ?_⟩⟩
  · rw [z.conj_mem_integralGenerators m l m0] at h
    exact ⟨fun b k => commute_of_mem_adjoin h.1 (by rintro _ ⟨a, m, rfl⟩; rw [← map_mul, commute_of_mem_adjoin m k, map_mul]),
      fun x k => (h.2 _ (map_mem_scalarExtension (c₁.exists_valuation_lt_one l x k).1.2)).symm⟩
  rintro _ (rfl | ⟨x, ⟨a, -⟩, rfl⟩)
  · exact (h.1 i (hBIndepPair u)).symm
  rw [mul_smul_comm, smul_mul_assoc, h.guardedPhi a, mulVec_mulVec, Units.inv_mul, one_mulVec]

omit u z m0 in
theorem expansion_bound (hControl5 : uniformImpliesSemisimpleData) (exists_poly_derivation_extends : FrobeniusLiftStatement2) (sum_product_of_injective_placement : CoordinateDenominatorBound) : UniformStatement := fun D g => ⟨Fintype.card (Fin (Fintype.card (SymplecticIndex g)) → Fin (Fintype.card (SymplecticIndex g) + 1)) +
    Fintype.card (SymplecticIndex g), fun y U ρ τ i m M G l _ hLevel => by
  have u := G.un
  have z := (hControl5 D g).choose_spec y U ρ τ i u
  have e := z.conj_mem_integralGenerators m l G.pos
  obtain ⟨Λ, _, ε, I⟩ := exists_central_idempotent_decomposition (Algebra.adjoin ℚ_[l] (integralGeneratorsAt U ρ i m l))
  have L : SameWeightHeightLe (integralGeneratorsAt U ρ i m l) ε := ⟨I, let ⟨_, _, d⟩ := z.dA; e ▸ ⟨_, _, d.quarterMin⟩, 0, fun o k =>
    scaledIntegral_zero_iff.2 ((Submonoid.closure_le (S := (padicIntMatrices l).toSubmonoid)).2 (G.int l) k)⟩
  refine ⟨?_, fun r hrProp c₁ c₂ T φ ⟨χ, a, b, b'⟩ hChar pr => ?_⟩
  · obtain ⟨f, hf⟩ := L.weightLevelSet
    let S : Setoid (HasBoundedDuplicationModel y U ρ i) := ⟨fun c c' => ∃ χ : (MatrixFamily g ℚ_[l])ˣ, IsIntertwiner2 c c' χ.1, fun _ => ⟨1, intertwines_one⟩, fun ⟨_, h⟩ => ⟨_, intertwines_inv h⟩,
      fun ⟨a, h⟩ ⟨b, k⟩ => ⟨b * a, intertwines_comp h k⟩⟩
    choose χ hχ using fun c => Quotient.mk_out (s := S) c
    refine ⟨fun c => (Fintype.equivFin _ (f ((c.V l)⁻¹ * (χ c * (Quotient.mk S c).out.V l)).1)).castAdd _, fun c₁ c₂ h ⟨φ, k⟩ => ?_⟩
    have h₁ := hχ c₁
    replace h := (Fintype.equivFin _).injective (Fin.castAdd_injective _ _ h)
    rw [Quotient.sound (s := S) ⟨Units.map (auxWidth ℚ_[l]).toMonoidHom φ, intertwines_cast k⟩] at h₁ h
    obtain ⟨a, haProp, k', e₁, k₁, k₂⟩ := hf _ _ _ _ (digitIndex u z G.pos (hχ c₂)) (digitIndex u z G.pos h₁) h.symm
    refine ⟨c₂.V l * (⟨_, k', e₁, mul_eq_one_comm.1 e₁⟩ * (c₁.V l)⁻¹), ?_, mul_mem (c₂.int l).1.1 (mul_mem (G.isGood l hLevel k₁) (c₁.int l).1.2),
      mul_mem (mul_mem (c₁.int l).1.1 (G.isGood l hLevel k₂)) (c₂.int l).1.2⟩
    convert intertwines_comp (intertwines_comp (intertwines_inv h₁) (hχ c₂)) (up ((mem_center_adjoin_iff (c₁ := c₂) u z G.pos).1 haProp)) using 1
    simp only [Units.val_mul, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
  have hMemIff := (mem_center_adjoin_iff u z G.pos).2 (down2 (intertwines_comp (intertwines_cast pr.1) (intertwines_inv a)))
  obtain ⟨s, t, e₂, h⟩ : ∃ s t : ℕ, r = l ^ s * t ∧ (s = 1 ∨ ¬ l ∣ r) := (em (l ∣ r)).elim (fun ⟨t, e⟩ => ⟨1, t, by rw [e, pow_one], .inl rfl⟩)
    fun h => ⟨0, r, by rw [pow_zero, one_mul], .inr h⟩
  have := L.dualValuation (G.isGood l hLevel) hMemIff (fun v mv hvProp => by
    have := consequence_of_common_and_shared pr (intertwines_comp (intertwines_inv a) (up ((mem_center_adjoin_iff (c₁ := c₁) u z G.pos).1 mv)))
    rw [← mul_assoc, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, this]
    exact sum_mem fun j _ => mul_mem (mul_mem (mul_mem (c₁.int l).1.1 (mul_mem hvProp (c₁.int l).1.2)) b') (hChar.mem_hom_iff_intertwines _) j j) s (h.imp_right fun h j n => by
    generalize (c₁.V l)⁻¹.1 * _ = x at hMemIff n ⊢
    obtain ⟨P⟩ := (sum_product_of_injective_placement l).1
    have c : Continuous fun x : MatrixFamily g ℚ_[l] => (x * ε j + (1 - ε j)).det := Continuous.matrix_det (by fun_prop)
    obtain ⟨f, k⟩ := exists_rational_approx (Padic.denseRange_ratCast l) x ((IsUltrametricDist.isOpen_sphere (0 : ℚ_[l]) (norm_ne_zero_iff.2 n)).preimage c
      |>.mem_nhds (mem_sphere_zero_iff_norm.2 rfl))
    replace k := mem_sphere_zero_iff_norm.1 k
    have m₀ := map_mem_center_of_adjoin (e ▸ hMemIff) f
    have m₁ := e ▸ cast_mem_center_adjoin (K := ℚ_[l]) m₀
    have n₀ := norm_ne_zero_iff.1 (k.trans_ne (norm_ne_zero_iff.2 n))
    obtain ⟨t, w⟩ := L.exists_poly_derivation_extends (G.isGood l hLevel) P j m₁ n₀ fun a k a0 => by
      rw [show (auxWidth ℚ_[l] (x.map f)).map P.j = auxWidth ℂ (x.map f) from Matrix.ext fun _ _ => map_ratCast P.j _] at k
      refine exists_poly_derivation_extends r l a P.O ⟨_, (x.map f).charpoly_monic.ne_zero, ?_⟩ a0 (hrProp _ m₀ a k) Fact.out h ?_
      · rw [← Polynomial.eval_map_algebraMap, ← charpoly_map]
        exact mem_spectrum_iff_isRoot_charpoly.1 k
      rw [← inv_inv (l : ℂ), map_inv₀, inv_lt_one₀ (by simpa [pos_iff_ne_zero] using (Fact.out : l.Prime).ne_zero), ← not_le,
        P.O.valuation_le_one_iff, ← map_natCast P.j, ← map_inv₀, P.int, norm_inv, Padic.norm_p, inv_inv, not_le]
      exact_mod_cast (Fact.out : l.Prime).one_lt
    obtain ⟨d, -, -, -, q⟩ := cornerDegree_smul_zpow (I.pm j)
    refine ⟨t, (q t _ hMemIff.1 n).2.trans (Eq.trans (congrArg _ ?_) ((q t _ m₁.1 n₀).2.symm.trans w))⟩
    rw [Padic.norm_eq_zpow_neg_valuation n, Padic.norm_eq_zpow_neg_valuation n₀] at k
    exact (neg_injective (zpow_right_injective₀ (Nat.cast_pos.2 (Fact.out : l.Prime).pos)
      (Nat.cast_ne_one.2 (Fact.out : l.Prime).ne_one) k)).symm)
  obtain ⟨q, e₃⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left (Fintype.card (SymplecticIndex g))
    (Fintype.card (Fin (Fintype.card (SymplecticIndex g)) → Fin (Fintype.card (SymplecticIndex g) + 1))))
  convert smul_mem_integral (natCast_mem _ (q * t)) (mul_mem b (mul_mem (c₁.int l).1.1 (mul_mem this (c₁.int l).1.2))) using 1
  simp only [cast_smul5, mul_smul_comm, smul_mul_assoc, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one, smul_smul, e₃, e₂]
  congr 1
  push_cast; ring⟩

end PureShimura2.HasPermutationExpansion.Intertwiners
