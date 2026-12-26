/- Reading edition
Shows conjugation commutes with subtracting the identity and rational casting, builds the
Lie algebra spanned by conjugates of a square-zero infinitesimally symplectic element, and
cuts subalgebras by an idempotent projector.
-/

import P.MixedShimura.R.RealSpansOfRationalLieAlgebras
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.G
open Matrix Complex Siegel2 Filter Topology
open Siegel2.AnalyticUniformization (repMatrix conjAction3)
open Siegel2.uniformHeightOrSubspace (Control placeDividesInt StructuralData adjointKron adTensor toReal2 realSpan3 DomainSizeBound conjHom modularAction IsSpanQuotient IsShortProduct)
open Siegel2.uniformHeightOrSubspace.G hiding modular_uniform_below_budget exists_conj_invariant_lie_torsionMatrixCompatibility
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem conj_sub_one {R : Type} [CommRing R] {G : ℕ} (γ δ : SubFamily G) : conjAction3 R γ (repMatrix R δ - 1) = repMatrix R (γ * δ * γ⁻¹) - 1 := by
  rw [conjAction3, mul_sub, sub_mul, mul_one, castMatrix_mul_inv, castMatrix_mul7, castMatrix_mul7]
theorem cellsFromWires {R : Type} [CommRing R] {G : ℕ} {δ : SubFamily G} (h : (repMatrix R δ - 1) * (repMatrix R δ - 1) = 0) (y : MatrixFamily G R) :
    2 • ((repMatrix R δ - 1) * y - y * (repMatrix R δ - 1)) = conjAction3 R δ y - conjAction3 R δ⁻¹ y ∧ 2 • (conjAction3 R δ y - y) =
      2 • ((repMatrix R δ - 1) * y - y * (repMatrix R δ - 1)) + ((repMatrix R δ - 1) * ((repMatrix R δ - 1) * y - y * (repMatrix R δ - 1)) -
        ((repMatrix R δ - 1) * y - y * (repMatrix R δ - 1)) * (repMatrix R δ - 1)) := by
  have e : repMatrix R δ⁻¹ = 1 - (repMatrix R δ - 1) := by
    linear_combination (norm := noncomm_ring) repMatrix R δ⁻¹ * h - castMatrix_inv_mul2 (R := R) δ * (repMatrix R δ - 1 - 1)
  rw [conjAction3, conjAction3, inv_inv, e]
  exact ⟨by noncomm_ring, by linear_combination (norm := noncomm_ring) -(h * y) - y * h⟩
theorem mem_of_two_smul_mem {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {U : Submodule K V} {x : V}
    (h : 2 • x ∈ U) : x ∈ U :=
  (U.smul_mem_iff (show ((2 : ℕ) : K) ≠ 0 by norm_num)).1 (by rwa [Nat.cast_smul_eq_nsmul])
theorem rat_cast_sub_one {K : Type} [Field K] [CharZero K] {G : ℕ} (δ : SubFamily G) : cast2 K (repMatrix ℚ δ - 1) = repMatrix K δ - 1 := by
  rw [cast_sub2, cast_one6, cast_intMatrix2]

theorem exists_unipotent_conjugate_span {G : Type} [Group G] {π : Bool → G →* SubFamily g} {𝒯} (D : StructuralData π 𝒯) (R : G)
    (h1 : ∀ γ, (repMatrix ℚ (π true (γ * R * γ⁻¹)) - 1) * (repMatrix ℚ (π true (γ * R * γ⁻¹)) - 1) = 0)
    (h2 : ∀ γ, IsInfinitesimallySymplectic (repMatrix ℚ (π true (γ * R * γ⁻¹)) - 1)) : ∃ 𝒰 : Lie g, 𝒰.toSubmodule =
      Submodule.span ℚ (Set.range fun γ => repMatrix ℚ (π true (γ * R * γ⁻¹)) - 1) ∧ ∀ τ ∈ 𝒯, Siegel2.TorsionMatrixCompatibility 𝒰 (τ true) := by
  set U := Submodule.span ℚ (Set.range fun γ => repMatrix ℚ (π true (γ * R * γ⁻¹)) - 1)
  have st : ∀ γ, ∀ y ∈ U, conjAction3 ℚ (π true γ) y ∈ U := fun γ =>
    Submodule.span_le (p := U.comap (⟨⟨conjAction3 ℚ (π true γ), conj_add3 _⟩, conj_smul3 _⟩ : MatrixFamily g ℚ →ₗ[ℚ] MatrixFamily g ℚ)) |>.2 (by
      rintro _ ⟨δ, rfl⟩
      refine Submodule.subset_span ⟨γ * δ, ((conj_sub_one _ _).trans ?_).symm⟩
      simp only [map_mul, map_inv, _root_.mul_inv_rev, mul_assoc])
  let 𝒰 : Lie g := lieOfPredicate (· ∈ U) (zero_mem _) (fun _ _ => add_mem) (fun c _ => U.smul_mem c) fun a b ha hb =>
    (Submodule.span_le (p := U.comap (LinearMap.mulRight ℚ b - LinearMap.mulLeft ℚ b))).2 (by
      rintro _ ⟨δ, rfl⟩
      have := sub_mem (st (δ * R * δ⁻¹) b hb) (st (δ * R * δ⁻¹)⁻¹ b hb)
      rw [map_inv, ← (cellsFromWires (h1 δ) b).1] at this
      exact mem_of_two_smul_mem (U := U) this) ha
  refine ⟨𝒰, rfl, fun τ hτ => ⟨D.mem τ hτ _, fun A hA => ?_, fun A hA => ?_⟩⟩
  · induction hA using Submodule.span_induction with
    | mem x hx => obtain ⟨γ, rfl⟩ := hx; exact h2 γ
    | zero => exact infinitesimal_symplectic_zero
    | add x y _ _ a b => exact infinitesimal_symplectic_add a b
    | smul c x _ a => exact infSymplectic_smul c a
  · obtain ⟨Z, hOneLeZ2, hTransfer49⟩ := D.split true
    have hTauSpec := hTransfer49 (project2 𝒰) (fun γ => conjAct_realSpan_mem (st γ)) τ hτ _ (toR_mem_span hA)
    have hCommutatorZero : Z * cast2 ℝ A - cast2 ℝ A * Z = 0 := map_cast_mem_of_mem_span (LinearMap.mulLeft ℝ Z - LinearMap.mulRight ℝ Z) ⊥ (by
      rintro _ ⟨γ, rfl⟩
      have e := hOneLeZ2 (γ * R * γ⁻¹)
      have e' := castMatrix_inv_mul2 (R := ℝ) (π true (γ * R * γ⁻¹))
      change Z * cast2 ℝ _ - cast2 ℝ _ * Z = 0
      rw [rat_cast_sub_one]
      unfold conjAction3 at e
      generalize repMatrix ℝ (π true (γ * R * γ⁻¹))⁻¹ = b at *
      generalize repMatrix ℝ (π true (γ * R * γ⁻¹)) = a at *
      linear_combination (norm := noncomm_ring) a * Z * e' - e * a) A hA
    convert hTauSpec using 1
    change _ * cast2 ℝ A - cast2 ℝ A * _ = _ * cast2 ℝ A - cast2 ℝ A * _
    linear_combination (norm := noncomm_ring) hCommutatorZero

theorem exists_idempotent_cut_subalgebra (l1 : coefficientNorm2) (locUnif : LocalUniformization) (overflow_le_bucket_capacity : SpecialLieStructure) (energyBounds : SubvarietyBasicProperties) {a s : CoordinateFamily g} {𝒰 𝔥 : Lie g} {S : Set (MatrixFamily g ℚ)}
    (hS : 𝒰.toSubmodule = Submodule.span ℚ S) (sq : ∀ x ∈ S, x * x = 0) (hCompatA3 : Siegel2.TorsionMatrixCompatibility 𝒰 a) (hCompatS : Siegel2.TorsionMatrixCompatibility 𝒰 s)
    (haStep : ∀ x ∈ S, x ∈ (Siegel2.partner a).normalizer) (hSignSq : ∀ x ∈ S, x ∈ (Siegel2.partner s).normalizer) (hWitnessMem3 : hcLe2 s ∈ project2 (Siegel2.partner a))
    (ha : Siegel2.IsAdmissibleExtension 𝔥 a) (hn : 𝔥 ≤ (Siegel2.partner a).normalizer) : ∃ (ε : MatrixFamily g ℚ) (𝔨 : Lie g), IsSupportProjection 𝒰 ε ∧ 𝒰 ≤ 𝔥 ∧ 𝒰 ≤ 𝔨 ∧
      (∀ A ∈ 𝔥, A * ε = ε * A) ∧ (∀ φ : MatrixFamily g ℚ, (∀ A ∈ 𝔥, A * φ = φ * A) → φ * ε = ε * φ) ∧
      𝔨.toSubmodule = 𝔥.toSubmodule.map (leftMulLinearMap ε) ∧ IsSymplecticLieSubalgebra 𝔨 ∧ cast2 ℝ ε * hcLe2 s ∈ project2 𝔨 ∧ Siegel2.lieLocus 𝔨 s ⊆ Siegel2.lieLocus (Siegel2.partner s) s := by
  obtain ⟨ε, E⟩ := exists_support_projection l1 hCompatA3
  have hSMemU : ∀ x ∈ S, x ∈ 𝒰 := fun x hx => hS.ge (Submodule.subset_span hx)
  have hUMinimal : ∀ 𝔩 : Lie g, (∀ x ∈ S, x ∈ 𝔩) → 𝒰 ≤ 𝔩 := fun 𝔩 h x hx =>
    (Submodule.span_le (p := 𝔩.toSubmodule)).2 h (hS.le hx)
  obtain ⟨am, lm⟩ := (locUnif g).2.2.2.2 a hCompatA3.1
  have as := ((locUnif g).2.2.2.2 s hCompatS.1).1
  have u1 : 𝒰 ≤ Siegel2.partner a := hUMinimal _ fun x hx => mem_of_square_zero_mem_normalizer l1 locUnif overflow_le_bucket_capacity am (hCompatA3.2.1 x (hSMemU x hx)) (sq x hx) (haStep x hx)
  have hSubspaceSpec := commutator_mem_realSpan3 (U := Siegel2.partner a) fun A hA => mem_normalizer_iff3.1 (lm _ (((locUnif g).2.2.1 𝒰 _).2 hCompatA3.2.2) hA)
  have hLieSpec := commutator_mem_realSpan3 (U := 𝔥) fun A hA => mem_normalizer_iff3.1 (hn hA)
  have u4 := lm 𝔥 ha.2.2
  have hs : Siegel2.IsAdmissibleExtension 𝔥 s := ⟨hCompatS.1, ha.2.1, lie_image_span_mono u4 hWitnessMem3⟩
  have hCommEpsilon : ∀ A ∈ 𝔥, A * ε = ε * A := fun A hA => E.comm A fun y hy => by
    obtain ⟨z, hOneLeZ2, hTransfer49, -⟩ := exists_trace_orthogonal_centralizer_part l1 overflow_le_bucket_capacity (compatible_of_admissible4 am) (hLieSpec (cast2 ℝ A) (toR_mem_span hA))
    convert hSubspaceSpec _ hOneLeZ2 y hy using 1
    linear_combination (norm := noncomm_ring) (hTransfer49 y (lie_image_span_mono u1 hy)).1
  have hEpsilonCommutatorZero : ∀ X ∈ project2 𝔥, cast2 ℝ ε * X - X * cast2 ℝ ε = 0 := commutator_mem_of_span2 (U := ⊥) fun A hA => by
    change cast2 ℝ ε * cast2 ℝ A - cast2 ℝ A * cast2 ℝ ε = 0
    rw [← cast_mul5, ← cast_mul5, hCommEpsilon A hA, sub_self]
  let 𝔨 : Lie g := lieOfPredicate (· ∈ 𝔥.toSubmodule.map (leftMulLinearMap ε)) (zero_mem _) (fun _ _ => add_mem)
    (fun c _ => Submodule.smul_mem _ c) (by
      rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
      refine ⟨_, commutator_mem hA hB, ?_⟩
      change ε * _ = ε * A * (ε * B) - ε * B * (ε * A)
      linear_combination (norm := noncomm_ring) ε * hCommEpsilon B hB * A - ε * hCommEpsilon A hA * B - E.idem * (A * B - B * A))
  have toK : ∀ X ∈ project2 𝔥, cast2 ℝ ε * X ∈ project2 𝔨 := linearMap_mem_of_realSpan (LinearMap.mulLeft ℝ _) _ fun A hA => by
    change cast2 ℝ ε * cast2 ℝ A ∈ _
    rw [← cast_mul5]; exact toR_mem_span (𝔩 := 𝔨) ⟨A, hA, rfl⟩
  have sk : IsSymplecticLieSubalgebra 𝔨 := by
    rintro _ ⟨A, hA, rfl⟩
    have := ha.2.1 A hA
    change (ε * A)ᵀ * _ + _ * (ε * A) = 0
    unfold IsInfinitesimallySymplectic at this
    rw [transpose_mul]
    linear_combination (norm := noncomm_ring) Aᵀ * E.adj + this * ε - J (Fin g) ℚ * hCommEpsilon A hA
  have hSSpec := hEpsilonCommutatorZero _ hs.2.2
  have sq' := ((l1 g).1 s hCompatS.1).1
  have hCompatible : Siegel2.TorsionMatrixCompatibility 𝔨 s := ⟨hCompatS.1, sk, by
    rintro _ ⟨A, hA, rfl⟩
    convert toK _ ((compatible_of_admissible4 hs).2.2 A hA) using 1
    change _ * cast2 ℝ (ε * A) - cast2 ℝ (ε * A) * _ = _ * (_ * cast2 ℝ A - cast2 ℝ A * _)
    rw [cast_mul5]
    linear_combination (norm := noncomm_ring) -(hSSpec * cast2 ℝ A)⟩
  refine ⟨ε, 𝔨, E, u1.trans u4, fun x hx => ⟨x, u4 (u1 hx), cast_injective4 (K := ℝ) ((cast_mul5 ε x).trans (E.unit _ (toR_mem_span hx)))⟩,
    hCommEpsilon, fun φ h => E.comm φ (commutator_mem_of_span2 fun A hA => ?_), rfl, sk, toK _ hs.2.2,
    ((energyBounds g 𝔨 s hCompatible).2.2.2.1 _ (compatible_of_admissible4 as)).1.2 fun Y ⟨hYMem, y2⟩ => ?_⟩
  · change cast2 ℝ φ * cast2 ℝ A - cast2 ℝ A * cast2 ℝ φ ∈ _
    rw [← cast_mul5, ← cast_mul5, h A (u4 (u1 hA)), sub_self]; exact zero_mem _
  · change hcLe2 s * Y + Y * hcLe2 s = 0 at y2
    refine mem_of_anticomm_complex_structure sq' as.2.2 y2 (commutator_mem_realSpan3 (fun A hA => mem_normalizer_iff3.1 (hUMinimal _ hSignSq hA)) Y (mem_of_two_smul_mem ?_) _ as.2.2)
    obtain ⟨X, x1, rfl⟩ : Y ∈ (project2 𝔥).map (LinearMap.mulLeft ℝ (cast2 ℝ ε)) := linearMap_mem_of_realSpan LinearMap.id _ (by
      rintro _ ⟨A, hA, rfl⟩; exact ⟨_, toR_mem_span hA, (cast_mul5 ε A).symm⟩) Y hYMem
    rw [LinearMap.mulLeft_apply] at y2 ⊢
    have hSumMem := add_mem x1 ((overflow_le_bucket_capacity g 𝔥 s (compatible_of_admissible4 hs)).1 X x1)
    have hAnticommute : hcLe2 s * (X + hcLe2 s * X * hcLe2 s) + (X + hcLe2 s * X * hcLe2 s) * hcLe2 s = 0 := by
      linear_combination (norm := noncomm_ring) sq' * X * hcLe2 s + hcLe2 s * X * sq'
    obtain ⟨z, hOneLeZ2, hTransfer49, hZSpec⟩ := exists_trace_orthogonal_centralizer_part l1 overflow_le_bucket_capacity hCompatS (hSubspaceSpec _ (mem_of_anticomm_complex_structure sq' hWitnessMem3 hAnticommute (hLieSpec _ hSumMem _ hWitnessMem3)))
    have hKillZ := E.kill _ z fun x hx => map_cast_mem_of_mem_span (LinearMap.mulRight ℝ z) ⊥ (fun x hx => square_zero_mul_anticommutant_eq_zero l1 locUnif overflow_le_bucket_capacity hCompatS (hZSpec hAnticommute)
      (fun y hy => (hTransfer49 y hy).1) (toR_mem_span (hSMemU x hx)) (by rw [← cast_mul5, sq x hx, cast_zero7])) x (hS.le hx)
    convert hOneLeZ2 using 1
    linear_combination (norm := noncomm_ring) E.unit _ hOneLeZ2 + hKillZ - hSSpec * X * hcLe2 s - y2 * hcLe2 s + cast2 ℝ ε * X * sq'

end MixedShimura2.Special2.G
