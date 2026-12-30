import Mathlib
import ZilberPink.Siegel.LieAlgebraStatements

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private def coordMap (f : ℝ →ₗ[ℚ] ℚ) : Mat g ℝ →ₗ[ℚ] Mat g ℚ := f.mapMatrix

private lemma eq_zero_of_forall_coord {x : ℝ} (h : ∀ f : ℝ →ₗ[ℚ] ℚ, f x = 0) : x = 0 :=
  (Module.forall_dual_apply_eq_zero_iff ℚ x).1 h

private lemma exists_coord_one : ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 = 1 := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 ≠ 0 := by
    by_contra h
    exact one_ne_zero (eq_zero_of_forall_coord fun f => by_contra fun hf => h ⟨f, hf⟩)
  exact ⟨(f 1)⁻¹ • f, by simp [hf]⟩

private lemma coordMap_smul_ratMatrixToReal (f : ℝ →ₗ[ℚ] ℚ) (c : ℝ) (A : Mat g ℚ) :
    coordMap f (c • toR A) = f c • A := by
  ext i j
  have : c * (A i j : ℝ) = A i j • c := by rw [Rat.smul_def, mul_comm]
  simp [coordMap, toR, this, mul_comm]

private lemma coordMap_mem {U : Submodule ℚ (Mat g ℚ)} {Y : Mat g ℝ}
    (hY : Y ∈ realSpan (U : Set (Mat g ℚ))) (f : ℝ →ₗ[ℚ] ℚ) : coordMap f Y ∈ U := by
  suffices ∀ c : ℝ, coordMap f (c • Y) ∈ U by simpa using this 1
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    intro c
    show coordMap f (c • toR A) ∈ U
    rw [coordMap_smul_ratMatrixToReal]
    exact U.smul_mem _ hA
  | zero => intro c; simp
  | add x y _ _ hx hy => intro c; rw [smul_add, map_add]; exact U.add_mem (hx c) (hy c)
  | smul a x _ hx => intro c; rw [smul_smul]; exact hx _

private lemma mem_realSpan_of_coordMap {U : Submodule ℚ (Mat g ℚ)} {Y : Mat g ℝ}
    (h : ∀ f : ℝ →ₗ[ℚ] ℚ, coordMap f Y ∈ U) : Y ∈ realSpan (U : Set (Mat g ℚ)) := by
  classical
  set b := Module.Basis.ofVectorSpace ℚ ℝ
  let S : Finset _ := Finset.univ.biUnion fun p : (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g) =>
    (b.repr (Y p.1 p.2)).support
  have hY : Y = ∑ i ∈ S, b i • toR (coordMap (b.coord i) Y) := by
    ext k l
    have hsub : (b.repr (Y k l)).support ⊆ S :=
      Finset.subset_biUnion_of_mem (fun p : (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g) =>
        (b.repr (Y p.1 p.2)).support) (Finset.mem_univ (k, l))
    have key := b.linearCombination_repr (Y k l)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hsub _
      (fun i _ => zero_smul ℚ (b i))] at key
    rw [Matrix.sum_apply]
    conv_lhs => rw [← key]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [coordMap, toR, Rat.smul_def, mul_comm]
  rw [hY]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h _, rfl⟩)

private lemma coord_trace (f : ℝ →ₗ[ℚ] ℚ) (B : Mat g ℚ) (Y : Mat g ℝ) :
    f (toR B * Y).trace = (B * coordMap f Y).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show (toR B i j) * Y j i = B i j • Y j i by simp [toR, Rat.smul_def], map_smul]
  simp [coordMap, smul_eq_mul]

private lemma linearIndependent_ratMatrixToReal {k : ℕ} {v : Fin k → Mat g ℚ} (hv : LinearIndependent ℚ v) :
    LinearIndependent ℝ (toR ∘ v) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro c hc i
  apply eq_zero_of_forall_coord
  intro f
  have h := congrArg (coordMap f) hc
  simp only [Function.comp_apply, map_sum, map_zero, coordMap_smul_ratMatrixToReal] at h
  exact hv (fun j => f (c j)) h i

private lemma realSpan_span (s : Set (Mat g ℚ)) :
    realSpan (Submodule.span ℚ s : Set (Mat g ℚ)) = Submodule.span ℝ (toR '' s) := by
  apply le_antisymm
  · unfold realSpan
    apply Submodule.span_le.mpr
    rintro _ ⟨A, hA, rfl⟩
    show A.map (Rat.cast : ℚ → ℝ) ∈ Submodule.span ℝ (toR '' s)
    induction hA using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero =>
      have h0 : (0 : Mat g ℚ).map (Rat.cast : ℚ → ℝ) = 0 := by ext i j; simp
      rw [h0]; exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      have hxy : (x + y).map (Rat.cast : ℚ → ℝ) =
          x.map (Rat.cast : ℚ → ℝ) + y.map (Rat.cast : ℚ → ℝ) := by ext i j; simp
      rw [hxy]; exact add_mem hx hy
    | smul q x _ hx =>
      have hq : (q • x).map (Rat.cast : ℚ → ℝ) = (q : ℝ) • x.map (Rat.cast : ℚ → ℝ) := by
        ext i j; simp
      rw [hq]; exact Submodule.smul_mem _ _ hx
  · unfold realSpan
    exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

private lemma finrank_realSpan (U : Submodule ℚ (Mat g ℚ)) :
    Module.finrank ℝ (realSpan (U : Set (Mat g ℚ))) = Module.finrank ℚ U := by
  let b := Module.finBasis ℚ U
  have hspan : Submodule.span ℚ (Set.range (fun i => (b i : Mat g ℚ))) = U := by
    have hr : Set.range (fun i => (b i : Mat g ℚ)) = U.subtype '' Set.range b := by
      rw [← Set.range_comp]; rfl
    rw [hr, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  conv_lhs => rw [← hspan]
  have hli : LinearIndependent ℝ (toR ∘ fun i => (b i : Mat g ℚ)) :=
    linearIndependent_ratMatrixToReal (b.linearIndependent.map' U.subtype U.ker_subtype)
  rw [realSpan_span, ← Set.range_comp, finrank_span_eq_card hli]
  simp

private def traceMatrix (φ : Module.Dual ℚ (Mat g ℚ)) : Mat g ℚ :=
  Matrix.of fun i j => φ (Matrix.single j i 1)

private lemma dual_apply_eq_trace (φ : Module.Dual ℚ (Mat g ℚ)) (A : Mat g ℚ) :
    φ A = (traceMatrix φ * A).trace := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  simp only [map_sum, Matrix.trace, Matrix.diag, Matrix.mul_apply, traceMatrix, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hs : Matrix.single j i (A j i) = A j i • Matrix.single j i (1 : ℚ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul, smul_eq_mul, mul_comm]

private lemma exists_trace_annihilator (U : Submodule ℚ (Mat g ℚ)) :
    ∃ T : Finset (Mat g ℚ), ∀ A, A ∈ U ↔ ∀ B ∈ T, (B * A).trace = 0 := by
  classical
  let D := U.dualAnnihilator
  let bD := Module.finBasis ℚ D
  refine ⟨Finset.univ.image (fun i => traceMatrix (bD i : Module.Dual ℚ (Mat g ℚ))), fun A => ?_⟩
  simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, ← dual_apply_eq_trace]
  constructor
  · intro hA i
    exact (Submodule.mem_dualAnnihilator _).mp (bD i).2 A hA
  · intro h
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := U), Submodule.mem_dualCoannihilator]
    intro φ hφ
    have hext : (LinearMap.applyₗ (R := ℚ) A).comp D.subtype = 0 :=
      bD.ext fun i => by simpa using h i
    simpa using LinearMap.congr_fun hext ⟨φ, hφ⟩

private lemma mem_realSpan_trace_iff (T : Set (Mat g ℚ)) (Y : Mat g ℝ) :
    Y ∈ realSpan {A | ∀ B ∈ T, (B * A).trace = 0} ↔ ∀ B ∈ T, (toR B * Y).trace = 0 := by
  let W : Submodule ℚ (Mat g ℚ) :=
    { carrier := {A | ∀ B ∈ T, (B * A).trace = 0}
      add_mem' := fun ha hb B hB => by rw [mul_add, trace_add, ha B hB, hb B hB, add_zero]
      zero_mem' := fun B _ => by simp
      smul_mem' := fun c A ha B hB => by rw [mul_smul_comm, trace_smul, ha B hB, smul_zero] }
  change Y ∈ realSpan (W : Set (Mat g ℚ)) ↔ _
  constructor
  · intro hY B hB
    exact eq_zero_of_forall_coord fun f => by rw [coord_trace]; exact coordMap_mem hY f B hB
  · intro h
    exact mem_realSpan_of_coordMap fun f B hB => by rw [← coord_trace, h B hB, map_zero]

private lemma toC_mem_cs (𝔩 : Lie g) {Y : Mat g ℝ} (hY : Y ∈ rs 𝔩) : toC Y ∈ cs 𝔩 := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact Submodule.subset_span ⟨A, hA, rfl⟩
  | zero => simp [toC]
  | add x y _ _ hx hy =>
    have : toC (x + y) = toC x + toC y := by ext; simp [toC]
    rw [this]; exact add_mem hx hy
  | smul a x _ hx =>
    have : toC (a • x) = (a : ℂ) • toC x := by ext; simp [toC]
    rw [this]; exact Submodule.smul_mem _ _ hx

private lemma re_im_mem_realSpan (𝔩 : Lie g) {W : Mat g ℂ} (hW : W ∈ cs 𝔩) (c : ℂ) :
    (c • W).map re ∈ rs 𝔩 ∧ (c • W).map im ∈ rs 𝔩 := by
  induction hW using Submodule.span_induction generalizing c with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have hR : toR A ∈ rs 𝔩 := Submodule.subset_span ⟨A, hA, rfl⟩
    have h1 : (c • toC (toR A)).map re = c.re • toR A := by ext; simp [toC, toR]
    have h2 : (c • toC (toR A)).map im = c.im • toR A := by ext; simp [toC, toR]
    rw [h1, h2]
    exact ⟨Submodule.smul_mem _ _ hR, Submodule.smul_mem _ _ hR⟩
  | zero =>
    have h : ((c • (0 : Mat g ℂ)).map re) = 0 ∧ (c • (0 : Mat g ℂ)).map im = 0 := by
      constructor <;> ext <;> simp
    rw [h.1, h.2]; exact ⟨zero_mem _, zero_mem _⟩
  | add x y _ _ hx hy =>
    have h1 : (c • (x + y)).map re = (c • x).map re + (c • y).map re := by ext; simp
    have h2 : (c • (x + y)).map im = (c • x).map im + (c • y).map im := by ext; simp
    rw [h1, h2]
    exact ⟨add_mem (hx c).1 (hy c).1, add_mem (hx c).2 (hy c).2⟩
  | smul a x _ hx =>
    rw [smul_smul]; exact hx (c * a)

private lemma add_I_mem_cs_iff (𝔩 : Lie g) (Y Z : Mat g ℝ) :
    toC Y + I • toC Z ∈ cs 𝔩 ↔ Y ∈ rs 𝔩 ∧ Z ∈ rs 𝔩 := by
  constructor
  · intro h
    have h1 : ((1 : ℂ) • (toC Y + I • toC Z)).map re = Y := by ext; simp [toC]
    have h2 : ((1 : ℂ) • (toC Y + I • toC Z)).map im = Z := by ext; simp [toC]
    have := re_im_mem_realSpan 𝔩 h 1
    rw [h1, h2] at this
    exact this
  · rintro ⟨hY, hZ⟩
    exact add_mem (toC_mem_cs 𝔩 hY) (Submodule.smul_mem _ _ (toC_mem_cs 𝔩 hZ))

private lemma toReal_mem_realSpan_iff (𝔩 : Lie g) (A : Mat g ℚ) : toR A ∈ rs 𝔩 ↔ A ∈ 𝔩 := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span ⟨A, h, rfl⟩⟩
  obtain ⟨f, hf⟩ := exists_coord_one
  have := coordMap_mem (U := 𝔩.toSubmodule) h f
  rwa [← one_smul ℝ (toR A), coordMap_smul_ratMatrixToReal, hf, one_smul] at this

private lemma commutator_mem_realSpan₃ (𝔩 : Lie g) {Y Z : Mat g ℝ} (hY : Y ∈ rs 𝔩) (hZ : Z ∈ rs 𝔩) :
    Y * Z - Z * Y ∈ rs 𝔩 := by
  have gen : ∀ A ∈ 𝔩, ∀ W ∈ rs 𝔩, toR A * W - W * toR A ∈ rs 𝔩 := by
    intro A hA W hW
    induction hW using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨B, hB, rfl⟩ := hx
      have hAB : toR A * toR B - toR B * toR A = toR ⁅A, B⁆ := by
        change (Rat.castHom ℝ).mapMatrix A * (Rat.castHom ℝ).mapMatrix B -
          (Rat.castHom ℝ).mapMatrix B * (Rat.castHom ℝ).mapMatrix A = (Rat.castHom ℝ).mapMatrix ⁅A, B⁆
        rw [Ring.lie_def, map_sub, map_mul, map_mul]
      show toR A * toR B - toR B * toR A ∈ rs 𝔩
      rw [hAB]
      exact Submodule.subset_span ⟨_, 𝔩.lie_mem hA hB, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => convert add_mem hx hy using 1; noncomm_ring
    | smul a x _ hx =>
      convert Submodule.smul_mem _ a hx using 1
      rw [mul_smul_comm, smul_mul_assoc, smul_sub]
  induction hY using Submodule.span_induction with
  | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; exact gen A hA Z hZ
  | zero => simp
  | add x y _ _ hx hy => convert add_mem hx hy using 1; noncomm_ring
  | smul a x _ hx =>
    convert Submodule.smul_mem _ a hx using 1
    rw [mul_smul_comm, smul_mul_assoc, smul_sub]

private lemma realSpan_subset_closure₂ (𝔩 : Lie g) :
    (rs 𝔩 : Set (Mat g ℝ)) ⊆ closure (toR '' (𝔩 : Set (Mat g ℚ))) := by
  set S := toR '' (𝔩 : Set (Mat g ℚ))
  have hadd : ∀ x ∈ closure S, ∀ y ∈ closure S, x + y ∈ closure S := by
    intro x hx y hy
    refine map_mem_closure₂ continuous_add hx hy ?_
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨A + B, add_mem hA hB, by ext; simp [toR]⟩
  have hrat : ∀ (q : ℚ), ∀ x ∈ closure S, (q : ℝ) • x ∈ closure S := by
    intro q x hx
    refine map_mem_closure (continuous_const_smul (q : ℝ)) hx ?_
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨q • A, Submodule.smul_mem _ _ hA, by ext; simp [toR]⟩
  have hsmul : ∀ (c : ℝ), ∀ x ∈ closure S, c • x ∈ closure S := by
    intro c x hx
    have hcl : IsClosed {c : ℝ | c • x ∈ closure S} :=
      isClosed_closure.preimage (continuous_id.smul continuous_const)
    have hsub : closure (Set.range ((↑) : ℚ → ℝ)) ⊆ {c : ℝ | c • x ∈ closure S} :=
      closure_minimal (by rintro _ ⟨q, rfl⟩; exact hrat q x hx) hcl
    rw [Rat.denseRange_cast.closure_range] at hsub
    exact hsub (Set.mem_univ c)
  let M : Submodule ℝ (Mat g ℝ) :=
    { carrier := closure S
      add_mem' := fun hx hy => hadd _ hx _ hy
      zero_mem' := subset_closure ⟨0, zero_mem _, by ext; simp [toR]⟩
      smul_mem' := fun c x hx => hsmul c x hx }
  have hle : rs 𝔩 ≤ M := Submodule.span_le.mpr (fun _ ⟨A, hA, hx⟩ => subset_closure ⟨A, hA, hx⟩)
  exact hle

theorem L3_holds : L3 := by
  intro g
  refine ⟨fun U => ⟨finrank_realSpan U, exists_trace_annihilator U⟩, mem_realSpan_trace_iff,
    fun 𝔩 => ⟨add_I_mem_cs_iff 𝔩, toReal_mem_realSpan_iff 𝔩, fun Y hY Z hZ => commutator_mem_realSpan₃ 𝔩 hY hZ,
      Submodule.le_topologicalClosure _, realSpan_subset_closure₂ 𝔩⟩⟩

end SiegelZilberPink
