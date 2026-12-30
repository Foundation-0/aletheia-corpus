import GaussianModel.Foundations.Existence.TracialUltrapower.ClosedSpan

noncomputable section
namespace GaussianFoundations.Existence.Model
open Filter Topology Submodule Function ComplexConjugate Set
open scoped InnerProductSpace ComplexOrder
variable {A H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {v : A → H}

def form (K : A → A → ℂ) (s : Finset A) (c : A → ℂ) : ℂ := ∑ a ∈ s, ∑ b ∈ s, conj (c a) * K a b * c b

theorem form_inner (v : A → H) (s c) : form (fun a b => ⟪v a, v b⟫_ℂ) s c = ⟪∑ a ∈ s, c a • v a, ∑ a ∈ s, c a • v a⟫_ℂ := by
  rw [sum_inner]; simp only [form, inner_sum, inner_smul_left, inner_smul_right]; congr! 2; ring

theorem norm_sum_eq (v : A → H) (s c) : ‖∑ a ∈ s, c a • v a‖ = √(form (fun a b => ⟪v a, v b⟫_ℂ) s c).re := by
  rw [form_inner, norm_eq_sqrt_re_inner (𝕜 := ℂ)]; rfl

theorem posSemidef_of_form {K : A → A → ℂ} (h : ∀ a b, conj (K b a) = K a b) (p : ∀ s c, 0 ≤ form K s c) : (Matrix.of K).PosSemidef :=
  ⟨Matrix.ext h, fun x => p x.support x⟩

theorem exists_vectors {K : A → A → ℂ} (p : (Matrix.of K).PosSemidef) : ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (v : A → H), Dense (span ℂ (range v) : Set H) ∧ ∀ a b, ⟪v a, v b⟫_ℂ = K a b := by
  have h a b : conj (K b a) = K a b := p.1.apply a b
  let c : PreInnerProductSpace.Core ℂ (A →₀ ℂ) :=
    { inner x y := x.sum fun a c => y.sum fun b d => conj c * K a b * d
      conj_inner_symm x y := by
        rw [Finsupp.sum_comm]; simp only [Finsupp.sum, map_sum, map_mul, h, Complex.conj_conj]; congr! 2; ring
      re_inner_nonneg x := (p.2 x).1
      add_left x y z := Finsupp.sum_add_index' (by simp) (by simp [add_mul])
      smul_left x y c := by simp [Finsupp.sum_smul_index', Finsupp.mul_sum, mul_assoc] }
  let _ := InnerProductSpace.Core.toSeminormedAddCommGroup (c := c)
  let _ := InnerProductSpace.ofCore c
  let i : (A →₀ ℂ) →ₗᵢ[ℂ] UniformSpace.Completion (A →₀ ℂ) := UniformSpace.Completion.toComplₗᵢ
  refine ⟨UniformSpace.Completion (A →₀ ℂ), inferInstance, inferInstance, inferInstance, fun a => i (.single a 1),
    UniformSpace.Completion.denseRange_coe.mono ?_, fun a b => ?_⟩
  · rintro _ ⟨x, rfl⟩
    change i x ∈ span ℂ _
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y h k => rw [map_add]; exact add_mem h k
    | single a c => rw [← Finsupp.smul_single_one, i.map_smul]; exact smul_mem _ _ (subset_span ⟨a, rfl⟩)
  · rw [i.inner_map_map]; change Finsupp.sum _ _ = _; simp

section
variable (d : Dense (span ℂ (range v) : Set H))
include d

theorem ext_vector {x y : H} (h : ∀ a, ⟪x, v a⟫_ℂ = ⟪y, v a⟫_ℂ) : x = y :=
  ext_inner_right ℂ (DFunLike.congr_fun (ContinuousLinearMap.ext_on d (f := innerSL ℂ x) (g := innerSL ℂ y) (forall_mem_range.2 h)))

theorem ext_operator {T S : H →L[ℂ] H} (h : ∀ a, T (v a) = S (v a)) : T = S := ContinuousLinearMap.ext_on d (forall_mem_range.2 h)

variable [CompleteSpace H]

theorem exists_operator (σ : ℂ →+* ℂ) (w : A → H) (C : ℝ) (h : ∀ (s : Finset A) (c : A → ℂ), ‖∑ a ∈ s, σ (c a) • w a‖ ≤ C * ‖∑ a ∈ s, c a • v a‖) :
    ∃ T : H →SL[σ] H, ∀ a, T (v a) = w a := by
  let f : (A →₀ ℂ) →ₛₗ[σ] H := ⟨⟨fun x => x.sum fun a c => σ c • w a, fun _ _ => Finsupp.sum_add_index' (by simp) (by simp [add_smul])⟩,
    by simp [Finsupp.sum_smul_index', Finsupp.smul_sum, mul_smul]⟩
  have e : DenseRange (Finsupp.linearCombination ℂ v) := by rwa [← Finsupp.range_linearCombination] at d
  exact ⟨f.extendOfNorm (Finsupp.linearCombination ℂ v), fun a => by simpa [f] using f.extendOfNorm_eq e ⟨C, fun x => h x.support x⟩ (.single a 1)⟩

theorem star_operator {T S : H →L[ℂ] H} (h : ∀ a b, ⟪v a, T (v b)⟫_ℂ = ⟪S (v a), v b⟫_ℂ) : star T = S :=
  ext_operator d fun a => ext_vector d fun b => (T.adjoint_inner_left _ _).trans (h a b)

end

theorem exists_hull [Monoid A] [StarMul A] (φ : A → ℂ) (comm : ∀ a b, φ (a * b) = φ (b * a)) (pos : (Matrix.of fun a b => φ (star a * b)).PosSemidef)
    (bound : ∀ x : A, ∃ C : ℝ, ∀ s c, (form (fun a b => φ (star (x * a) * (x * b))) s c).re ≤ C ^ 2 * (form (fun a b => φ (star a * b)) s c).re) :
    ∃ (N : Type) (_ : TracialVonNeumannAlgebra N) (π : A →* N), (∀ a, π (star a) = star (π a)) ∧ (∀ a, τ (π a) = φ a) ∧ ∀ x, Spans (range π) x := by
  obtain ⟨H, _, _, _, v, d, I⟩ := exists_vectors pos
  choose C B using bound
  choose L hL using fun x => exists_operator d (.id ℂ) (fun a => v (x * a)) |C x| fun s c => by
    simp only [norm_sum_eq, I, RingHom.id_apply]; grw [B, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  obtain ⟨J, hJ⟩ := exists_operator d (starRingEnd ℂ) (fun a => v (star a)) 1 fun s c => le_of_eq <| by
    simp only [norm_sum_eq, I, one_mul, form, star_star, Complex.conj_conj, comm (star _)]; rw [Finset.sum_comm]; congr! 4; ring
  obtain ⟨R, hR⟩ : ∃ R : A → H →L[ℂ] H, ∀ x a, R x (v a) = v (a * x) := ⟨fun x => J.comp ((L (star x)).comp J), by simp [hJ, hL]⟩
  have sR x : star (R x) = R (star x) := star_operator d fun a b => by simp [hR, I, mul_assoc, comm x]
  have sJ x y : ⟪J x, y⟫_ℂ = ⟪J y, x⟫_ℂ := by
    have k x (h : ∀ a, ⟪J x, v a⟫_ℂ = ⟪J (v a), x⟫_ℂ) y : ⟪J x, y⟫_ℂ = ⟪J y, x⟫_ℂ :=
      DFunLike.congr_fun (ContinuousLinearMap.ext_on d (f := innerSL ℂ (J x)) (g := (innerSLFlip ℂ x).comp J) (forall_mem_range.2 h)) y
    exact k x (fun a => (k _ (fun b => by simp [hJ, I, comm a]) x).symm) y
  obtain ⟨N, _, i, j, m⟩ := exists_subalgebra (StarSubalgebra.centralizer ℂ (range R)) (isClosed_centralizer _)
  replace m T : (∀ a, R a * T = T * R a) ↔ ∃ x, i x = T := by
    simp only [← m, StarSubalgebra.mem_centralizer_iff, forall_mem_range, sR]; exact ⟨fun h _ => ⟨h _, h _⟩, fun h a => (h a).1⟩
  have iv x a : i x (v a) = R a (i x (v 1)) := by simpa [hR] using congr($((m _).2 ⟨x, rfl⟩ a) (v 1)).symm
  have adj (T : H →L[ℂ] H) x y : ⟪star T x, y⟫_ℂ = ⟪x, T y⟫_ℂ := T.adjoint_inner_left _ _
  have iJ x : star (i x) (v 1) = J (i x (v 1)) := ext_vector d fun a => by rw [adj, iv, ← adj (R a), sR, hR, one_mul, sJ, hJ]
  let w : N →ₗ[ℂ] H := ⟨⟨fun x => i x (v 1), by simp⟩, by simp⟩
  obtain ⟨t, ht⟩ : ∃ t : N →ₗ[ℂ] ℂ, ∀ x, t x = ⟪v 1, i x (v 1)⟫_ℂ := ⟨innerₛₗ ℂ (v 1) ∘ₗ w, fun _ => rfl⟩
  have tm x y : t (x * y) = ⟪star (i x) (v 1), i y (v 1)⟫_ℂ := by simp [ht, adj]
  have tn x : t (star x * x) = (‖w x‖ ^ 2 : ℝ) := by simp [tm, map_star, w]
  have full (x : ℕ → N) (B : ∀ n, ‖x n‖ ≤ 1) (k : CauchySeq fun n => w (x n)) : ∃ y, Tendsto (fun n => w (x n)) atTop (𝓝 (w y)) := by
    obtain ⟨z, k⟩ := cauchySeq_tendsto_of_complete k
    obtain ⟨T, hT⟩ := exists_operator d (.id ℂ) (R · z) 1 fun s c =>
      le_of_tendsto' (tendsto_finsetSum s fun a _ => (((R a).continuous.tendsto _).comp k).const_smul (c a)).norm fun n => by
        simpa [w, ← iv] using (i (x n)).le_of_opNorm_le ((NonUnitalStarAlgHom.norm_apply_le i _).trans (B n)) (∑ a ∈ s, c a • v a)
    have mul a b : R (b * a) = R a * R b := ext_operator d (by simp [hR, mul_assoc])
    have one : R 1 = 1 := ext_operator d (by simp [hR])
    obtain ⟨y, rfl⟩ := (m T).1 fun a => ext_operator d (by simp [hR, hT, mul])
    exact ⟨y, by simpa [w, hT, one] using k⟩
  choose π e using fun a => (m (L a)).1 fun b => ext_operator d (by simp [hL, hR, mul_assoc])
  let _ := CStarAlgebra.spectralOrder N
  have _ := CStarAlgebra.spectralOrderedRing N
  let T : TracialVonNeumannAlgebra N :=
    { τ := t
      τ_comm x y := by rw [tm, tm, iJ, iJ, sJ]
      τ_pos {x} h := by
        rw [tn, Complex.zero_lt_real, sq_pos_iff, norm_ne_zero_iff]
        exact fun (k : i x (v 1) = 0) => h (j (ext_operator d fun a => by rw [iv, k]; simp))
      ball_complete x B k := by
        simp only [tn] at k ⊢
        obtain ⟨y, k⟩ := full x B (cauchySeq_iff_tendsto_dist_atTop_0.2 (by simpa [dist_eq_norm] using k.norm.sqrt))
        exact ⟨y, by simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 k).pow 2).ofReal⟩ }
  refine ⟨N, T, ⟨⟨π, j (ext_operator d (by simp [e, hL]))⟩, fun a b => j (ext_operator d (by simp [e, hL, mul_assoc]))⟩, fun a => j ?_,
    fun a => (ht _).trans (by simp [e, hL, I]), fun x => spans_iff.2 fun ε p => ?_⟩
  · simpa [map_star, e] using (star_operator d (by simp [hL, I, mul_assoc])).symm
  · have : span ℂ (range v) = (span ℂ (range π)).map w := by simp [map_span, ← range_comp', w, e, hL]
    obtain ⟨_, ⟨y, h, rfl⟩, k⟩ := (this ▸ d).exists_dist_lt (w x) p
    refine ⟨y, h, ?_⟩
    change √(t _).re < ε
    rwa [tn, Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _), map_sub, ← dist_eq_norm]

theorem exists_hull_of_cstar [CStarAlgebra A] (φ : A →ₗ[ℂ] ℂ) (comm : ∀ a b, φ (a * b) = φ (b * a)) (pos : ∀ a, 0 ≤ φ (star a * a)) :
    ∃ (N : Type) (_ : TracialVonNeumannAlgebra N) (π : A →⋆ₐ[ℂ] N), (∀ a, τ (π a) = φ a) ∧ ∀ x, ∀ ε > 0, ∃ a, ‖x - π a‖₂ < ε := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  let ψ : A →ₚ[ℂ] ℂ := .mk₀ φ fun a h => (CStarAlgebra.nonneg_iff_eq_star_mul_self.1 h).elim fun b e => e ▸ pos b
  have F (x : A) s c : form (fun a b => φ (star (x * a) * (x * b))) s c = φ (star (∑ a ∈ s, c a • a) * (star x * x) * ∑ a ∈ s, c a • a) := by
    rw [star_sum, Finset.sum_mul, Finset.sum_mul_sum]; simp [form, mul_assoc, mul_comm (c _)]
  have F₁ := F 1
  simp only [one_mul, star_one, mul_one] at F₁
  obtain ⟨N, T, π, s, t, d⟩ := exists_hull φ comm (posSemidef_of_form (fun a b => (map_star ψ _).symm.trans (by simp; rfl)) fun s c => F₁ s c ▸ pos _)
    fun x => ⟨‖x‖, fun s c => by
      rw [F, F₁]
      generalize ∑ a ∈ s, c a • a = y
      have : (φ _).re ≤ (φ _).re := (OrderHomClass.mono ψ (CStarAlgebra.star_left_conjugate_le_norm_smul (a := y) (b := star x * x))).1
      simpa [CStarRing.norm_star_mul_self, sq] using this⟩
  have e {x y : N} (h : ∀ a, τ (x * π a) = τ (y * π a)) : x = y := ext_τ fun z => by rw [τ_comm, τ_comm z, (d z).τ_eq (forall_mem_range.2 h)]
  let f : A →ₗ[ℂ] N := ⟨⟨π, fun a b => e (by simp only [add_mul, map_add, ← map_mul, t, implies_true])⟩,
    fun c a => e (by simp only [smul_mul_assoc, _root_.map_smul, ← map_mul, t, RingHom.id_apply, implies_true])⟩
  refine ⟨N, T, ⟨.ofLinearMap f π.map_one π.map_mul, s⟩, t, fun x ε p => ?_⟩
  obtain ⟨y, m, k⟩ := spans_iff.1 (d x) ε p
  obtain ⟨a, rfl⟩ := (span_le (p := f.range)).2 le_rfl m
  exact ⟨a, k⟩

end GaussianFoundations.Existence.Model
