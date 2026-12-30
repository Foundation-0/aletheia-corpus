import GaussianModel.Foundations.Existence.VonNeumannAlgebra.PolarDecomposition

noncomputable section
namespace GaussianFoundations.Existence
open Filter Topology
open scoped ComplexOrder InnerProductSpace
variable {N : Type} [TracialVonNeumannAlgebra N] {x y z : N} {c : ℝ} {B : StarSubalgebra ℂ N}

theorem IsPolar.norm_le {v} (h : IsPolar x v) : ‖v‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), sq, ← CStarRing.norm_star_mul_self]; exact h.isProj'.norm_le

theorem nonneg_of_τ (h : ∀ y, 0 ≤ y → 0 ≤ τ (y * x)) : 0 ≤ x := by
  refine nonneg_of_tr (ext_τ fun z => ?_) fun y p => (h y p).1
  have : τ ∘ₗ LinearMap.mulRight ℂ (star x) = τ ∘ₗ LinearMap.mulRight ℂ x := LinearMap.ext_on CStarAlgebra.span_nonneg fun y (p : 0 ≤ y) => by
    simpa [← τ_star, p.star_eq, τ_comm (star x)] using (h y p).star_eq
  exact LinearMap.congr_fun this z

class IsVonNeumannSubalgebra (B : StarSubalgebra ℂ N) : Prop where
  mem {a : ℕ → N} {x} : Conv atTop a x → (∀ n, a n ∈ B) → x ∈ B

instance : IsVonNeumannSubalgebra (⊤ : StarSubalgebra ℂ N) := ⟨fun _ _ => trivial⟩

section
variable [IsVonNeumannSubalgebra B]

instance IsVonNeumannSubalgebra.isClosed : IsClosed (B : Set N) := IsSeqClosed.isClosed fun _ _ m t => IsVonNeumannSubalgebra.mem (.of_tendsto t) m

theorem mem_of_closure (h : toL2 x ∈ closure (toL2 '' B)) : x ∈ B := by
  obtain ⟨v, m, t⟩ := mem_closure_iff_seq_limit.1 h
  choose a m e using m
  exact IsVonNeumannSubalgebra.mem (t.congr fun n => (e n).symm) m

theorem Conv.mem {α : Type*} {l : Filter α} [l.NeBot] {a : α → N} (t : Conv l a x) (m : ∀ᶠ i in l, a i ∈ B) : x ∈ B :=
  mem_of_closure (mem_closure_of_tendsto t (m.mono fun _ => Set.mem_image_of_mem _))

theorem IsVonNeumannSubalgebra.cfc (f : ℝ → ℝ) (m : x ∈ B) : cfc f x ∈ B := cfc_mem (𝕜' := ℂ) f m

theorem IsVonNeumannSubalgebra.sqrt (m : x ∈ B) : CFC.sqrt x ∈ B := by
  by_cases p : 0 ≤ x
  · rw [CFC.sqrt_eq_real_sqrt x p, cfcₙ_eq_cfc]; exact IsVonNeumannSubalgebra.cfc _ m
  · rw [CFC.sqrt_of_not_nonneg p]; exact zero_mem B

theorem IsVonNeumannSubalgebra.abs (m : x ∈ B) : CFC.abs x ∈ B := IsVonNeumannSubalgebra.sqrt (mul_mem (star_mem m) m)
theorem IsPolar.mem {v} (h : IsPolar x v) (m : x ∈ B) : v ∈ B := let ⟨_, _, t⟩ := h.conv; IsVonNeumannSubalgebra.mem t fun _ => mul_mem m (IsVonNeumannSubalgebra.cfc _ (IsVonNeumannSubalgebra.abs m))
theorem supp_mem (m : x ∈ B) : supp x ∈ B := let ⟨_, h⟩ := exists_polar x; h.mul_star ▸ mul_mem (h.mem m) (star_mem (h.mem m))

theorem exists_bounded_mem {v : L2 N} (p : 0 ≤ c) (m : v ∈ closure (toL2 '' B))
    (h : ∀ x ∈ B, ∀ y ∈ B, ‖⟪toL2 (x * y), v⟫_ℂ‖ ≤ c * (‖x‖₂ * ‖y‖₂)) : ∃ a ∈ B, ‖a‖ ≤ c ∧ toL2 a = v := by
  let _ := InnerProductSpace.rclikeToReal ℂ (L2 N)
  have re (a b : L2 N) : ⟪a, b⟫_ℝ = (⟪a, b⟫_ℂ).re := rfl
  let F := (toL2 (N := N)).toLinearMap.restrictScalars ℝ
  have cv : Convex ℝ (toL2 '' {x : N | ‖x‖ ≤ c} ∩ closure (toL2 '' B)) :=
    (Convex.linear_image (by simpa [Metric.closedBall] using convex_closedBall (0 : N) c) F).inter
      ((B.toSubmodule.restrictScalars ℝ).convex.linear_image F).closure
  obtain ⟨w, k, e⟩ := exists_norm_eq_iInf_of_complete_convex (K := toL2 '' {x : N | ‖x‖ ≤ c} ∩ closure (toL2 '' B))
    ⟨toL2 0, ⟨0, by simpa, rfl⟩, subset_closure ⟨0, zero_mem B, rfl⟩⟩ ((isClosed_ball c).inter isClosed_closure).isComplete cv v
  rw [norm_eq_iInf_iff_real_inner_le_zero cv k] at e
  have key : closure (toL2 '' B) ⊆ {u | ⟪u, v⟫_ℝ ≤ ⟪v - w, w⟫_ℝ + ‖u - (v - w)‖ * (‖(1 : N)‖₂ * c)} := by
    refine closure_minimal ?_ (isClosed_le (by fun_prop) (by fun_prop))
    rintro _ ⟨y, m, rfl⟩
    obtain ⟨u, q⟩ := exists_polar y
    have n : ‖(c : ℂ) • u‖ ≤ c := by grw [norm_smul, q.norm_le]; simp [abs_of_nonneg p]
    have h₁ := e _ ⟨⟨_, n, rfl⟩, subset_closure ⟨_, B.smul_mem (q.mem m) c, rfl⟩⟩
    have h₂ := (real_inner_le_norm (toL2 y - (v - w)) (toL2 ((c : ℂ) • u)))
    grw [norm_toL2, nrm_le, n] at h₂
    swap; simp
    have s := CFC.sqrt_mul_sqrt_self _ (CFC.abs_nonneg y)
    have h₃ := (Complex.re_le_norm _).trans (h _ (mul_mem (q.mem m) (IsVonNeumannSubalgebra.sqrt (IsVonNeumannSubalgebra.abs m))) _ (IsVonNeumannSubalgebra.sqrt (IsVonNeumannSubalgebra.abs m)))
    have := nrm_nonneg (CFC.sqrt (CFC.abs y))
    grw [mul_assoc, s, q.mul_abs, nrm_mul_le, q.norm_le, one_mul, ← sq, nrm_sq, (CFC.sqrt_nonneg _).star_eq, s, ← re] at h₃
    have h₄ : ⟪toL2 y, toL2 ((c : ℂ) • u)⟫_ℝ = c * tr (CFC.abs y) := by rw [real_inner_comm, re, inner_toL2]; simp [q.star_mul, tr_def]
    rw [inner_sub_right] at h₁; rw [inner_sub_left] at h₂
    rw [Set.mem_ofPred_eq]; linarith
  have := key ((B.toSubmodule.map (toL2 (N := N)).toLinearMap).topologicalClosure.sub_mem m k.2)
  rw [Set.mem_ofPred_eq, sub_self, norm_zero, zero_mul, add_zero, ← sub_nonpos, ← inner_sub_right, real_inner_self_nonpos, sub_eq_zero] at this
  obtain ⟨⟨a, n, rfl⟩, k⟩ := k
  exact ⟨a, mem_of_closure k, n, this.symm⟩

end

theorem exists_bounded {v : L2 N} (p : 0 ≤ c) (h : ∀ x, ‖rmul x v‖ ≤ c * ‖x‖₂) : ∃ a, ‖a‖ ≤ c ∧ toL2 a = v := by
  refine (exists_bounded_mem (B := ⊤) p (by simpa using denseRange_toL2 v) fun x _ y _ => ?_).imp fun _ => And.right
  rw [← rmul_toL2, ← star_star y, ← inner_rmul]
  grw [norm_inner_le_norm, h, norm_toL2]; simp [mul_left_comm]

theorem exists_density_of_bound (φ : N →ₗ[ℂ] ℂ) (p : 0 ≤ c) (h : ∀ x y, ‖φ (x * y)‖ ≤ c * (‖x‖₂ * ‖y‖₂)) : ∃ a, ‖a‖ ≤ c ∧ ∀ y, φ y = τ (a * y) := by
  obtain ⟨F, e⟩ := exists_extend φ (c := c * ‖(1 : N)‖₂) fun y => by simpa [mul_assoc] using h 1 y
  obtain ⟨a, -, n, k⟩ := exists_bounded_mem (B := ⊤) (v := (InnerProductSpace.toDual ℂ _).symm F) p (by simpa using denseRange_toL2 _)
    fun x _ y _ => by rw [norm_inner_symm, InnerProductSpace.toDual_symm_apply, e]; exact h x y
  exact ⟨star a, by simpa, fun y => by rw [← inner_toL2, k, InnerProductSpace.toDual_symm_apply, e]⟩

theorem exists_density (φ : N →ₗ[ℂ] ℂ) (h : ∀ y, 0 ≤ y → 0 ≤ φ y) (k : ∀ y, 0 ≤ y → φ y ≤ τ (x * y)) : ∃ a, 0 ≤ a ∧ a ≤ x ∧ ∀ y, φ y = τ (a * y) := by
  have b (y : N) : ‖φ (star y * y)‖ ≤ ‖x‖ * ‖y‖₂ ^ 2 := by
    have := nrm_nonneg y
    grw [CStarAlgebra.norm_le_norm_of_le_of_nonneg (k _ (star_mul_self_nonneg y)) (h _ (star_mul_self_nonneg y)), ← mul_assoc, norm_τ_mul_le,
      nrm_mul_le, nrm_star, sq, mul_assoc]
  obtain ⟨a, -, e⟩ := exists_density_of_bound φ (norm_nonneg x) fun y z => by
    let f : N →ₚ[ℂ] ℂ := .mk₀ φ h
    have : ‖φ (star (star y) * z)‖ ≤ √(φ (star (star y) * star y)).re * √(φ (star z * z)).re :=
      norm_inner_le_norm (𝕜 := ℂ) (f.toPreGNS (star y)) (f.toPreGNS z)
    grw [Complex.re_le_norm, Complex.re_le_norm, b, b] at this
    simpa [mul_mul_mul_comm] using this
  exact ⟨a, nonneg_of_τ fun y p => by rw [τ_comm, ← e]; exact h y p,
    sub_nonneg.1 (nonneg_of_τ fun y p => by simpa [mul_sub, e, τ_comm y] using k y p), e⟩

variable (B) [IsVonNeumannSubalgebra B]

theorem exists_expect (x : N) : ∃ a ∈ B, ‖a‖ ≤ ‖x‖ ∧ ∀ z ∈ B, τ (z * a) = τ (z * x) := by
  let V := (B.toSubmodule.map (toL2 (N := N)).toLinearMap).topologicalClosure
  have e z (m : z ∈ B) : ⟪toL2 z, V.starProjection (toL2 x)⟫_ℂ = τ (star z * x) := by
    rw [← V.inner_starProjection_left_eq_right, (V.starProjection_eq_self_iff (v := toL2 z)).2 (subset_closure ⟨z, m, rfl⟩), inner_toL2]
  obtain ⟨a, m, n, k⟩ := exists_bounded_mem (B := B) (norm_nonneg x) (V.starProjection_apply_mem (toL2 x)) fun y m z m' => by
    have := nrm_nonneg z
    grw [e _ (mul_mem m m'), star_mul, mul_assoc, norm_τ_mul_le, nrm_star, nrm_mul_le', nrm_star]; exact le_of_eq (by ring)
  exact ⟨a, m, n, fun z m => by simpa [← k, inner_toL2] using e _ (star_mem m)⟩

variable {B} in
omit [IsVonNeumannSubalgebra B] in
theorem ext_mem (m : x ∈ B) (m' : y ∈ B) (h : ∀ z ∈ B, τ (z * x) = τ (z * y)) : x = y :=
  sub_eq_zero.1 (not_not.1 fun k => (τ_pos k).ne' (by rw [mul_sub, map_sub, h _ (star_mem (sub_mem m m')), sub_self]))

theorem exists_expectation : ∃ E : N →L[ℂ] N, ∀ x, E x ∈ B ∧ ‖E x‖ ≤ ‖x‖ ∧ ∀ z ∈ B, τ (z * E x) = τ (z * x) := by
  choose E m n e using exists_expect B
  exact ⟨LinearMap.mkContinuous ⟨⟨E, fun x y => ext_mem (m _) (add_mem (m _) (m _)) (by simp +contextual [e, mul_add])⟩,
    fun r x => ext_mem (m _) (B.smul_mem (m _) _) (by simp +contextual [e])⟩ 1 (by simpa using n), fun x => ⟨m x, n x, e x⟩⟩

def expect : N →L[ℂ] N := (exists_expectation B).choose

@[simp] theorem expect_mem (x : N) : expect B x ∈ B := ((exists_expectation B).choose_spec x).1
theorem norm_expect_le (x : N) : ‖expect B x‖ ≤ ‖x‖ := ((exists_expectation B).choose_spec x).2.1

variable {B}

theorem τ_mul_expect (m : z ∈ B) (x : N) : τ (z * expect B x) = τ (z * x) := ((exists_expectation B).choose_spec x).2.2 z m
theorem τ_expect_mul (m : z ∈ B) (x : N) : τ (expect B x * z) = τ (x * z) := by rw [τ_comm, τ_mul_expect m, τ_comm]
theorem tr_mul_expect (m : z ∈ B) (x : N) : tr (z * expect B x) = tr (z * x) := congrArg Complex.re (τ_mul_expect m x)
theorem tr_expect_mul (m : z ∈ B) (x : N) : tr (expect B x * z) = tr (x * z) := congrArg Complex.re (τ_expect_mul m x)
@[simp] theorem τ_expect (x : N) : τ (expect B x) = τ x := by simpa using τ_mul_expect (one_mem B) x
@[simp] theorem tr_expect (x : N) : tr (expect B x) = tr x := by simp [tr_def]
theorem expect_eq (m : y ∈ B) (h : ∀ z ∈ B, τ (z * x) = τ (z * y)) : expect B x = y := ext_mem (by simp) m fun z k => by rw [τ_mul_expect k, h z k]
theorem expect_of_mem (m : x ∈ B) : expect B x = x := expect_eq m fun _ _ => rfl
@[simp] theorem expect_one : expect B 1 = 1 := expect_of_mem (one_mem B)
@[simp] theorem expect_algebraMap (r : ℝ) : expect B (algebraMap ℝ N r) = algebraMap ℝ N r := by simp [Algebra.algebraMap_eq_smul_one]

theorem expect_mul_left (m : y ∈ B) (x : N) : expect B (y * x) = y * expect B x :=
  expect_eq (mul_mem m (by simp)) fun z k => by simp only [← mul_assoc, τ_mul_expect (mul_mem k m)]

theorem expect_star (x : N) : expect B (star x) = star (expect B x) :=
  expect_eq (star_mem (by simp)) fun z k => star_injective (by simp [← τ_star, τ_expect_mul (star_mem k)])

theorem expect_mul_right (m : y ∈ B) (x : N) : expect B (x * y) = expect B x * y :=
  star_injective (by simp only [← expect_star, star_mul, expect_mul_left (star_mem m)])

theorem expect_nonneg (p : 0 ≤ x) : 0 ≤ expect B x := by
  have s : IsSelfAdjoint (expect B x) := by rw [IsSelfAdjoint, ← expect_star, p.star_eq]
  have := tr_mul_nonneg (CFC.negPart_nonneg (expect B x)) p
  rw [← tr_mul_expect (B := B) (by rw [CFC.negPart_def, cfcₙ_eq_cfc]; exact IsVonNeumannSubalgebra.cfc _ (by simp))] at this
  generalize expect B x = a at *
  nth_rw 2 [← CFC.posPart_sub_negPart a] at this
  rw [← CFC.negPart_eq_zero_iff a, ← nrm_eq_zero, ← sq_nonpos_iff, nrm_sq, (CFC.negPart_nonneg a).star_eq]
  simpa [mul_sub] using this

@[gcongr] theorem expect_mono (h : x ≤ y) : expect B x ≤ expect B y := by simpa using expect_nonneg (B := B) (sub_nonneg.2 h)

theorem nrm_sub_expect (x : N) : ‖x - expect B x‖₂ ^ 2 = ‖x‖₂ ^ 2 - ‖expect B x‖₂ ^ 2 := by
  simp [nrm_sq, mul_sub, sub_mul, ← tr_mul_expect (star_mem (expect_mem B x)) x, ← tr_expect_mul (expect_mem B x) (star x), expect_star]

theorem nrm_expect_le (x : N) : ‖expect B x‖₂ ≤ ‖x‖₂ :=
  (sq_le_sq₀ (by simp) (by simp)).1 (by linarith [nrm_sub_expect (B := B) x, sq_nonneg ‖x - expect B x‖₂])

protected theorem Conv.expect {α : Type*} {l : Filter α} {a : α → N} (t : Conv l a x) : Conv l (fun i => expect B (a i)) (expect B x) :=
  conv_iff.2 (squeeze_zero (by simp) (fun i => by rw [← map_sub]; exact nrm_expect_le _) (conv_iff.1 t))

theorem expect_expect {B' : StarSubalgebra ℂ N} [IsVonNeumannSubalgebra B'] (l : B ≤ B') (x : N) : expect B (expect B' x) = expect B x :=
  expect_eq (by simp) fun z m => by rw [τ_mul_expect m, τ_mul_expect (l m)]

end GaussianFoundations.Existence
