import GaussianModel.Foundations.Existence.Defs

noncomputable section
namespace GaussianFoundations.Existence
open Filter Finset
variable {V W U α : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U] {D E : ℕ} {f g : ℂ → V}

theorem generic_ne {X : Type*} (a : X) : ∀ᵍ t, t ≠ a := cocountable_le_cofinite (eventually_cofinite_ne a)

theorem generic_eval {q : Polynomial ℂ} (h : q ≠ 0) : ∀ᵍ t, q.eval t ≠ 0 := cocountable_le_cofinite (Polynomial.eventually_cofinite_not_isRoot h)

theorem coeff_eq_zero {n : ℕ} {a : Fin n → V} {Z : Finset ℂ} (c : n ≤ #Z) (h : ∀ t ∈ Z, ∑ i : Fin n, t ^ i.1 • a i = 0) : a = 0 := by
  obtain ⟨z⟩ : Nonempty (Fin n ↪ Z) := Function.Embedding.nonempty_of_card_le (by simpa)
  refine funext fun i => (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_
  exact congrFun (Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (v := fun i => φ (a i)) (Subtype.val_injective.comp z.injective)
    fun j => by simpa using congrArg φ (h _ (z j).2)) i

theorem isPoly_iff : IsPoly D f ↔ ∃ a : Fin (D + 1) → V, ∀ t, f t = ∑ i, t ^ i.1 • a i :=
  ⟨fun ⟨a, e⟩ => ⟨fun i => a i, fun t => by rw [e, sum_range]⟩, fun ⟨a, e⟩ => ⟨fun i => a (Fin.ofNat _ i), fun t => by simp [e, sum_range]⟩⟩

namespace IsPoly

theorem congr (h : IsPoly D f) (e : ∀ t, f t = g t) : IsPoly D g := funext e ▸ h
theorem monomial {i : ℕ} (l : i ≤ D) (v : V) : IsPoly D fun t => t ^ i • v := ⟨fun j => if j = i then v else 0, by simp [l]⟩
@[simp] theorem const (v : V) : IsPoly D fun _ => v := by simpa using monomial D.zero_le v
theorem id : IsPoly 1 fun t : ℂ => t := by simpa using monomial (le_refl 1) (1 : ℂ)
theorem map {F : Type*} [FunLike F V W] [LinearMapClass F ℂ V W] (h : IsPoly D f) (φ : F) : IsPoly D fun t => φ (f t) :=
  let ⟨a, e⟩ := h; ⟨fun i => φ (a i), by simp [e]⟩
theorem add (h : IsPoly D f) (k : IsPoly D g) : IsPoly D fun t => f t + g t :=
  let ⟨a, e⟩ := h; let ⟨b, e'⟩ := k; ⟨a + b, by simp [e, e', sum_add_distrib]⟩
theorem const_smul (h : IsPoly D f) (c : ℂ) : IsPoly D fun t => c • f t := h.map (c • .id : V →ₗ[ℂ] V)
theorem neg (h : IsPoly D f) : IsPoly D fun t => -f t := by simpa using h.const_smul (-1)
theorem sub (h : IsPoly D f) (k : IsPoly D g) : IsPoly D fun t => f t - g t := by simpa only [sub_eq_add_neg] using h.add k.neg

theorem sum {s : Finset α} {f : α → ℂ → V} (h : ∀ a ∈ s, IsPoly D (f a)) : IsPoly D fun t => ∑ a ∈ s, f a t :=
  (sum_induction f (IsPoly D) (fun _ _ => add) (const 0) h).congr fun _ => sum_apply ..

@[elab_as_elim] theorem induction {p : (ℂ → V) → Prop} (h : IsPoly D f) (monomial : ∀ i ≤ D, ∀ v : V, p fun t => t ^ i • v)
    (add : ∀ f g, p f → p g → p fun t => f t + g t) : p f := by
  obtain ⟨a, e⟩ := h
  convert sum_induction_nonempty (fun i (t : ℂ) => t ^ i • a i) p add nonempty_range_add_one fun i m => monomial i (mem_range_succ_iff.1 m) _
  ext; simp [e]

theorem mono (h : IsPoly D f) (l : D ≤ E) : IsPoly E f := h.induction (fun _ m => monomial (m.trans l)) fun _ _ => add

theorem bilin (h : IsPoly D f) {g : ℂ → W} (k : IsPoly E g) (B : V →ₗ[ℂ] W →ₗ[ℂ] U) : IsPoly (D + E) fun t => B (f t) (g t) := by
  obtain ⟨a, e⟩ := h; obtain ⟨b, e'⟩ := k
  refine (sum fun j n => sum fun i m => monomial (add_le_add (mem_range_succ_iff.1 m) (mem_range_succ_iff.1 n)) (B (a i) (b j))).congr fun t => ?_
  simp [e, e', smul_sum, smul_smul, pow_add, mul_comm]

theorem smul {c : ℂ → ℂ} (h : IsPoly D c) (k : IsPoly E f) : IsPoly (D + E) fun t => c t • f t := h.bilin k (.lsmul ℂ V)
theorem eval (q : Polynomial ℂ) : IsPoly q.natDegree fun t => q.eval t := ⟨q.coeff, fun t => by simp [q.eval_eq_sum_range, mul_comm]⟩

theorem eq_zero (h : IsPoly D f) {Z : Finset ℂ} (c : D < #Z) (z : ∀ t ∈ Z, f t = 0) (t) : f t = 0 := by
  obtain ⟨a, e⟩ := isPoly_iff.1 h
  simp [e, coeff_eq_zero c fun t m => (e t).symm.trans (z t m)]

theorem eq_of_frequently (h : IsPoly D f) (k : IsPoly E g) (e : ∃ᶠ t in cofinite, f t = g t) (t) : f t = g t := by
  obtain ⟨Z, l, c⟩ := (frequently_cofinite_iff_infinite.1 e).exists_subset_card_eq (D + E + 1)
  exact sub_eq_zero.1 (((h.mono (D.le_add_right E)).sub (k.mono (by omega))).eq_zero (Z := Z) (by omega) (fun t m => sub_eq_zero.2 (l m)) t)

theorem eq_of_generic (h : IsPoly D f) (k : IsPoly E g) (e : ∀ᵍ t, f t = g t) (t) : f t = g t :=
  h.eq_of_frequently k (e.frequently.filter_mono cocountable_le_cofinite) t

theorem exists_div (h : IsPoly (D + 1) f) (z : ℂ) : ∃ g, IsPoly D g ∧ ∀ t, f t - f z = (t - z) • g t := by
  refine h.induction (fun i l v => ?_) fun f g ⟨a, p, e⟩ ⟨b, q, e'⟩ => ⟨_, p.add q, fun t => by rw [smul_add, ← e, ← e']; exact add_sub_add_comm ..⟩
  refine ⟨_, sum (s := range i) fun j m => monomial (i := j) (by grind) (z ^ (i - 1 - j) • v), fun t => ?_⟩
  simp only [smul_smul, ← sum_smul, ← sub_smul]; rw [mul_comm, geom_sum₂_mul]

section
variable {R : Type*} [Ring R] [Algebra ℂ R] {f g : ℂ → R}

theorem mul (h : IsPoly D f) (k : IsPoly E g) : IsPoly (D + E) fun t => f t * g t := h.bilin k (.mul ℂ R)
theorem mul_const (h : IsPoly D f) (x : R) : IsPoly D fun t => f t * x := h.map (LinearMap.mulRight ℂ x)
theorem const_mul (h : IsPoly D f) (x : R) : IsPoly D fun t => x * f t := h.map (LinearMap.mulLeft ℂ x)

theorem pow (h : IsPoly D f) (n : ℕ) : IsPoly (n * D) fun t => f t ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simpa only [add_one_mul, pow_succ] using ih.mul h

theorem list_prod {l : List α} {f : α → ℂ → R} (h : ∀ a ∈ l, IsPoly D (f a)) : IsPoly (l.length * D) fun t => (l.map (f · t)).prod := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.forall_mem_cons] at h; simpa [add_one_mul, add_comm D] using h.1.mul (ih h.2)

theorem matrix_mul {ι κ μ : Type*} [Fintype κ] {f : ℂ → Matrix ι κ R} {g : ℂ → Matrix κ μ R} (h : IsPoly D f) (k : IsPoly E g) :
    IsPoly (D + E) fun t => f t * g t := h.bilin k (mulLinearMap ℂ)

end

theorem _root_.GaussianFoundations.Existence.isPoly_matrix {ι κ : Type*} {f : ℂ → Matrix ι κ V} : IsPoly D f ↔ ∀ i j, IsPoly D fun t => f t i j :=
  ⟨fun h i j => h.map (Matrix.entryLinearMap ℂ V i j), fun h => by
    choose a e using h
    exact ⟨fun n => .of fun i j => a i j n, fun t => by ext; simp [Matrix.sum_apply, ← e]⟩⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {f : ℂ → V}

theorem analyticAt (h : IsPoly D f) (t) : AnalyticAt ℂ f t := h.induction (by intros; fun_prop) fun _ _ => .add
theorem differentiable (h : IsPoly D f) : Differentiable ℂ f := fun t => (h.analyticAt t).differentiableAt
theorem continuous (h : IsPoly D f) : Continuous f := h.differentiable.continuous

theorem growth (h : IsPoly D f) : ∃ C, ∀ t, ‖f t‖ ≤ C * (1 + ‖t‖) ^ D := by
  refine h.induction (fun i l v => ⟨‖v‖, fun t => ?_⟩) fun f g ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, fun t => by grw [norm_add_le, p, q, add_mul]⟩
  rw [norm_smul, norm_pow, mul_comm]; gcongr _ * ?_; exact pow_le_pow_left₀ (by simp) (by simp) i |>.trans (pow_le_pow_right₀ (a := 1 + ‖t‖) (by simp) l)

end IsPoly

variable {N : Type} [TracialVonNeumannAlgebra N] {f g : ℂ → N}

theorem IsPoly.isFraction (h : IsPoly D f) : IsFraction D f := ⟨f, 1, h, by simp⟩

namespace IsFraction

@[simp] theorem const (x : N) : IsFraction D fun _ => x := (IsPoly.const x).isFraction
theorem mono (h : IsFraction D f) (l : D ≤ E) : IsFraction E f := let ⟨p, q, h, e⟩ := h; ⟨p, q, h.mono l, e⟩

theorem mul (h : IsFraction D f) (k : IsFraction E g) : IsFraction (D + E) fun t => f t * g t :=
  let ⟨_, _, h, n, e⟩ := h; let ⟨_, _, k, n', e'⟩ := k; ⟨_, _, h.mul k, mul_ne_zero n n', by simp [e, e', smul_smul]⟩

theorem map {N' : Type} [TracialVonNeumannAlgebra N'] {F : Type*} [FunLike F N N'] [LinearMapClass F ℂ N N'] (h : IsFraction D f) (φ : F) :
    IsFraction D fun t => φ (f t) := let ⟨_, q, h, n, e⟩ := h; ⟨_, q, h.map φ, n, by simp [e]⟩

theorem exists_poly (h : IsFraction D f) : ∃ p : ℂ → N, IsPoly D p ∧ ∀ᵍ t, ∃ c : ℂ, c ≠ 0 ∧ f t = c • p t :=
  let ⟨p, _, h, n, e⟩ := h; ⟨p, h, (generic_eval n).mono fun t n => ⟨_, inv_ne_zero n, e t⟩⟩

end IsFraction
end GaussianFoundations.Existence
