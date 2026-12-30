import PCurvature.TraceFormula.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

namespace PCurvatureTheory.Trace.Nuclear

variable {K E F α β γ : Type*} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F] [Fintype α] [Fintype β] [Fintype γ]
  {M N : Submodule K E}

theorem trace_zero (φ : α → E →ₗ[K] K) (u : α → E) (h : ∀ b, ∑ a, φ a (u b) • u a = 0) : ∑ a, φ a (u a) = 0 := by
  classical
  refine (Matrix.isNilpotent_trace_of_isNilpotent (M := .of fun a b => φ a (u b)) ⟨2, ?_⟩).eq_zero
  ext a b
  simpa [sq, Matrix.mul_apply, mul_comm] using congrArg (φ a) (h b)

theorem trace_split (φ : α → E →ₗ[K] K) (χ : β → E →ₗ[K] K) (ψ : γ → E →ₗ[K] K) {u : α → E} {v : β → E} {w : γ → E}
    (hu : ∀ a, u a ∈ M) (hv : ∀ a, v a ∈ M) (hw : ∀ a, w a ∈ M) (h : ∀ x ∈ M, ∑ a, φ a x • u a = ∑ a, χ a x • v a + ∑ a, ψ a x • w a) :
    ∑ a, φ a (u a) = ∑ a, χ a (v a) + ∑ a, ψ a (w a) := by
  have m : ∀ b, Sum.elim u (Sum.elim v w) b ∈ M := by simp [*]
  simpa [neg_add_eq_zero] using trace_zero (Sum.elim (-φ) (Sum.elim χ ψ)) (Sum.elim u (Sum.elim v w))
    fun b => by simpa [neg_add_eq_zero] using h _ (m b)

theorem trace_congr (φ : α → E →ₗ[K] K) (χ : β → E →ₗ[K] K) (u : α → E) (v : β → E) (h : ∀ x, ∑ a, φ a x • u a = ∑ a, χ a x • v a) :
    ∑ a, φ a (u a) = ∑ a, χ a (v a) := by
  simpa [neg_add_eq_zero] using trace_zero (Sum.elim (-φ) χ) (Sum.elim u v) fun b => by simp [h]

theorem exists_section (f : F →ₗ[K] E) : ∃ s : E →ₗ[K] F, ∀ x ∈ LinearMap.range f, f (s x) = x := by
  obtain ⟨r, hr⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨s, rfl⟩ := r.exists_extend
  exact ⟨s, fun x hx => congrArg Subtype.val (LinearMap.congr_fun hr ⟨x, hx⟩)⟩

variable {T : Module.End K E} {v : α → E} {B : Matrix α α K}

theorem mem_of_represents (h : Represents T N M v B) (a : α) : v a ∈ M := h.span ▸ Submodule.mem_sup_left (Submodule.subset_span ⟨a, rfl⟩)

theorem row_eq (h : Represents T N M v B) {a : α} {c : α → K} (hc : T (v a) - ∑ b, c b • v b ∈ N) : c = B a :=
  sub_eq_zero.1 (h.free _ (by simpa [sub_smul] using N.sub_mem (h.eq a) hc))

theorem euler {D T₀ T₁ : Module.End K E} (φ : α → E →ₗ[K] K) {e : α → E} (he : ∀ a, e a ∈ M)
    (e₀ : ∀ x ∈ M, ∑ a, φ a (T₀ x) • e a = T₀ x) (e₁ : ∀ x ∈ M, ∑ a, φ a (T₁ x) • e a = T₁ x) (comm : ∀ x, T₁ (D x) = D (T₀ x))
    {v₀ v₁} {B₀ : Matrix β β K} {B₁ : Matrix γ γ K} (h₀ : Represents T₀ ⊥ (M ⊓ LinearMap.ker D) v₀ B₀) (h₁ : Represents T₁ (M.map D) M v₁ B₁) :
    ∑ a, φ a (T₀ (e a)) - ∑ a, φ a (T₁ (e a)) = B₀.trace - B₁.trace := by
  have mD {x} (hx : x ∈ M) : D x ∈ M := h₁.span.le (Submodule.mem_sup_right ⟨x, hx, rfl⟩)
  have m₀ {x} (hx : x ∈ M) : T₀ x ∈ M := e₀ x hx ▸ M.sum_smul_mem _ fun a _ => he a
  have m₁ {x} (hx : x ∈ M) : T₁ x ∈ M := e₁ x hx ▸ M.sum_smul_mem _ fun a _ => he a
  obtain ⟨p₁, s, ms, s₁⟩ : ∃ (p : E →ₗ[K] γ → K) (s : E →ₗ[K] E), (∀ x, s x ∈ M) ∧ ∀ x ∈ M, ∑ a, p x a • v₁ a = x - D (s x) := by
    obtain ⟨l, hl⟩ := exists_section ((Fintype.linearCombination K v₁).coprod (D ∘ₗ M.subtype))
    rw [LinearMap.range_coprod, Fintype.range_linearCombination, LinearMap.range_comp, M.range_subtype, h₁.span] at hl
    exact ⟨.fst _ _ _ ∘ₗ l, M.subtype ∘ₗ .snd _ _ _ ∘ₗ l, fun x => (l x).2.2, fun x hx => eq_sub_of_add_eq (hl x hx)⟩
  obtain ⟨p₀, s₀⟩ : ∃ p : E →ₗ[K] β → K, ∀ x ∈ M, ∑ a, p x a • v₀ a = x - s (D x) := by
    obtain ⟨l, hl⟩ := exists_section (Fintype.linearCombination K v₀)
    rw [Fintype.range_linearCombination, ← sup_bot_eq (Submodule.span ..), h₀.span] at hl
    refine ⟨l ∘ₗ (1 - s * D), fun x hx => hl _ ⟨M.sub_mem hx (ms _), ?_⟩⟩
    have := h₁.free (p₁ (D x)) ⟨_, M.sub_mem hx (ms (D x)), by rw [s₁ _ (mD hx), map_sub]⟩
    simpa [this] using (s₁ _ (mD hx)).symm
  have t₀ := trace_split (φ · ∘ₗ T₀) (fun a => .proj a ∘ₗ p₀ ∘ₗ T₀) (φ · ∘ₗ T₁ ∘ₗ D) he (fun a => (mem_of_represents h₀ a).1)
    (fun a => ms (e a)) fun x hx => by
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, ← s.map_smul, ← map_sum, e₀ x hx, e₁ _ (mD hx), s₀ _ (m₀ hx)]
      simp [comm]
  have t₁ := trace_split (φ · ∘ₗ T₁) (fun a => .proj a ∘ₗ p₁ ∘ₗ T₁) (φ · ∘ₗ T₁) he (mem_of_represents h₁)
    (fun a => mD (ms (e a))) fun x hx => by
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, ← s.map_smul, ← D.map_smul, ← map_sum, e₁ x hx, s₁ _ (m₁ hx), sub_add_cancel]
  have r₀ (a) : p₀ (T₀ (v₀ a)) = B₀ a := row_eq h₀ (by
    simp [s₀ _ (m₀ (mem_of_represents h₀ a).1), ← comm, show D (v₀ a) = 0 from (mem_of_represents h₀ a).2])
  have r₁ (a) : p₁ (T₁ (v₁ a)) = B₁ a := row_eq h₁ ⟨_, ms (T₁ (v₁ a)), by simp [s₁ _ (m₁ (mem_of_represents h₁ a))]⟩
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, r₀, r₁] at t₀ t₁
  rw [t₀, t₁, add_sub_add_right_eq_sub]
  rfl

end PCurvatureTheory.Trace.Nuclear
