import GaussianModel.Foundations.Existence.VonNeumannAlgebra.PolarDecomposition

noncomputable section
namespace GaussianFoundations.Existence.Model
open Filter Topology Submodule Function
open scoped InnerProductSpace ComplexOrder
variable {N M : Type} [TracialVonNeumannAlgebra N] [TracialVonNeumannAlgebra M] {r s t : Set N} {x y z : N} {a : ℕ → N}

abbrev hilbert (s : Set N) : Submodule ℂ (L2 N) := ((span ℂ s).map (toL2 (N := N)).toLinearMap).topologicalClosure

def Spans (s : Set N) (x : N) : Prop := toL2 x ∈ hilbert s

theorem spans_iff_closure : Spans s x ↔ toL2 x ∈ closure (toL2 '' (span ℂ s : Set N)) := .rfl
theorem spans_iff : Spans s x ↔ ∀ ε > 0, ∃ y ∈ span ℂ s, ‖x - y‖₂ < ε := by simp [spans_iff_closure, Metric.mem_closure_iff, dist_toL2]

namespace Spans

theorem mem (h : x ∈ s) : Spans s x := spans_iff_closure.2 (subset_closure ⟨x, subset_span h, rfl⟩)
theorem zero : Spans s 0 := by simp [Spans]
theorem add (h : Spans s x) (k : Spans s y) : Spans s (x + y) := by rw [Spans, map_add]; exact add_mem h k
theorem smul (c : ℂ) (h : Spans s x) : Spans s (c • x) := by rw [Spans, _root_.map_smul]; exact smul_mem _ c h
theorem conv (h : ∀ n, Spans s (a n)) (k : Conv atTop a x) : Spans s x := (isClosed_topologicalClosure _).mem_of_tendsto k (.of_forall h)

@[elab_as_elim] theorem induction {p : N → Prop} (h : Spans s x) (mem : ∀ x ∈ s, p x) (zero : p 0) (add : ∀ x y, p x → p y → p (x + y))
    (smul : ∀ (c : ℂ) x, p x → p (c • x)) (conv : ∀ (a : ℕ → N) x, (∀ n, p (a n)) → Conv atTop a x → p x) : p x := by
  obtain ⟨v, m, t⟩ := mem_closure_iff_seq_limit.1 (spans_iff_closure.1 h)
  choose a m e using m
  exact conv a x (fun n => span_induction mem zero (fun x y _ _ => add x y) (fun c x _ => smul c x) (m n)) (by simpa [Conv, e])

theorem map (h : Spans s x) {t : Set M} (f : N →ₗ[ℂ] M) (c : ∀ (a : ℕ → N) x, Conv atTop a x → Conv atTop (fun n => f (a n)) (f x))
    (k : ∀ x ∈ s, Spans t (f x)) : Spans t (f x) :=
  h.induction k (by simpa using zero) (fun _ _ h k => by simpa using h.add k) (fun c _ h => by simpa using h.smul c) fun a x h t => conv h (c a x t)

theorem trans (h : Spans s x) (k : ∀ x ∈ s, Spans t x) : Spans t x := h.map .id (fun _ _ => id) k
theorem mono (h : Spans s x) (l : s ⊆ t) : Spans t x := h.trans fun _ m => mem (l m)

theorem conj (h : Spans s x) (y z) (k : ∀ x ∈ s, Spans t (y * x * z)) : Spans t (y * x * z) :=
  h.map (.mulLeftRight ℂ (y, z)) (fun _ _ t => (t.const_mul y).mul_const z) k

theorem mul (h : Spans s x) (k : Spans t y) (m : ∀ x ∈ s, ∀ y ∈ t, x * y ∈ r) : Spans r (x * y) :=
  h.map (.mulRight ℂ y) (fun _ _ t => t.mul_const y) fun x h => k.map (.mulLeft ℂ x) (fun _ _ t => t.const_mul x) fun y k => mem (m x h y k)

protected theorem star (h : Spans s x) (k : ∀ x ∈ s, star x ∈ s) : Spans s (star x) :=
  h.induction (fun x m => mem (k x m)) (by simpa using zero) (fun _ _ h k => by simpa using h.add k) (fun c _ h => by simpa using h.smul _)
    fun _ _ h t => conv h t.star

theorem commute (h : Spans s x) (k : ∀ x ∈ s, Commute y x) : Commute y x :=
  h.induction k (.zero_right _) (fun _ _ => .add_right) (fun c _ h => h.smul_right c) fun _ _ h t => (t.const_mul y).eq (t.mul_const y) (.of_forall h)

theorem τ_eq (h : Spans s x) (k : ∀ x ∈ s, τ (y * x) = τ (z * x)) : τ (y * x) = τ (z * x) :=
  h.induction k (by simp) (by simp +contextual [mul_add]) (by simp +contextual) fun _ _ h t =>
    tendsto_nhds_unique ((t.const_mul y).τ.congr h) (t.const_mul z).τ

theorem square (l : r ⊆ t) (g : ∀ x ∈ s, ∃ y, Spans r y ∧ ∀ w ∈ t, τ (star x * w) = τ (star y * w)) (h : Spans s y) (k : Spans t z)
    (o : ∀ w ∈ t, τ (star y * w) = τ (star z * w)) : Spans r z := by
  have P {y z} (k : Spans t z) (o : ∀ w ∈ t, τ (star y * w) = τ (star z * w)) : (hilbert t).starProjection (toL2 y) = toL2 z := by
    refine eq_starProjection_of_mem_orthogonal k ?_
    rw [orthogonal_closure, mem_orthogonal']
    rintro _ ⟨w, m, rfl⟩
    simp [inner_sub_left, inner_toL2, τ_eq (spans_iff_closure.2 (subset_closure ⟨w, m, rfl⟩)) o]
  rw [Spans, ← P k o]
  refine h.induction (fun x m => ?_) (by simp) (fun _ _ h k => by simpa using add_mem h k) (fun c _ h => by simpa using smul_mem _ c h) fun a x h t =>
    (isClosed_topologicalClosure _).mem_of_tendsto (((ContinuousLinearMap.continuous _).tendsto _).comp t) (.of_forall h)
  obtain ⟨y, k, o⟩ := g x m
  rwa [P (k.mono l) o]

end Spans

theorem exists_subalgebra {B : Type} [CStarAlgebra B] (S : StarSubalgebra ℂ B) (c : IsClosed (S : Set B)) :
    ∃ (N : Type) (_ : CStarAlgebra N) (i : N →⋆ₐ[ℂ] B), Injective i ∧ ∀ x, x ∈ S ↔ ∃ y, i y = x :=
  ⟨S, inferInstance, S.subtype, Subtype.val_injective, fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, e⟩ => e ▸ y.2⟩⟩

theorem exists_tracial (S : StarSubalgebra ℂ M) (c : ∀ (a : ℕ → M) x, (∀ n, a n ∈ S) → Conv atTop a x → x ∈ S) :
    ∃ (N : Type) (_ : TracialVonNeumannAlgebra N) (i : N →⋆ₐ[ℂ] M), (∀ x, τ (i x) = τ x) ∧ ∀ x, x ∈ S ↔ ∃ y, i y = x := by
  obtain ⟨N, _, i, j, m⟩ := exists_subalgebra S (IsSeqClosed.isClosed fun a x h t => c a x h (.of_tendsto t))
  let _ := CStarAlgebra.spectralOrder N
  have _ := CStarAlgebra.spectralOrderedRing N
  refine ⟨N, { τ := τ ∘ₗ i.toLinearMap, τ_comm x y := ?_, τ_pos := fun h => ?_, ball_complete a B t := ?_ }, i, fun _ => rfl, m⟩
  · simpa using τ_comm _ _
  · simpa [map_star] using τ_pos ((map_ne_zero_iff i j).2 h)
  · obtain ⟨x, t⟩ := TracialVonNeumannAlgebra.ball_complete (fun n => i (a n)) (fun n => (NonUnitalStarAlgHom.norm_apply_le i _).trans (B n)) (by simpa [map_star] using t)
    obtain ⟨y, rfl⟩ := (m x).1 (c _ x (fun n => (m _).2 ⟨a n, rfl⟩) (conv_iff.2 (tendsto_τ_iff.1 t)))
    exact ⟨y, by simpa [map_star] using t⟩

theorem injective_of_τ {i : N →⋆ₐ[ℂ] M} (e : ∀ x, τ (i x) = τ x) : Injective i :=
  (injective_iff_map_eq_zero i).2 fun x h => by rw [← nrm_eq_zero, ← nrm_map e, h, nrm_zero]

variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]

theorem exists_factor (π : A →⋆ₐ[ℂ] N) (s : Surjective π) (f : A →⋆ₐ[ℂ] M) (e : ∀ a, τ (f a) = τ (π a)) : ∃ F : N →⋆ₐ[ℂ] M, ∀ a, F (π a) = f a := by
  have n (a) : ‖f a‖₂ = ‖π a‖₂ := by simp only [tracialL2Norm, tr_def, ← map_star, ← map_mul, e]
  obtain ⟨F, k⟩ : ∃ F : N → M, ∀ a, F (π a) = f a :=
    ⟨fun x => f (surjInv s x), fun a => by simpa [surjInv_eq, sub_eq_zero] using n (surjInv s (π a) - a)⟩
  refine ⟨{ toFun := F, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_, commutes' c := ?_, map_star' := ?_ }, k⟩
  · simpa using k 1
  · exact s.forall₂.2 fun a b => by simpa [k] using k (a * b)
  · simpa using k 0
  · exact s.forall₂.2 fun a b => by simpa [k] using k (a + b)
  · simpa [AlgHomClass.commutes] using k (algebraMap ℂ A c)
  · exact s.forall.2 fun a => by simpa [k, map_star] using k (star a)

theorem exists_lift (i : N →⋆ₐ[ℂ] M) (j : Injective i) (f : A →⋆ₐ[ℂ] M) (h : ∀ a, ∃ x, i x = f a) : ∃ F : A →⋆ₐ[ℂ] N, ∀ a, i (F a) = f a := by
  choose F k using h
  refine ⟨{ toFun := F, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_, commutes' := ?_, map_star' := ?_ }, k⟩ <;>
    intros <;> apply j <;> simp [k, map_star, AlgHomClass.commutes]

theorem exists_action {G : Type} [Group G] (F : G → N →⋆ₐ[ℂ] N) (one : ∀ x, F 1 x = x) (mul : ∀ g h x, F (g * h) x = F g (F h x)) :
    ∃ m : G →* N ≃⋆ₐ[ℂ] N, ∀ g x, m g x = F g x :=
  ⟨.mk' (fun g => .ofBijective (F g) (bijective_iff_has_inverse.2 ⟨F g⁻¹, fun x => by simp [← mul, one], fun x => by simp [← mul, one]⟩))
    fun g h => StarAlgEquiv.ext (mul g h), fun _ _ => rfl⟩

end GaussianFoundations.Existence.Model
