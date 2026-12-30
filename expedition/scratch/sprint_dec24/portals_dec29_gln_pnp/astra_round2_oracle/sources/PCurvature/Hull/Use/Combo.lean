import PCurvature.Hull.Use.Defs

noncomputable section
namespace PCurvatureTheory.Hull
open Filter NumberField Module Real

variable {F : Type} [Field F] {T I κ V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {𝓢 : Scale T} {ι : F →+* ℂ}

namespace Combo
variable {S S' : Set V} {r s b : ℝ} {x : V}

theorem nonneg (h : Combo S r x) : 0 ≤ r := by
  induction h <;> first | positivity | linarith

theorem trans (h : Combo S r x) (h' : ∀ y ∈ S, Combo S' s y) (hs : 0 ≤ s) : Combo S' (r * s) x := by
  induction h with
  | zero => simpa using zero
  | mem h => simpa using h' _ h
  | add _ _ a b => simpa [add_mul] using a.add b
  | smul c _ a => simpa [mul_assoc] using a.smul c
  | mono _ le a => exact a.mono (by gcongr)

theorem subset (h : Combo S r x) (le : S ⊆ S') : Combo S' r x := by simpa using h.trans (fun _ h => mem (le h)) zero_le_one

theorem map (h : Combo S r x) (f : V →ₗ[ℂ] V') : Combo (f '' S) r (f x) := by
  induction h with
  | zero => simpa using zero
  | mem h => exact mem ⟨_, h, rfl⟩
  | add _ _ a b => simpa using a.add b
  | smul c _ a => simpa using a.smul c
  | mono _ le a => exact a.mono le

theorem of_image {f : V →ₗ[ℂ] V'} {y} (h : Combo (f '' S) r y) : ∃ x, Combo S r x ∧ f x = y := by
  induction h with
  | zero => exact ⟨0, zero, map_zero f⟩
  | mem h => exact h.imp fun _ => .imp_left mem
  | add _ _ a b => obtain ⟨⟨_, h, rfl⟩, _, h', rfl⟩ := And.intro a b; exact ⟨_, h.add h', map_add ..⟩
  | smul c _ a => obtain ⟨_, a, rfl⟩ := a; exact ⟨_, a.smul c, map_smul ..⟩
  | mono _ le a => exact a.imp fun _ => .imp_left (·.mono le)

theorem sum (s : Finset I) {r : I → ℝ} {x : I → V} (h : ∀ i ∈ s, Combo S (r i) (x i)) : Combo S (∑ i ∈ s, r i) (∑ i ∈ s, x i) := by
  induction s using Finset.cons_induction with
  | empty => exact zero
  | cons i s _ ih => simpa only [Finset.sum_cons] using (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem norm_le {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℂ E] (h : Combo S r x) (f : V →ₗ[ℂ] E) (hb : 0 ≤ b)
    (le : ∀ y ∈ S, ‖f y‖ ≤ b) : ‖f x‖ ≤ r * b := by
  induction h with
  | zero => simp
  | mem h => simpa using le _ h
  | add _ _ a b => rw [map_add, add_mul]; exact norm_add_le_of_le a b
  | smul c _ a => rw [map_smul, norm_smul, mul_assoc]; gcongr
  | mono _ le a => exact a.trans (by gcongr)

theorem shrink (h : Combo S (exp r) x) : (exp (-r) : ℂ) • x ∈ conv S :=
  (h.smul _).mono (by rw [Complex.norm_of_nonneg (exp_nonneg _), ← exp_add]; simp)

theorem multilinear [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] (f : MultilinearMap ℂ V V')
    {S : ∀ i, Set (V i)} {x : ∀ i, V i} (hr : 0 ≤ r) (h : ∀ i, Combo (S i) r (x i)) : Combo (f '' Set.univ.pi S) (r ^ Fintype.card I) (f x) := by
  suffices ∀ (u : Finset I) (x : ∀ i, V i), (∀ i ∈ u, Combo (S i) r (x i)) → (∀ i ∉ u, x i ∈ S i) → Combo (f '' Set.univ.pi S) (r ^ u.card) (f x) from
    this .univ x (fun i _ => h i) (by simp)
  intro u
  induction u using Finset.induction with
  | empty => exact fun x _ h => by simpa using mem (Set.mem_image_of_mem f (Set.mem_univ_pi.2 fun i => h i (by simp)))
  | insert i u hi ih =>
    intro x h h'
    have := ((h i (by simp)).map (f.toLinearMap x i)).trans (S' := f '' Set.univ.pi S) (s := r ^ u.card) ?_ (by positivity)
    · simpa [hi, pow_succ'] using this
    rintro _ ⟨y, hy, rfl⟩
    refine ih (Function.update x i y) (fun j hj => ?_) fun j hj => ?_ <;> obtain rfl | e := eq_or_ne j i
    · contradiction
    · simpa [e] using h j (by simp [hj])
    · simpa
    · simpa [e] using h' j (by simp [hj, e])

end Combo

theorem conv_image (f : V →ₗ[ℂ] V') (S : Set V) : conv (f '' S) = f '' conv S :=
  Set.ext fun _ => ⟨Combo.of_image, fun ⟨_, h, e⟩ => e ▸ Combo.map h f⟩

namespace Near
variable [Fintype κ] {S S' : Set (κ → ℂ)} {Z Z' : Submodule F (κ → F)} {r r' d d' s : ℝ}

theorem mono (h : Near ι S Z r d) (hS : S' ⊆ S) (hZ : Z ≤ Z') (hr : r ≤ r') (hd : d ≤ d') : Near ι S' Z' r' d' :=
  h.imp fun E h => ⟨h.1.trans hd, fun x hx => (h.2 x (hS hx)).imp fun _ h =>
    ⟨sup_le_sup_right (Submodule.span_mono (Set.image_mono hZ)) E h.1, h.2.trans hr⟩⟩

theorem combo (h : Near ι S Z r d) (hr : 0 ≤ r) (h' : ∀ x ∈ S', Combo S s x) : Near ι S' Z (s * r) d := by
  refine h.imp fun E h => ⟨h.1, fun x hx => ?_⟩
  replace hx := h' x hx
  clear h'
  induction hx with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | mem m => simpa only [one_mul] using h.2 _ m
  | add _ _ a b =>
    obtain ⟨⟨y, hy, a⟩, z, hz, b⟩ := And.intro a b
    exact ⟨_, add_mem hy hz, by rw [add_sub_add_comm, add_mul]; exact norm_add_le_of_le a b⟩
  | smul c _ a =>
    obtain ⟨y, hy, a⟩ := a
    exact ⟨_, Submodule.smul_mem _ c hy, by rw [← smul_sub, norm_smul, mul_assoc]; gcongr⟩
  | mono _ le a => exact a.imp fun _ => .imp_right (·.trans (by gcongr))

theorem perturb (h : Near ι S Z r d) (h' : ∀ x ∈ S', ∃ y ∈ S, ‖x - y‖ ≤ s) : Near ι S' Z (s + r) d :=
  h.imp fun _ h => ⟨h.1, fun x hx => have ⟨y, hy, le⟩ := h' x hx
    (h.2 y hy).imp fun _ => .imp_right fun le' => (norm_sub_le_norm_sub_add_norm_sub _ y _).trans (add_le_add le le')⟩

end Near

theorem poly_le_exp (C : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop, C * (N : ℝ) ^ k ≤ exp (ε * N) :=
  tendsto_natCast_atTop_atTop.eventually ((((isLittleO_pow_exp_pos_mul_atTop k hε).const_mul_left C).bound one_pos).mono
    fun x h => (le_abs_self _).trans (by simpa using h) : ∀ᶠ x : ℝ in atTop, C * x ^ k ≤ exp (ε * x))

namespace Within
variable {S S' S'' : T → Set V}

theorem of_poly (C : ℝ) (k : ℕ) (h : ∀ᶠ t in 𝓢.filter, ∀ x ∈ S t, Combo (S' t) (C * 𝓢.N t ^ k) x) : Within 𝓢 S S' := fun ε hε => by
  filter_upwards [h, 𝓢.tendsto.eventually (poly_le_exp C k hε)] with t h le x hx using (h x hx).mono le

theorem of_const (C : ℝ) (h : ∀ t, ∀ x ∈ S t, Combo (S' t) C x) : Within 𝓢 S S' := of_poly C 0 (.of_forall (by simpa))

theorem of_eventually (h : ∀ᶠ t in 𝓢.filter, S t ⊆ S' t) : Within 𝓢 S S' := of_poly 1 0 (h.mono fun _ h _ hx => by simpa using Combo.mem (h hx))

theorem of_subset (h : ∀ t, S t ⊆ S' t) : Within 𝓢 S S' := of_eventually (.of_forall h)

theorem trans (h : Within 𝓢 S S') (h' : Within 𝓢 S' S'') : Within 𝓢 S S'' := fun ε hε => by
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with t h h' x hx
  exact ((h x hx).trans h' (exp_nonneg _)).mono (by rw [← exp_add]; ring_nf; rfl)

theorem map (h : Within 𝓢 S S') (f : T → V →ₗ[ℂ] V') : Within 𝓢 (fun t => f t '' S t) fun t => f t '' S' t :=
  fun ε hε => (h ε hε).mono fun t h => Set.forall_mem_image.2 fun x hx => (h x hx).map (f t)

theorem shrink (h : Within 𝓢 S S') {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in 𝓢.filter, ∀ x ∈ conv (S t), (exp (-(ε * 𝓢.N t)) : ℂ) • x ∈ conv (S' t) :=
  (h ε hε).mono fun _ h _ hx => Combo.shrink (by simpa using Combo.trans hx h (exp_nonneg _))

theorem of_shrink (h : ∀ ε > 0, ∀ᶠ t in 𝓢.filter, ∀ x ∈ S t, (exp (-(ε * 𝓢.N t)) : ℂ) • x ∈ S' t) : Within 𝓢 S S' :=
  fun ε hε => (h ε hε).mono fun t h x hx => by
    simpa [smul_smul, exp_neg, -Complex.ofReal_exp] using (Combo.mem (h x hx)).smul (exp (ε * 𝓢.N t))

theorem multilinear [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] (f : MultilinearMap ℂ V V')
    {S S' : ∀ i, T → Set (V i)} (h : ∀ i, Within 𝓢 (S i) (S' i)) :
    Within 𝓢 (fun t => f '' Set.univ.pi (S · t)) fun t => f '' Set.univ.pi (S' · t) := fun ε hε => by
  obtain ⟨δ, hδ, lt⟩ := exists_pos_mul_lt hε (Fintype.card I)
  filter_upwards [eventually_all.2 fun i => h i δ hδ] with t h
  refine Set.forall_mem_image.2 fun x hx => (Combo.multilinear f (exp_nonneg _) fun i => h i _ (hx i trivial)).mono ?_
  rw [← exp_nat_mul, ← mul_assoc]; gcongr

end Within

end PCurvatureTheory.Hull
