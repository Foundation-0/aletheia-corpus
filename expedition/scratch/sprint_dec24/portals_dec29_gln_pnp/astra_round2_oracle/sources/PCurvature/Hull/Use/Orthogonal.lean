import PCurvature.Hull.Use.Field

noncomputable section
namespace PCurvatureTheory.Hull
open Filter Real Module Submodule

variable {F : Type} [Field F] [NumberField F] {ι : F →+* ℂ} {𝒰 : Ultrafilter ℕ} [top : Fact ((𝒰 : Filter ℕ) ≤ atTop)]

local notation "𝐯" => ValuationSubring.valuation (CN.tame 𝒰)

theorem FN.valuation_smul (a : FN ι 𝒰) (x : CN 𝒰) : 𝐯 (a • x) ≤ 𝐯 x :=
  ((𝐯).map_mul a x).trans_le (mul_le_of_le_one_left' ((ValuationSubring.valuation_le_one_iff ..).2 (FN.mem_tame a)))

theorem CN.norm_le {c d : moderate 𝒰} (h0 : CN.mk c ≠ 0) (h : 𝐯 (CN.mk c) ≤ 𝐯 (CN.mk d)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in 𝒰, ‖c.1 N‖ ≤ exp (ε * N) * ‖d.1 N‖ := by
  obtain ⟨⟨_, g, hg, rfl⟩, e⟩ := (ValuationSubring.valuation_le_iff ..).1 h
  obtain ⟨C, hC⟩ := exists_le_norm (mt CN.mk_eq_zero.2 h0)
  filter_upwards [hC, hg _ (half_pos hε), (CN.mk_eq (c := c) (d := g * d)).1 e.symm (C - 1), const_le_exp 𝒰 2 one_pos,
    const_le_exp 𝒰 2 (half_pos hε)] with N hC hg (e : ‖c.1 N - g.1 N * d.1 N‖ ≤ _) two two'
  have : 2 * exp ((C - 1) * N) ≤ exp (C * N) := by grw [two, ← exp_add]; ring_nf; rfl
  calc _ ≤ 2 * ‖g.1 N * d.1 N‖ := by linarith [norm_sub_norm_le (c.1 N) (g.1 N * d.1 N)]
    _ ≤ exp (ε / 2 * N) * (exp (ε / 2 * N) * ‖d.1 N‖) := by rw [norm_mul]; gcongr
    _ = _ := by rw [← mul_assoc, ← exp_add]; ring_nf

theorem CN.exists_least (W : Submodule (FN ι 𝒰) (CN 𝒰)) [FiniteDimensional (FN ι 𝒰) W] (x : CN 𝒰) : ∃ w ∈ W, ∀ w' ∈ W, 𝐯 (x + w) ≤ 𝐯 (x + w') := by
  let ball (y : CN 𝒰) : Submodule (FN ι 𝒰) (CN 𝒰) :=
    { carrier := {z | 𝐯 z ≤ 𝐯 y}, add_mem' := (𝐯).map_add_le (g := 𝐯 y), zero_mem' := by simp
      smul_mem' a z (h : 𝐯 z ≤ 𝐯 y) := (FN.valuation_smul a z).trans h }
  obtain ⟨w, hw, h⟩ := (InvImage.wf (fun w => finrank (FN ι 𝒰) ↥((span _ {x} ⊔ W) ⊓ ball (x + w))) wellFounded_lt).has_min W ⟨0, W.zero_mem⟩
  exact ⟨w, hw, fun w' hw' => not_lt.1 fun lt => h w' hw' (finrank_lt_finrank_of_lt (SetLike.lt_iff_le_and_exists.2
    ⟨inf_le_inf_left _ fun z (hz : 𝐯 z ≤ 𝐯 (x + w')) => hz.trans lt.le, x + w, ⟨add_mem_sup (mem_span_singleton_self x) hw, le_refl (𝐯 _)⟩, fun h => lt.not_ge h.2⟩))⟩

variable (ι) in
def CN.Orth (s : Finset (CN 𝒰)) : Prop := 0 ∉ s ∧ ∀ a : CN 𝒰 → FN ι 𝒰, ∀ x ∈ s, 𝐯 (a x • x) ≤ 𝐯 (∑ y ∈ s, a y • y)

namespace CN.Orth
variable {s : Finset (CN 𝒰)}

theorem empty : Orth ι (∅ : Finset (CN 𝒰)) := by simp [Orth]

theorem step (h : Orth ι s) (x : CN 𝒰) : ∃ t ⊇ s, Orth ι t ∧ span (FN ι 𝒰) (t : Set (CN 𝒰)) = span _ {x} ⊔ span _ s := by
  classical
  by_cases hx : x ∈ span (FN ι 𝒰) (s : Set (CN 𝒰))
  · exact ⟨s, subset_rfl, h, by simpa⟩
  obtain ⟨w, hw, least⟩ := exists_least (span (FN ι 𝒰) (s : Set (CN 𝒰))) x
  have hy : x + w ∉ span (FN ι 𝒰) (s : Set (CN 𝒰)) := by rwa [Submodule.add_mem_iff_left _ hw]
  have key (a : FN ι 𝒰) (u) (hu : u ∈ span (FN ι 𝒰) (s : Set (CN 𝒰))) : 𝐯 (a • (x + w)) ≤ 𝐯 (a • (x + w) + u) := by
    obtain rfl | ha := eq_or_ne a 0
    · simp
    refine (FN.valuation_smul ..).trans (le_trans ?_ (FN.valuation_smul a⁻¹ _))
    rw [smul_add, inv_smul_smul₀ ha, add_assoc]
    exact least _ (add_mem hw (smul_mem _ _ hu))
  refine ⟨insert (x + w) s, Finset.subset_insert .., ⟨fun m => ?_, fun a => ?_⟩, ?_⟩
  · exact (Finset.mem_insert.1 m).elim (fun e => hy (e ▸ zero_mem _)) h.1
  · have := key (a (x + w)) (∑ y ∈ s, a y • y) (sum_mem fun y hy => smul_mem _ _ (subset_span hy))
    rw [Finset.sum_insert fun m => hy (subset_span m), Finset.forall_mem_insert]
    exact ⟨this, fun y hy => (h.2 a y hy).trans (by simpa only [add_sub_cancel_left] using (𝐯).map_sub_le le_rfl this)⟩
  rw [Finset.coe_insert, span_insert]
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;> rw [span_singleton_le_iff_mem]
  · exact add_mem_sup (mem_span_singleton_self x) hw
  · simpa using sub_mem_sup (mem_span_singleton_self (x + w)) hw

theorem extend (h : Orth ι s) {V : Submodule (FN ι 𝒰) (CN 𝒰)} (hV : V.FG) : ∃ t ⊇ s, Orth ι t ∧ span _ (t : Set (CN 𝒰)) = V ⊔ span _ s := by
  induction V, hV using fg_induction generalizing s with
  | singleton x => exact h.step x
  | sup V V' _ _ a b =>
    obtain ⟨t, le, h, e⟩ := b h
    obtain ⟨u, le', h, e'⟩ := a h
    exact ⟨u, subset_trans le le', h, by rw [e', e, sup_assoc]⟩

theorem le_sum (h : Orth ι s) (a : s → FN ι 𝒰) (x : s) : 𝐯 (a x • x.1) ≤ 𝐯 (∑ y, a y • y.1) := by
  simpa only [← Finset.sum_coe_sort s, Subtype.val_injective.extend_apply] using h.2 (Subtype.val.extend a 0) x x.2

theorem linearIndependent (h : Orth ι s) : LinearIndependent (FN ι 𝒰) fun x : s => x.1 :=
  Fintype.linearIndependent_iff.2 fun a e x => by
    have := h.le_sum a x
    rw [e] at this
    simpa [ne_of_mem_of_not_mem x.2 h.1] using this

theorem orthogonal (h : Orth ι s) : Orthogonal 𝒰 ι fun x : s => x.1.out.1 := by
  have h0 (x : s) : x.1 ≠ 0 := ne_of_mem_of_not_mem x.2 h.1
  refine ⟨?_, fun a ha ε hε => eventually_all.2 fun x => ?_⟩
  · choose C hC using fun x : s => exists_le_norm (c := x.1.out) (mt mk_eq_zero.2 (by simpa using h0 x))
    choose D hD using fun x : s => x.1.out.2
    obtain ⟨E, hE⟩ := Finite.exists_le fun x => max (-C x) (D x)
    refine ⟨E, eventually_all.2 fun x => ?_⟩
    have := max_le_iff.1 (hE x)
    filter_upwards [hC x, (hD x).mono this.2] with N h h' using ⟨le_trans (by gcongr; linarith) h.le, h'⟩
  obtain e | e := 𝒰.em fun N => a x N = 0
  · exact e.mono fun N e => by rw [e, map_zero, zero_mul, norm_zero]; positivity
  let b (x : s) := toModerate (𝒰 := 𝒰) ι ⟨a x, ha x⟩
  have hb : mk (b x) ≠ 0 := fun z => have ⟨_, h, h'⟩ := (e.and ((mk_toModerate_eq ι (b := 0)).1 (z.trans (by simp)))).exists; h h'
  have := norm_le (c := b x * x.1.out) (d := ∑ y, b y * y.1.out) (by simp [hb, h0])
    (by simp only [map_sum, map_mul mk, mk_out]; exact h.le_sum (fun x => FN.mk ι ⟨a x, ha x⟩) x) hε
  simpa only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply] using! this

end CN.Orth

theorem exists_orthogonal (U : Submodule (FN ι 𝒰) (CN 𝒰)) [FiniteDimensional (FN ι 𝒰) U] :
    ∃ (Λ : Type) (_ : Fintype Λ) (b : Basis Λ (FN ι 𝒰) U), Orthogonal 𝒰 ι fun l => (b l).1.out.1 := by
  obtain ⟨s, -, h, e⟩ := CN.Orth.empty.extend (Module.Finite.iff_fg.1 ‹_›)
  exact ⟨s, inferInstance, (Basis.span h.linearIndependent).map (.ofEq _ _ (by simpa using e)), by simpa using h.orthogonal⟩

end PCurvatureTheory.Hull
