import Conjectures.ErdosHajnalLifts.RealPlay

/-!
# Real play: winning the game in a fixed infinite lift sequence
-/

namespace EHLifts

open Classical

variable {V0 : Type} {G : ∀ n, SimpleGraph (Vt V0 n)}

/-- The strategy of the abstract game can be carried out in the real tracked tuples. -/
theorem wins_real (hG : ∀ n, IsLift (G n) (G (n + 1))) (c0 : ℕ) (g : Pos → Prop) {p : Pos}
    (hw : Wins {c0} g p) :
    ∀ T : Tup V0 ℕ, Stbl G p.V T → Set.InjOn T.2 p.V → Rz G p.V T p →
      ∃ (T' : Tup V0 ℕ) (p' : Pos), Stbl G p'.V T' ∧ Set.InjOn T'.2 p'.V ∧ Rz G p'.V T' p' ∧
        g p' := by
  induction hw with
  | done h =>
    intro T hs hi hz
    exact ⟨T, _, hs, hi, hz, h⟩
  | @step p S hS _ ih =>
    intro T hs hi hz
    obtain ⟨T1, _, hs1, hi1, hz1, hSr⟩ := erase_real hG hs hi hz S hS
    obtain ⟨x, hxV⟩ := Infinite.exists_notMem_finset p.V
    have hV1 : (p.erase S).V = p.V := rfl
    have hx1 : x ∉ p.V := hxV
    obtain ⟨T3, hs3, hi3, hold, hnew⟩ := add_vertex hG hs1 hi1 S hSr hx1
    let a : ℕ → Bool := fun v => decide (Fx G T3 x v)
    have hmv : Rz G (insert x p.V) T3 (p.move S x a c0) :=
      rz_move a c0 hx1 hz1 hold hnew (fun _ => rfl)
    exact ih x hx1 a c0 (Finset.mem_singleton_self _) T3 hs3 hi3 hmv

/-- A real tuple whose pairs `φ a, φ b` are adjacent exactly as in `H` gives an induced copy. -/
theorem emb_of {W : Type} (H : SimpleGraph W) (T : Tup V0 ℕ) (φ : W → ℕ) (V : Finset ℕ)
    (hφ : Function.Injective φ) (hV : ∀ a, φ a ∈ V) (hi : Set.InjOn T.2 V)
    (h : ∀ a b, a ≠ b → (Ad G T (φ a) (φ b) ↔ H.Adj a b)) : ContainsInduced (G T.1) H := by
  refine ⟨{ toFun := fun a => T.2 (φ a), inj' := ?_, map_rel_iff' := ?_ }⟩
  · intro a b hab
    exact hφ (hi (hV a) (hV b) hab)
  · intro a b
    by_cases hab : a = b
    · subst hab
      exact ⟨fun h' => absurd h' ((G _).loopless.irrefl _), fun h' => absurd h' (H.loopless.irrefl _)⟩
    · exact h a b hab

/-- Extracting an induced `H` from the outcome of the game. -/
theorem real_goal (hG : ∀ n, IsLift (G n) (G (n + 1))) {W : Type} [Fintype W]
    (H : SimpleGraph W) {V : Finset ℕ} {T : Tup V0 ℕ} {p : Pos} (hs : Stbl G V T)
    (hi : Set.InjOn T.2 V) (hz : Rz G V T p) (hg : goalHk H (Fintype.card W + 1) p) :
    ∃ n, ContainsInduced (G n) H := by
  rcases hg with ⟨φ, hφ, hV, hE⟩ | ⟨C, hCV, hcard, hcl⟩
  · refine ⟨T.1, emb_of H T φ V hφ (fun a => hz.1 ▸ hV a) hi ?_⟩
    intro a b hab
    have hu := hz.1 ▸ hV a
    have hv := hz.1 ▸ hV b
    have hzz := hz.2 _ hu _ hv
    have hE' := hE a b hab
    constructor
    · intro hA
      by_contra hn
      have hn' := hE'.2 hn
      by_cases hf : Fx G T (φ a) (φ b)
      · exact hn'.1 (hzz.1.mpr ⟨hA, hf⟩)
      · exact hn'.2 (hzz.2.mpr ⟨hA, hf⟩)
    · intro hA
      exact (hzz.1.mp (hE'.1 hA)).1
  · obtain ⟨C', hC', hcard'⟩ := Finset.exists_subset_card_eq (show Fintype.card W ≤ C.card by omega)
    let e : W ≃ C' := Fintype.equivOfCardEq (by simp [hcard'])
    let φ : W → ℕ := fun a => (e a : ℕ)
    have hφ : Function.Injective φ := Subtype.val_injective.comp e.injective
    have hφC : ∀ a, φ a ∈ C := fun a => hC' (e a).2
    have hφV : ∀ a, φ a ∈ V := fun a => hz.1 ▸ hCV (hφC a)
    let P : Finset (ℕ × ℕ) :=
      ((Finset.univ : Finset (W × W)).filter (fun c => c.1 ≠ c.2 ∧ ¬ H.Adj c.1 c.2)).image
        (fun c => (φ c.1, φ c.2))
    have hblue : ∀ a b, a ≠ b → (Ad G T (φ a) (φ b) ∧ ¬ Fx G T (φ a) (φ b)) := by
      intro a b hab
      have := hcl (φ a) (hφC a) (φ b) (hφC b) (fun e' => hab (hφ e'))
      exact (hz.2 _ (hφV a) _ (hφV b)).2.mp this
    have hP : ∀ q ∈ P, q.1 ∈ V ∧ q.2 ∈ V ∧ ¬ (Ad G T q.1 q.2 ∧ Fx G T q.1 q.2) := by
      intro q hq
      simp only [P, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      obtain ⟨c, ⟨hc1, _⟩, rfl⟩ := hq
      exact ⟨hφV _, hφV _, fun h => (hblue c.1 c.2 hc1).2 h.2⟩
    obtain ⟨T', hd, hP1⟩ := erase_set hG P hs hi hP
    have hi' : Set.InjOn T'.2 V := Desc.injOn hd hi
    refine ⟨T'.1, emb_of H T' φ V hφ hφV hi' ?_⟩
    intro a b hab
    have hP2 := hP1 (φ a) (hφV a) (φ b) (hφV b) (fun e' => hab (hφ e'))
    constructor
    · intro hA
      by_contra hn
      apply (hP2.1 (Or.inl _)) hA
      simp only [P, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(a, b), ⟨hab, hn⟩, rfl⟩
    · intro hA
      have hn : ¬ ((φ a, φ b) ∈ P ∨ (φ b, φ a) ∈ P) := by
        rintro (h | h)
        · simp only [P, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h
          obtain ⟨c, ⟨_, hc2⟩, hc⟩ := h
          have h1 : c.1 = a := hφ (Prod.ext_iff.mp hc).1
          have h2 : c.2 = b := hφ (Prod.ext_iff.mp hc).2
          rw [h1, h2] at hc2
          exact hc2 hA
        · simp only [P, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h
          obtain ⟨c, ⟨_, hc2⟩, hc⟩ := h
          have h1 : c.1 = b := hφ (Prod.ext_iff.mp hc).1
          have h2 : c.2 = a := hφ (Prod.ext_iff.mp hc).2
          rw [h1, h2] at hc2
          exact hc2 hA.symm
      exact (hP2.2 hn).mpr (hblue a b hab).1

/-- **Every infinite iterated ordinary lift sequence from a nonempty graph contains every finite
graph as an induced subgraph at some finite level.** -/
theorem infinite_contains [Nonempty V0] (hG : ∀ n, IsLift (G n) (G (n + 1))) {W : Type}
    [Fintype W] (H : SimpleGraph W) : ∃ n, ContainsInduced (G n) H := by
  obtain ⟨v0⟩ := ‹Nonempty V0›
  have hw := game_win H (Fintype.card W + 1) (by omega) 0
  obtain ⟨T', p', hs', hi', hz', hg⟩ := wins_real hG 0 _ hw ⟨0, fun _ => v0⟩
    (by intro u hu; exact absurd hu (Finset.notMem_empty u))
    (by intro u hu; exact absurd hu (Finset.notMem_empty u))
    ⟨rfl, fun u hu => absurd hu (Finset.notMem_empty u)⟩
  exact real_goal hG H hs' hi' hz' hg

end EHLifts
