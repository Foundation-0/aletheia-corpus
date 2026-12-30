import AbcConjecture.NumberFields.AllDegrees.Words.Frame.Statement

open Filter Topology
noncomputable section
namespace AbcNumberFields.DegreeFree.Words
open AbcFoundations AbcFoundations.WittJets

namespace WordNearEq

variable {α L : Type} [RkLat L]

theorem map_eval (Θ : LatticeHom L L) (s : α → L) (x : LatticeWord α) :
    Θ (x.eval s) = x.eval fun a => Θ (s a) := by
  induction x with
  | atom a => simp [LatticeWord.eval]
  | sup x y hx hy => simp [LatticeWord.eval, hx, hy]
  | inf x y hx hy => simp [LatticeWord.eval, hx, hy]

theorem eval_mono {s t : α → L} (x : LatticeWord α) (h : x.All fun a => s a ≤ t a) : x.eval s ≤ x.eval t := by
  induction x with
  | atom a => simpa [LatticeWord.eval, LatticeWord.All] using h
  | sup x y hx hy =>
    simp only [LatticeWord.All] at h
    simpa [LatticeWord.eval] using sup_le_sup (hx h.1) (hy h.2)
  | inf x y hx hy =>
    simp only [LatticeWord.All] at h
    simpa [LatticeWord.eval] using inf_le_inf (hx h.1) (hy h.2)

theorem all_imp {p q : α → Prop} (x : LatticeWord α) (h : x.All p) (hpq : ∀ a, p a → q a) : x.All q := by
  induction x with
  | atom a => simpa [LatticeWord.All] using hpq a (by simpa [LatticeWord.All] using h)
  | sup x y hx hy =>
    simp only [LatticeWord.All] at h ⊢
    exact ⟨hx h.1, hy h.2⟩
  | inf x y hx hy =>
    simp only [LatticeWord.All] at h ⊢
    exact ⟨hx h.1, hy h.2⟩

end WordNearEq

open WordNearEq in
theorem wordNearEq (h : WordLeftLimit) : WordNearEq := by
  intro α L _ x f g b hΘ
  have key : ∀ (f g : α → Fil L), (∀ ε > 0, ValLat.val (x.eval fun a => (g a).step (b a)) ≤
      ValLat.val (x.eval fun a => (f a).step (b a - ε))) →
      ValLat.val (x.eval fun a => (g a).step (b a)) ≤ ValLat.val (x.eval fun a => (f a).step (b a)) :=
    fun f g hfg => ge_of_tendsto (h x f b) (eventually_of_mem self_mem_nhdsWithin hfg)
  refine le_antisymm (key g f fun ε hε => ?_) (key f g fun ε hε => ?_)
  · obtain ⟨Θ, hval, hall⟩ := hΘ ε hε
    have hle : (x.eval fun a => Θ ((f a).step (b a))) ≤ x.eval fun a => (g a).step (b a - ε) :=
      eval_mono x (all_imp x hall fun a ha => (ha (b a)).1)
    rw [← hval, map_eval]
    exact ValLat.strict.monotone hle
  · obtain ⟨Θ, hval, hall⟩ := hΘ ε hε
    have hle : (x.eval fun a => (g a).step (b a)) ≤ Θ (x.eval fun a => (f a).step (b a - ε)) := by
      rw [map_eval]
      exact eval_mono x (all_imp x hall fun a ha => (ha (b a)).2)
    exact (ValLat.strict.monotone hle).trans_eq (hval _)

end AbcNumberFields.DegreeFree.Words
