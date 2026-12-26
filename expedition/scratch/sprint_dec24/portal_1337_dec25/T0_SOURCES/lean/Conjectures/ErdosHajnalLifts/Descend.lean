import Conjectures.ErdosHajnalLifts.Defs
import Mathlib.Logic.Relation
import Mathlib.Logic.Function.Basic

/-!
# Tracking tuples of vertices through an iterated lift

A *tuple* at level `n` is a map `ι → Vt V0 n`.  One step replaces every tracked vertex by one of
its two children (`z` = `true`, `b` = `false`), independently.
-/

namespace EHLifts

variable {V0 : Type} {ι κ : Type}

/-- A tuple together with its level. -/
abbrev Tup (V0 : Type) (ι : Type) := Σ n : ℕ, ι → Vt V0 n

/-- One tracking step: every tracked vertex moves to one of its two children. -/
inductive DStep : Tup V0 ι → Tup V0 ι → Prop
  | mk (n : ℕ) (t : ι → Vt V0 n) (c : ι → Bool) :
      DStep ⟨n, t⟩ ⟨n + 1, fun i => some (t i, c i)⟩

/-- `Desc T T'`: `T'` is obtained from `T` by finitely many tracking steps. -/
abbrev Desc (T T' : Tup V0 ι) : Prop := Relation.ReflTransGen DStep T T'

theorem Desc.level_le {T T' : Tup V0 ι} (h : Desc T T') : T.1 ≤ T'.1 := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih =>
    cases hs
    exact ih.trans (Nat.le_succ _)

theorem Desc.inj {T T' : Tup V0 ι} (h : Desc T T') (hT : Function.Injective T.2) :
    Function.Injective T'.2 := by
  induction h with
  | refl => exact hT
  | @tail b c _ hs ih =>
    obtain ⟨n, t⟩ := b
    cases hs
    intro i j hij
    apply ih
    have := Option.some.inj hij
    exact (Prod.ext_iff.mp this).1

theorem Desc.comp (f : κ → ι) {T T' : Tup V0 ι} (h : Desc T T') :
    Desc (⟨T.1, T.2 ∘ f⟩ : Tup V0 κ) ⟨T'.1, T'.2 ∘ f⟩ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hs ih =>
    obtain ⟨n, t⟩ := b
    cases hs with
    | mk _ _ c =>
      exact Relation.ReflTransGen.tail ih (DStep.mk n (t ∘ f) (c ∘ f))

/-- The adjacency preserved by a step in which at least one endpoint takes the `z` child. -/
theorem relaxed_adj_z {V : Type} {G : SimpleGraph V} {G' : SimpleGraph (Option (V × Bool))}
    (h : IsRelaxedLift G G') {x y : V} (hxy : x ≠ y) {c d : Bool} (hcd : c = true ∨ d = true) :
    G'.Adj (some (x, c)) (some (y, d)) ↔ G.Adj x y := by
  rcases hcd with rfl | rfl
  · exact h.2.2 x y hxy d
  · rw [G'.adj_comm, G.adj_comm]
    exact h.2.2 y x hxy.symm c

/-- Replaying a descent of a sub-tuple, while all other coordinates take `z` children. -/
theorem Desc.extend (G : ∀ n, SimpleGraph (Vt V0 n)) (hG : ∀ n, IsRelaxedLift (G n) (G (n + 1)))
    (f : κ → ι) (hf : Function.Injective f) {n : ℕ} (t : ι → Vt V0 n) (ht : Function.Injective t)
    {U : Tup V0 κ} (h : Desc (⟨n, t ∘ f⟩ : Tup V0 κ) U) :
    ∃ t' : ι → Vt V0 U.1, Desc (⟨n, t⟩ : Tup V0 ι) ⟨U.1, t'⟩ ∧ t' ∘ f = U.2 ∧
      ∀ p q, p ≠ q → (p ∉ Set.range f ∨ q ∉ Set.range f) →
        ((G U.1).Adj (t' p) (t' q) ↔ (G n).Adj (t p) (t q)) := by
  induction h with
  | refl =>
    exact ⟨t, Relation.ReflTransGen.refl, rfl, fun _ _ _ _ => Iff.rfl⟩
  | @tail b c hd hs ih =>
    obtain ⟨m, u⟩ := b
    obtain ⟨t', hdesc, hcomp, hadj⟩ := ih
    cases hs with
    | mk _ _ cc =>
      classical
      let c' : ι → Bool := Function.extend f cc (fun _ => true)
      have hc' : ∀ k, c' (f k) = cc k := fun k => hf.extend_apply cc _ k
      have hc'z : ∀ p, p ∉ Set.range f → c' p = true := by
        intro p hp
        have : p ∉ Set.range f := hp
        simp only [c']
        rw [Function.extend_apply' _ _ _ (by simpa using hp)]
      have hinj : Function.Injective t' := hdesc.inj ht
      refine ⟨fun p => some (t' p, c' p), ?_, ?_, ?_⟩
      · exact Relation.ReflTransGen.tail hdesc (DStep.mk m t' c')
      · funext k
        show some (t' (f k), c' (f k)) = some (u k, cc k)
        rw [hc']
        have : t' (f k) = u k := congrFun hcomp k
        rw [this]
      · intro p q hpq hpr
        have hz : c' p = true ∨ c' q = true := by
          rcases hpr with hp | hq
          · exact Or.inl (hc'z p hp)
          · exact Or.inr (hc'z q hq)
        have hne : t' p ≠ t' q := fun h => hpq (hinj h)
        rw [relaxed_adj_z (hG m) hne hz]
        exact hadj p q hpq hpr

end EHLifts
