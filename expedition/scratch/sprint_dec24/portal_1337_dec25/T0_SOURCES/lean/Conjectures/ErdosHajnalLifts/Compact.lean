import Conjectures.ErdosHajnalLifts.Defs
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Compactness.Lindelof

/-!
# Compactness: from every infinite sequence to a uniform bound
-/

namespace EHLifts

/-- The relaxed lift embeds the original graph on the `z` vertices. -/
def zEmb {V : Type} {G : SimpleGraph V} {G' : SimpleGraph (Option (V × Bool))}
    (h : IsRelaxedLift G G') : G ↪g G' where
  toFun x := some (x, true)
  inj' := fun x y hxy => (Prod.ext_iff.mp (Option.some.inj hxy)).1
  map_rel_iff' := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      exact ⟨fun h => absurd h (G'.loopless.irrefl _), fun h => absurd h (G.loopless.irrefl _)⟩
    · exact h.2.2 x y hxy true

section
variable {V0 : Type} {W : Type}

local instance (X : Type) : TopologicalSpace (SimpleGraph X) := ⊥

local instance (X : Type) : DiscreteTopology (SimpleGraph X) := ⟨rfl⟩

/-- Uniform bound from compactness. -/
theorem uniform_bound [Finite V0]
    (L : ∀ {V : Type}, SimpleGraph V → SimpleGraph (Option (V × Bool)) → Prop)
    (hL : ∀ {V : Type} (G : SimpleGraph V) (G' : SimpleGraph (Option (V × Bool))),
      L G G' → Nonempty (G ↪g G'))
    (H : SimpleGraph W) (G0 : SimpleGraph V0)
    (hinf : ∀ G : ∀ n, SimpleGraph (Vt V0 n), G 0 = G0 → (∀ n, L (G n) (G (n + 1))) →
      ∃ n, ContainsInduced (G n) H) :
    ∃ N : ℕ, ∀ G : ∀ n, SimpleGraph (Vt V0 n), G 0 = G0 → (∀ n, n < N → L (G n) (G (n + 1))) →
      ContainsInduced (G N) H := by
  by_contra hcon
  push Not at hcon
  let C : ℕ → Set (∀ n, SimpleGraph (Vt V0 n)) := fun N =>
    {G | G 0 = G0} ∩ (⋂ n, ⋂ (_ : n < N), {G | L (G n) (G (n + 1))}) ∩
      {G | ¬ ContainsInduced (G N) H}
  have hclosed : ∀ N, IsClosed (C N) := by
    intro N
    have hfin : ∀ n, Finite (Vt V0 n) := fun n => finiteVt V0 n
    have key : ∀ (n : ℕ) (S : Set (SimpleGraph (Vt V0 n))),
        IsClosed ((fun G : (∀ k, SimpleGraph (Vt V0 k)) => G n) ⁻¹' S) :=
      fun n S => (isClosed_discrete S).preimage (continuous_apply n)
    have key2 : ∀ (n : ℕ) (S : Set (SimpleGraph (Vt V0 n) × SimpleGraph (Vt V0 (n + 1)))),
        IsClosed ((fun G : (∀ k, SimpleGraph (Vt V0 k)) => (G n, G (n + 1))) ⁻¹' S) :=
      fun n S => (isClosed_discrete S).preimage
        ((continuous_apply n).prodMk (continuous_apply (n + 1)))
    have h1 : IsClosed {G : ∀ n, SimpleGraph (Vt V0 n) | G 0 = G0} := key 0 {x | x = G0}
    have h2 : IsClosed (⋂ n, ⋂ (_ : n < N),
        {G : ∀ n, SimpleGraph (Vt V0 n) | L (G n) (G (n + 1))}) :=
      isClosed_iInter fun n => isClosed_iInter fun _ => key2 n {x | L x.1 x.2}
    have h3 : IsClosed {G : ∀ n, SimpleGraph (Vt V0 n) | ¬ ContainsInduced (G N) H} :=
      key N {x | ¬ ContainsInduced x H}
    exact (h1.inter h2).inter h3
  have hne : ∀ N, (C N).Nonempty := by
    intro N
    obtain ⟨G, hG0, hGL, hGH⟩ := hcon N
    exact ⟨G, ⟨⟨hG0, by simpa using hGL⟩, hGH⟩⟩
  have hmono : ∀ N, C (N + 1) ⊆ C N := by
    intro N G hG
    obtain ⟨⟨h0, hL'⟩, hH⟩ := hG
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hL'
    refine ⟨⟨h0, ?_⟩, ?_⟩
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      exact fun n hn => hL' n (by omega)
    · intro hc
      apply hH
      obtain ⟨e⟩ := hc
      obtain ⟨z⟩ := hL _ _ (hL' N (Nat.lt_succ_self N))
      exact ⟨e.trans z⟩
  obtain ⟨G, hG⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C hmono
    hne (hclosed 0).isCompact hclosed
  simp only [Set.mem_iInter] at hG
  obtain ⟨n, hn⟩ := hinf G (hG 0).1.1 (fun n => by
    have := (hG (n + 1)).1.2
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at this
    exact this n (Nat.lt_succ_self n))
  exact (hG n).2 hn

end

end EHLifts
