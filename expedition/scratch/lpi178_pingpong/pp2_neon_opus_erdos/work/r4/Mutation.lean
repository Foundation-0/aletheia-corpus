import Erdos811CliquesConjecture
open Filter SimpleGraph
namespace Mut
def IsRainbow {α V K : Type*} {H : SimpleGraph α} {G : SimpleGraph V} (f : H →g G)
    (c : G.EdgeLabeling K) : Prop := Function.Injective (c.pullback f)
-- MUTATION 1: n / m instead of (n - 1) / m
def IsBalanced {n m : ℕ} (C : TopEdgeLabeling (Fin n) (Fin m)) : Prop :=
  ∀ (i : Fin m) (v : Fin n), ((C.labelGraph i).neighborSet v).ncard = n / m
def HasRainbowProperty {α : Type*} [Fintype α] (H : SimpleGraph α) : Prop :=
  ∀ᶠ n in atTop, n ≡ 1 [MOD H.edgeSet.ncard] →
    ∀ C : TopEdgeLabeling (Fin n) (Fin H.edgeSet.ncard), IsBalanced C →
      ∃ f : H.Copy ⊤, IsRainbow f.toHom C
theorem t (q : ℕ) (hq : 4 ≤ q) : ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin q)) :=
  Erdos811.erdos_811_variants_cliques_conjecture q hq
-- MUTATION 2: colour count H.edgeSet.ncard + 1
def HasRainbowProperty2 {α : Type*} [Fintype α] (H : SimpleGraph α) : Prop :=
  ∀ᶠ n in atTop, n ≡ 1 [MOD H.edgeSet.ncard + 1] →
    ∀ C : TopEdgeLabeling (Fin n) (Fin (H.edgeSet.ncard + 1)), Erdos811.IsBalanced C →
      ∃ f : H.Copy ⊤, IsRainbow f.toHom C
theorem t2 (q : ℕ) (hq : 4 ≤ q) : ¬ HasRainbowProperty2 (⊤ : SimpleGraph (Fin q)) :=
  Erdos811.erdos_811_variants_cliques_conjecture q hq
end Mut
