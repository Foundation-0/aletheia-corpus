module

public import AbcConjecture.Foundations.Tiling.Plane
public import AbcConjecture.Foundations.Tiling.NodeObjects.Defs
import AbcConjecture.Foundations.Tiling.NodeObjects.DegenerationTeleportation
import AbcConjecture.Foundations.Tiling.NodeObjects.Extensions

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling
variable {B Z W V Z' W' V' A M P : Type} {X X' : V → Type}

namespace Fam

theorem prod_close [Fintype B] [DecidableEq B] [Fintype Z] (T : Fam B Z W V X) (m ν : ℕ)
    (u : Fin m → B → (Fin ν → Z) → Fin ν → W) (θ : Fin m → B → (Fin ν → Z) → ℚ)
    (hθ : ∀ s b z, θ s b z = 0 ∨ θ s b z = 1) :
    ∃ u' θ', (∀ b z, θ' b z = 0 ∨ θ' b z = 1) ∧ ∀ x : ∀ v, Fin (m * ν) → X v,
      (T.pw (m * ν)).close u' θ' x =
        ∏ s, (T.pw ν).close (u s) (θ s) fun v i => x v (finProdFinEquiv (s, i)) :=
  NodeObjects.prod_close T m ν u θ hθ

end Fam

def body (node : A → B) (pos : A → E2) (b : B) : Set E2 := pos '' {a | node a = b}

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype A] [DecidableEq A] [Fintype M] {G : ℝ}

namespace NodeObjectPoint
variable (ψ : NodeObjectPoint P B G)

theorem nonneg (T : Fam B Z W V X) (y : V → P) : 0 ≤ ψ.val T y :=
  NodeObjects.nonneg ψ T y
theorem pow (T : Fam B Z W V X) (y : V → P) (n : ℕ) : ψ.val (T.pw n) y = n * ψ.val T y :=
  NodeObjects.pow ψ T y n
theorem close_le (T : Fam B Z W V X) (y : V → P) (u : B → Z → W) (θ : B → Z → ℚ) :
    ψ.val (Fam.ofTen B (T.close u θ)) y ≤ ψ.val T y :=
  NodeObjects.close_le ψ T y u θ
theorem exists_placedFunctional_extends (hG : 0 < G) : ∃ F : PFun P, ψ.Extends F id id :=
  NodeObjects.exists_extends_placedFunctional ψ hG
set_option linter.unusedVariables false in
theorem val_withList (hG : 0 < G) {T : Fam B Z W V X} (h0 : T ≠ 0) (y : V → P) (node : A → B)
    (pos : A → P) (Mb : B → Finset M) (hM : ∀ b, (Mb b).Nonempty) :
    ψ.val (T.withList node Mb) (Sum.elim y pos) =
      ψ.val T y + ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (Mb b).card :=
  NodeObjects.val_withList ψ h0 y node pos Mb hM
theorem I_comp_le {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) (f : A' → A) :
    ψ.I b (pos ∘ f) ≤ ψ.I b pos :=
  NodeObjects.I_comp_le ψ b pos f
theorem g_le_I {F : PFun P} (hF : ψ.Extends F id id) (b : B) (pos : A → P) : F.g pos ≤ ψ.I b pos :=
  NodeObjects.g_le_I ψ hF b pos
theorem I_tell (hG : 0 < G) {F : PFun P} (hF : ψ.Extends F id id) [Nonempty A] (b : B) (pos : A → P) (q : P) :
    ψ.I b (fun o : Option A => o.elim q pos) ≤
      ψ.I b pos + (F.g (fun o : Option A => o.elim q pos) - F.g pos) :=
  NodeObjects.I_tell ψ hG hF b pos q
set_option linter.unusedVariables false in
theorem I_move (hG : 0 < G) {F : PFun P} (hF : ψ.Extends F id id) (b : B) (pos pos' : A → P) :
    ψ.I b pos' ≤ ψ.I b pos + ∑ a, F.d (pos a) (pos' a) :=
  NodeObjects.I_move ψ hF b pos pos'

theorem exists_lim {ι : Type} (hG : 0 < G) (𝒰 : Ultrafilter ι) (Ψ : ι → NodeObjectPoint P B G) : ∃ ψ : NodeObjectPoint P B G,
    ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (T : Fam B Z W V X)
      (y : V → P), Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (ψ.val T y)) :=
  NodeObjects.exists_lim hG 𝒰 Ψ
end NodeObjectPoint

section ext
variable {Q P₀ : Type} (F : PFun Q) (ι : P₀ → Q) (hG0 : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g (ι ∘ y) ≤ G)
include hG0 hG

theorem exists_ext_list [Nonempty V] {T : Fam B Z W V X} (h0 : T ≠ 0) (y : V → P₀) (node : A → B) (pos : A → P₀)
    (s : ℝ) (r : B → ℝ) (h : ∀ n : ℕ, ListBound F (T.pw n) (ι ∘ y) node (ι ∘ pos) (n * s) r) :
    ∃ ψ : NodeObjectPoint P₀ B G, ψ.Extends F ι id ∧ ψ.val T y ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b :=
  NodeObjects.exists_ext_list (F := F.comap ι) hG0 hG h0 y node pos s r fun n M _ Mb u θ hne =>
    (congrArg (fun y => F.val (at' _ y)) (Sum.comp_elim ..)).trans_le (h n M Mb u θ hne)

theorem exists_ext_new {J : Type} [Fintype J] (p₀ : P₀) {T : Fam B Z W V X} (h0 : T ≠ 0) (y : V → P₀ ⊕ J) (s : ℝ)
    (h : ∀ (n : ℕ) u θ φ, 0 < n → LocalAtNew y φ → evalNew y φ ((T.pw n).close u θ) ≠ 0 →
      F.val (at' (evalNew y φ ((T.pw n).close u θ)) fun v => ι ((y v).elim id fun _ => p₀)) ≤ n * s) :
    ∃ ψ : NodeObjectPoint (P₀ ⊕ J) B G, ψ.Extends F ι Sum.inl ∧ ψ.val T y ≤ s :=
  NodeObjects.exists_ext_new (F := F.comap ι) hG0 hG p₀ h0 y s h
end ext

end AbcFoundations.Tiling
