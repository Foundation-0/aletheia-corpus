module

public import AbcConjecture.Foundations.Tiling.WeightedPlaced
public import AbcConjecture.Foundations.Tiling.Plane
import AbcConjecture.Foundations.Tiling.HolderBound.Real
import AbcConjecture.Foundations.Tiling.HolderBound.IncrementBound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling
open Flat (V1)
open HolderBound
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

omit [∀ v, Fintype (X v)] in
private theorem eq_of_idle_off {T : (∀ v, X v) → ℚ} {S : Finset V}
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {x x' : ∀ v, X v} (h : ∀ v ∈ S, x v = x' v) :
    T x = T x' := by
  have key : ∀ D : Finset V, Disjoint D S → T (D.piecewise x' x) = T x := by
    intro D
    induction D using Finset.induction_on with
    | empty => simp
    | insert v D hv ih =>
      intro hD
      rw [disjoint_insert_left] at hD
      rw [piecewise_insert, hS v hD.1, ih hD.2]
  rw [← key Sᶜ disjoint_compl_left]
  congr 1
  funext v
  by_cases hv : v ∈ S
  · rw [piecewise_eq_of_notMem _ _ _ (by simpa using hv), h v hv]
  · rw [piecewise_eq_of_mem _ _ _ (by simpa using hv)]

theorem holderGain (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [MulAction G I]
    [MulAction.IsPretransitive G I] (ρ : ∀ v, G →* Equiv.Perm (X v)) (T : (∀ v, X v) → ℚ) (h0 : T ≠ 0)
    (hT : ∀ g x, T (fun v => ρ v g (x v)) = T x) (S : Finset V)
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {u : V} (hu : u ∈ S) (c : ∀ v, X v → I)
    (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → E2) (q : V) :
    F.val (at' T y) + ((V1 fun v : (insert q S : Finset V) => y v) - V1 fun v : S => y v) *
      Real.log (Fintype.card I) ≤ F.val (at' (toldAt {u} q c T) y) := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 h0
  have : Nonempty I := ⟨c u (x₀ u)⟩
  have : Nonempty S := ⟨⟨u, hu⟩⟩
  have : Nonempty (insert q S : Finset V) := ⟨⟨q, mem_insert_self ..⟩⟩
  let h : V → S := fun v => if hv : v ∈ S then ⟨v, hv⟩ else ⟨u, hu⟩
  have hh : ∀ v (hv : v ∈ S), h v = ⟨v, hv⟩ := fun v hv => dite_eq_left hv
  let c' : (∀ v, X v) → I := fun x => c u (x u)
  have hG : Moves G (push h T) ⟨u, hu⟩ c' :=
    fun g => ⟨fun _ x v => ρ v g (x v), fun z => hT g fun v => z (h v) v, fun x => hc g (x u)⟩
  have core := holder_adds F (push_ne_zero h0 h) hG (fun v => y v) (y q)
  have before : F.val (at' T y) ≤ F.val (at' (push h T) fun v : S => y v) := by
    refine F.le_of_reads (X := fun _ : S => ∀ v, X v) Subtype.val T (push h T) (fun _ _ => 1)
      (fun s a => Function.update x₀ s a) (fun z => ?_) y
    rw [prod_const_one, one_mul]
    refine eq_of_idle_off hS fun v hv => ?_
    rw [hh v hv]
    exact (Function.update_self ..).symm
  have after : F.val (at' (withHolder (push h T) ⟨u, hu⟩ c') (place₁ (y q) fun v : S => y v)) ≤
      F.val (at' (toldAt {u} q c T) y) := by
    have hy : (place₁ (y q) fun v : S => y v) = y ∘ fun o : Option S => o.elim q Subtype.val := by
      ext (_ | v) <;> rfl
    rw [hy, ← F.push']
    refine F.res (Res.sub' (fun v a => ((a (some (h v))).1 v, (a none).2)) fun z => ?_) y
    simp only [push, withHolder, toldAt, mem_singleton, forall_eq, Option.elim, hh u hu, c']
    exact if_congr Iff.rfl (eq_of_idle_off hS fun v hv => by rw [hh v hv]) rfl
  have hg : F.g (place₁ (y q) fun v : S => y v) = F.g fun v : (insert q S : Finset V) => y v :=
    F.g_congr (by ext b; simp [Option.exists])
  rw [← F.g_eq_V1, ← F.g_eq_V1, ← hg]
  linarith

end AbcFoundations.Tiling
