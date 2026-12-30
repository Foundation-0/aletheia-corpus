module

public import AbcConjecture.Foundations.Tiling.Nodes

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.NodeBodies
variable {B A A' : Type} [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
  {R : Set E2} {G : ℝ} {F : Flat} {ψ : NodeObjectPoint R B G}

theorem g_eq_halfPerimeter_range (F : Flat) (y : A → E2) : F.g y = HalfPerimeter (Set.range y) := by
  rw [← V1_eq_halfPerimeter]
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [PFun.g, F.onePlace _ _ fun u => hA.elim u, zero_div, Subsingleton.elim y fun _ => 0, V1_const]
  · exact F.g_eq_V1 y

theorem I_mono (ψ : NodeObjectPoint R B G) (b : B) {pos : A → R} {pos' : A' → R} (h : Set.range pos ⊆ Set.range pos') :
    ψ.I b pos ≤ ψ.I b pos' := by
  choose f hf using fun a => h ⟨a, rfl⟩
  have := ψ.I_comp_le b pos' f
  rwa [show pos' ∘ f = pos from funext hf] at this

section
variable (hG : 0 < G) (h : ψ.Extends F.toPFun Subtype.val id)
include hG h

private theorem I_tell_one [Nonempty A] (b : B) (pos : A → R) (q : R) {pos' : A' → R}
    (hp : Set.range pos' ⊆ insert q (Set.range pos)) :
    ψ.I b pos' ≤ ψ.I b pos +
      (HalfPerimeter (Subtype.val '' insert q (Set.range pos)) - HalfPerimeter (Subtype.val '' Set.range pos)) := by
  have ht := ψ.I_tell hG (F := F.toPFun.comap Subtype.val) (fun T y => h T y) b pos q
  have hr : Set.range (fun o : Option A => o.elim q pos) = insert q (Set.range pos) := by
    ext p
    simp [Option.exists, eq_comm]
  rw [PFun.comap_g, PFun.comap_g, g_eq_halfPerimeter_range, g_eq_halfPerimeter_range, Set.range_comp, Set.range_comp, hr] at ht
  exact (I_mono ψ b (hp.trans hr.ge)).trans ht

private theorem I_tell_finset [Nonempty A'] (b : B) (pos' : A' → R) (Z : Finset R) :
    ∀ (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), Set.range pos ⊆ Set.range pos' ∪ Z →
      ψ.I b pos ≤ ψ.I b pos' + (HalfPerimeter (Subtype.val '' (Set.range pos' ∪ Z)) - HalfPerimeter (Subtype.val '' Set.range pos')) := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    intro A _ _ pos hp
    simpa using I_mono ψ b (by simpa using hp)
  | insert q Z _ ih =>
    intro A _ _ pos hp
    let pos₀ : A' ⊕ Z → R := Sum.elim pos' Subtype.val
    have hr : Set.range pos₀ = Set.range pos' ∪ Z := by
      rw [Set.Sum.elim_range, Subtype.range_val]
    rw [coe_insert, Set.union_insert] at hp ⊢
    have h1 := I_tell_one hG h b pos₀ q (hr ▸ hp)
    have h2 := ih _ pos₀ hr.le
    rw [hr] at h1
    linarith

theorem I_le_of_subset [Nonempty A'] (b : B) {K : Set E2} (hK : Bornology.IsBounded K) (pos : A → R)
    (hp : ∀ a, (pos a : E2) ∈ K) (pos' : A' → R) (hp' : ∀ a, (pos' a : E2) ∈ K) :
    ψ.I b pos ≤ HalfPerimeter K + (ψ.I b pos' - HalfPerimeter (Set.range (Subtype.val ∘ pos'))) := by
  classical
  have h1 := I_tell_finset hG h b pos' (univ.image pos) A pos (by simp)
  have h2 : HalfPerimeter (Subtype.val '' (Set.range pos' ∪ (univ.image pos : Finset R))) ≤ HalfPerimeter K := by
    refine firstIntrinsicVolume_mono ?_ hK
    rintro _ ⟨p, ⟨a, rfl⟩ | hp₀, rfl⟩
    · exact hp' a
    · obtain ⟨a, -, rfl⟩ := mem_image.1 hp₀
      exact hp a
  rw [Set.range_comp]
  linarith

theorem I_le_of_dist (b : B) (pos pos' : A → R) {δ : ℝ} (hd : ∀ a, dist (pos a : E2) (pos' a) ≤ δ) :
    ψ.I b pos ≤ ψ.I b pos' + Fintype.card A * δ := by
  have hm := ψ.I_move hG (F := F.toPFun.comap Subtype.val) (fun T y => h T y) b pos' pos
  refine hm.trans (add_le_add le_rfl ?_)
  rw [← nsmul_eq_mul, ← card_univ]
  refine sum_le_card_nsmul _ _ _ fun a _ => ?_
  rw [PFun.comap_d, F.eucl, dist_comm]
  exact hd a
end

end AbcFoundations.Tiling.NodeBodies
