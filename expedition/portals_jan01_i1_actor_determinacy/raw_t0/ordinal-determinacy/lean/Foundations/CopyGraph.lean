import Foundations.CopyTruth

/-! The comparison map is a set in the common enclosing model.
Its definition only needs the three graphs and their domains. -/
namespace UniversalDet.Foundations.Copy
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}

def matchRel : Forcing.Binary (Fin 5) := fun W v x y =>
  ∀ F ∈ v 0, ∀ a ∈ v 1, ∀ G ∈ W, ∀ H ∈ W, ∀ b ∈ W,
    pair F G ∈ v 2 → pair F H ∈ v 3 → pair a b ∈ v 4 → pair a x ∈ G → pair b y ∈ H

theorem match_code : Definable matchRel := by
  intro β v x y
  unfold matchRel
  firstOrder

theorem match_iff (m : M.IsTransitive)
    (f : graphOn Q j ∈ M) (u : graphOn Q k ∈ M) (v : graphOn J τ ∈ M) :
    matchRel M ![Q,J,graphOn Q j,graphOn Q k,graphOn J τ] x y ↔ Matches Q J j k τ x y := by
  constructor
  · intro h F a b c
    have r : pair F (j F) ∈ graphOn Q j := pair_graphOn.mpr ⟨a,rfl⟩
    have s : pair F (k F) ∈ graphOn Q k := pair_graphOn.mpr ⟨a,rfl⟩
    have t : pair b (τ b) ∈ graphOn J τ := pair_graphOn.mpr ⟨c,rfl⟩
    exact h F a b c _ (snd_in m (m _ f r)) _ (snd_in m (m _ u s)) _
      (snd_in m (m _ v t)) r s t
  intro h F a b c G _ H _ z _ r s t
  obtain rfl := (pair_graphOn.mp r).2
  obtain rfl := (pair_graphOn.mp s).2
  obtain rfl := (pair_graphOn.mp t).2
  exact h F a b c

namespace Frame
variable (d : Frame Q D Y I J j k τ)
include d

theorem graph (m : ModelsZF M) (q : Q ∈ M) (b : J ∈ M) (p : D ∈ M) (a : Y ∈ M)
    (f : graphOn Q j ∈ M) (u : graphOn Q k ∈ M) (v : graphOn J τ ∈ M)
    (g : Generates Q D J j) (h : ∀ x ∈ D, σ x ∈ Y ∧ Matches Q J j k τ x (σ x)) :
    graphOn D σ ∈ M := by
  let w := ![Q,J,graphOn Q j,graphOn Q k,graphOn J τ]
  have t : InModel M w := by
    intro i; fin_cases i; exact q; exact b; exact f; exact u; exact v
  have e : graphOn D σ = Tower.relation matchRel M w D Y := by
    ext z
    constructor
    · intro r
      obtain ⟨_,l,rfl⟩ := mem_graphOn.mp r
      exact relation_iff.mpr ⟨l,(h _ l).1,(match_iff m.trans f u v).mpr (h _ l).2⟩
    intro r
    obtain ⟨_,l,_,_,rfl,o⟩ := (mem_sep.mp r).2
    exact pair_graphOn.mpr ⟨l,d.unique g l ((match_iff m.trans f u v).mp o) (h _ l).2⟩
  rw [e]
  exact relation_mem m match_code t p a

theorem copy (m : ModelsZF M) (q : Q ∈ M) (b : J ∈ M) (p : D ∈ M) (a : Y ∈ M)
    (f : graphOn Q j ∈ M) (u : graphOn Q k ∈ M) (v : graphOn J τ ∈ M)
    (g : Generates Q D J j) :
    ∃ σ, graphOn D σ ∈ M ∧ Elementary (fun _ => False) D Y σ ∧
      (∀ z ∈ J, σ z = τ z) ∧ ∀ x ∈ Q, σ (j x) = k x := by
  have t (x) : ∃ y, x ∈ D → y ∈ Y ∧ Matches Q J j k τ x y := by
    by_cases i : x ∈ D
    · obtain ⟨_,s,r⟩ := d.matching g i
      exact ⟨_,fun _ => ⟨s,r⟩⟩
    exact ⟨∅,fun b => (i b).elim⟩
  choose σ h using t
  exact ⟨_,d.graph m q b p a f u v g h,d.elementary g h,fun _ i =>
    d.same_seed g i (h _ (d.source i)).2,fun _ i =>
    d.commute g i (h _ (d.first.maps i)).2⟩

end Frame
end
end UniversalDet.Foundations.Copy
