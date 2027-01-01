import ExteriorHigh.TowerCode
namespace UniversalDet.ExteriorHigh
noncomputable section
open ZFSet Search.Code Search.Code.Small Foundations Limit
variable {M W X A Y U V T H P R g : Z} {π : Z → Z}

open Descriptive Foundations.Tower Companion
variable {K L B I C F D O Q S Z' a b p q r i j k n o y z f x : Z} {χ μ : Ord} {ι : Type}

def View (M O X K L T A : Z) :=
  (∀ p ∈ M, ∀ u ∈ M, pair p u ∈ L → ∃ b ∈ u, ∀ q ∈ b, pair p q ∈ T) ∧
  (∀ x ∈ M, IsFunc O X x → (Path M O X K T x ↔ x ∈ A))

theorem view_code : Expressible (fun M (v : Fin 6 → Z) =>
    View M (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) := by
  unfold View Path Node
  firstOrder

theorem view_iff {μ : List (Letter X) → Z} (m : ModelsZF M) (hx : X ∈ M)
    (hk : K ∈ M) (hl : labels μ ∈ M) (t : tree (Letter X × Letter K)) :
    View M omegaZ X K (labels μ) (treeZ t) A ↔
      (∀ l : List (Letter X), ∃ B ∈ μ l, ∀ p ∈ B, pair (posZ l) p ∈ treeZ t) ∧
      ∀ x : Play (Letter X), playZ x ∈ M → (Projects t (Tracks M K) x ↔ playZ x ∈ A) := by
  constructor
  · rintro ⟨a,b⟩
    exact ⟨fun l => a _ (posZ_internal m hx l) _ (label_mem m hl l) ((label_at l).mpr rfl),
      fun x i => (path_iff m hx hk t x).symm.trans (b _ i (play_isFunc x))⟩
  rintro ⟨a,b⟩
  constructor
  · intro p _ u _ j
    obtain ⟨l,e⟩ := mem_range.mp j
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact a l
  intro x i f
  obtain ⟨x,rfl⟩ := isFunc_iff_play.mp f
  exact (path_iff m hx hk t x).trans (b _ i)

def Data (M O X K L T A a : Z) :=
  Table M O X L ∧ Levels M O K a X L ∧ Coherent M O K X L ∧
  Represents M O X K L A ∧ Tree M O X K T ∧ View M O X K L T A

theorem describe (m : ModelsZF M) (hx : X ∈ M) :
    Flow.Rich M X A χ ↔ ∃ K ∈ M, ∃ L ∈ M, ∃ T ∈ M,
      Data M omegaZ X K L T A χ.toZFSet := by
  constructor
  · rintro ⟨K,μ,h,j,r,t,i,v⟩
    have k := h.support
    have l := h.internal
    exact ⟨K,k,_,l,_,i,(table_iff m hx l).mpr ⟨μ,rfl,j⟩,
      (levels_iff m hx k l).mpr (fun p => ⟨h.measure p,h.complete p⟩),
      (coherent_iff m hx k l).mpr h.projects,(represents_iff m hx l).mpr r,
      tree_code m hx k t,(view_iff m hx k l t).mpr v⟩
  rintro ⟨K,k,L,l,T,i,d,c,p,r,b,v⟩
  obtain ⟨μ,rfl,j⟩ := (table_iff m hx l).mp d
  obtain ⟨t,rfl⟩ := read_tree m hx k b
  have h := (levels_iff m hx k l).mp c
  exact ⟨K,μ,⟨k,l,fun x => (h x).1,fun x => (h x).2,(coherent_iff m hx k l).mp p⟩,j,
    (represents_iff m hx l).mp r,t,i,(view_iff m hx k l t).mp v⟩

end
end UniversalDet.ExteriorHigh
