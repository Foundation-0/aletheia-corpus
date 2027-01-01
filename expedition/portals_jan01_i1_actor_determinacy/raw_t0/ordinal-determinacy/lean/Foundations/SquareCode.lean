import Foundations.UnionZF

/-! A canonical enumeration with the square and the domain specified
by just one initial ordinal. The diagonal proves the lower bound. -/
namespace UniversalDet.Foundations.Join
noncomputable section
open ZFSet Search.Code Search.Code.Small Limit.Packing Iteration
variable {M K F D : Z} {γ : Ord} {ι : Type}

theorem diagonal_list (m : ModelsZF M) (hk : K ∈ M) :
    Lists M (prod K K) K := by
  let g := (prod (prod K K) K).sep (fun z => ∃ x ∈ K, ∃ y ∈ prod K K,
    z = pair y x ∧ y = pair x x)
  have c : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ x ∈ v (some 0), ∃ y ∈ v (some 1), v none = pair y x ∧ y = pair x x) := by firstOrder
  have hp := m.product hk hk
  have hg : g ∈ M := c.sep m (m.product hp hk) ![K,prod K K] (by
    intro i; fin_cases i; exact hk; exact hp)
  have spec {i x : Z} (h : pair i x ∈ g) : i = pair x x := by
    obtain ⟨a,_,b,_,e,r⟩ := (mem_sep.mp h).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact r
  refine ⟨g,hg,fun {_ _ _} h k => (pair_inj.mp ((spec h).symm.trans (spec k))).1,?_⟩
  intro x h
  have p := pair_mem_prod.mpr ⟨h,h⟩
  exact ⟨_,p,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨p,h⟩,_,h,_,p,rfl,rfl⟩⟩

theorem square_list (m : ModelsZF M) (card : CardinalIn M γ) (big : Ordinal.omega0 ≤ γ) :
    ∃ F ∈ M, Ordered M γ.toZFSet (prod γ.toZFSet γ.toZFSet) γ.toZFSet F ∧
      Covers γ.toZFSet (prod γ.toZFSet γ.toZFSet) F := by
  obtain ⟨D,hd,o,s,F,hf,h,c⟩ := enumerate m card big
  have e : D = γ.toZFSet := by
    rcases o.mem_trichotomous (isOrdinal_toZFSet γ) with l|r|u
    · obtain ⟨i,lt,rfl⟩ := Ordinal.mem_toZFSet_iff.mp l
      have a : Lists M i.toZFSet (prod γ.toZFSet γ.toZFSet) := ⟨F,hf,isFunc_unique h.1,c⟩
      exact ((a.chain (diagonal_list m card.1) m hd (m.product card.1 card.1) card.1).contra
        m card lt).elim
    · exact r
    exact (mem_irrefl _ (s u)).elim
  subst D
  exact ⟨_,hf,h,c⟩

def Grid (M K F : Z) :=
  ∃ P ∈ M, (∀ z ∈ M, z ∈ P ↔ ∃ a ∈ K, ∃ b ∈ K, z = pair a b) ∧ Ordered M K P K F

theorem grid_code (k f : ι) : Expressible (fun W v => Grid W (v k) (v f)) := by
  unfold Grid
  apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  apply ordered_code

theorem grid_iff (m : ModelsZF M) (hk : K ∈ M) : Grid M K F ↔ Ordered M K (prod K K) K F := by
  refine ⟨?_,fun r => ⟨_,m.product hk hk,fun _ _ => mem_prod,r⟩⟩
  rintro ⟨P,hp,t,r⟩
  have e : P = prod K K := by
    ext z
    exact ⟨fun k => mem_prod.mpr ((t z (m.trans _ hp k)).mp k),
      fun k => (t z (m.trans _ (m.product hk hk) k)).mpr (mem_prod.mp k)⟩
  rwa [← e]

end
end UniversalDet.Foundations.Join
