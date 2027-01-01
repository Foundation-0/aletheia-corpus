import UniversalDet.CollectNames
/-! Collection from Replacement via minimum ranks in the transitive
ground. No choice of names from families is made in that model. -/
namespace UniversalDet.Forcing
noncomputable section
open ZFSet Iteration

abbrev Binary (α : Type) := Z → Env α → Z → Z → Prop
def Definable {α : Type} (T : Binary α) :=
  ∀ {β : Type} (f : α → β) (x y : β),
    Expressible (fun M v => T M (v ∘ f) (v x) (v y))

variable {M I x : Z} {α : Type} {T : Binary α}

def Minimum (T : Binary α) (M : Z) (v : Env α) (x a : Z) :=
  ((¬ ∃ y ∈ M, T M v x y) ∧ ∀ z ∈ a, ¬ z = z) ∨
    (∃ y ∈ M, T M v x y ∧ RankIs M y a ∧
      ∀ z ∈ M, T M v x z → ∀ b ∈ a, ¬ RankIs M z b)

theorem minimum_code (h : Definable T) : Definable (Minimum T) := by
  intro β f x y
  unfold Minimum
  apply Expressible.disj
  · apply Expressible.conj
    · apply Expressible.neg
      apply Expressible.bound
      exact h (some ∘ f) (some x) none
    · firstOrder
  apply Expressible.bound
  apply Expressible.conj
  · exact h (some ∘ f) (some x) none
  apply Expressible.conj
  · apply rank_is
  apply Expressible.univ
  apply Expressible.impl
  · exact h (some ∘ some ∘ f) (some (some x)) none
  apply Expressible.boundedAll
  apply Expressible.neg
  apply rank_is

theorem minimum_exists (m : ModelsZF M) (v : Env α) (x : Z) :
    ∃! a, a ∈ M ∧ Minimum T M v x a := by
  by_cases t : ∃ y ∈ M, T M v x y
  · obtain ⟨y,⟨hy,h⟩,least⟩ :=
      (InvImage.wf ZFSet.rank (inferInstance : WellFoundedLT Ord)).has_min
        {z | z ∈ M ∧ T M v x z} t
    have l (z : Z) (hz : z ∈ M) (k : T M v x z) : y.rank ≤ z.rank :=
      le_of_not_gt (least z ⟨hz,k⟩)
    have ry := m.rankOrdinal hy
    refine ⟨_,⟨ry,.inr ⟨y,hy,h,(rankIs_iff m hy ry).mpr rfl,?_⟩⟩,?_⟩
    · intro z hz k b hb e
      rw [(rankIs_iff m hz (m.trans _ ry hb)).mp e] at hb
      exact not_lt.mpr (l z hz k) (Ordinal.toZFSet_mem_toZFSet_iff.mp hb)
    · rintro a ⟨ha,w⟩
      obtain ⟨z,hz,k,r,low⟩ := w.resolve_left fun no => no.1 t
      have eq := (rankIs_iff m hz ha).mp r
      have top : z.rank ≤ y.rank := by
        apply le_of_not_gt
        intro e
        have d : y.rank.toZFSet ∈ a := by rw [eq]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr e
        exact low y hy h _ d ((rankIs_iff m hy ry).mpr rfl)
      exact eq.trans (congrArg Ordinal.toZFSet (le_antisymm top (l _ hz k)))
  · refine ⟨∅,⟨m.empty,.inl ⟨t,fun z h => (notMem_empty z h).elim⟩⟩,?_⟩
    rintro a ⟨_,w⟩
    have e := (w.resolve_right fun ⟨y,hy,h,_⟩ => t ⟨y,hy,h⟩).2
    exact ZFSet.ext fun z => ⟨fun hz => (e z hz rfl).elim,fun hz => (notMem_empty z hz).elim⟩

theorem collection [Fintype α] (m : ModelsZF M) (hi : I ∈ M)
    (h : Definable T) {v : Env α} (hv : InModel M v) :
    ∃ B ∈ M, ∀ x ∈ I, (∃ y ∈ M, T M v x y) → ∃ y ∈ B, T M v x y := by
  let e := Fintype.equivFin α
  let w := v ∘ e.symm
  have he : w ∘ e = v := funext fun i => congrArg v (e.symm_apply_apply i)
  have eh := minimum_code h (some ∘ some ∘ e) (some none) none
  have fixed (y x : Z) : bindVar y (bindVar x w) ∘ (some ∘ some ∘ e) = v := he
  have tot (x : Z) (_ : x ∈ I) :
      ∃! y, y ∈ M ∧ Minimum T M
        (bindVar y (bindVar x w) ∘ (some ∘ some ∘ e)) x y := by
    simp only [fixed]
    exact minimum_exists m v x
  obtain ⟨A,ha,eq⟩ := eh.repl m hi w (fun i => hv _) tot
  refine ⟨rankIn M A.rank,m.rank_mem (m.rankOrdinal ha),?_⟩
  intro x hx ok
  obtain ⟨a,⟨k,r⟩,_⟩ := minimum_exists (T := T) m v x
  have aa : a ∈ A := by
    refine (eq a).mpr ⟨k,x,hx,?_⟩
    change Minimum T M (bindVar a (bindVar x w) ∘ (some ∘ some ∘ e)) x a
    rwa [fixed]
  obtain ⟨y,hy,d,j,_⟩ := r.resolve_left fun n => n.1 ok
  have l := rank_lt_of_mem aa
  rw [(rankIs_iff m hy k).mp j,Ordinal.rank_toZFSet] at l
  exact ⟨y,rankIn_iff.mpr ⟨hy,l⟩,d⟩
end
end UniversalDet.Forcing
