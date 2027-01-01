import Foundations.SectionFilter

/-! Restriction of countable subsets between nested supports. The
ordinary tower seed test transfers the full club filter, in both
directions, even when the smaller support is empty. -/
namespace UniversalDet.Foundations.Projection
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor
variable {M X U A V L : Z} {ι : Type}

def pull (V X A : Z) := V.sep fun a => ∃ b ∈ A, Restricts X a b

def Rule (V X A L : Z) :=
  (∀ a ∈ L, a ∈ V) ∧ ∀ a ∈ V, a ∈ L ↔ ∃ b ∈ A, Restricts X a b

theorem rule_code (v x a l : ι) :
    Expressible (fun _ r => Rule (r v) (r x) (r a) (r l)) := by
  unfold Rule Restricts
  firstOrder

theorem rule_iff : Rule V X A L ↔ L = pull V X A := by
  constructor
  · rintro ⟨s,t⟩
    ext a
    exact ⟨fun h => mem_sep.mpr ⟨s _ h,(t _ (s _ h)).mp h⟩,
      fun h => (t _ (mem_sep.mp h).1).mpr (mem_sep.mp h).2⟩
  rintro rfl
  exact ⟨fun _ h => (mem_sep.mp h).1,fun _ k => mem_sep.trans (and_iff_right k)⟩

theorem pull_mem (m : ModelsZF M) (hv : V ∈ M) (hx : X ∈ M) (ha : A ∈ M) :
    pull V X A ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ b ∈ v (some 1), Restricts (v (some 0)) (v none) b) := by
    unfold Restricts
    firstOrder
  exact c.sep m hv ![X,A] (by intro i; fin_cases i; exact hx; exact ha)

theorem club (m : ModelsZFC M) (high : Companion.Abundant M)
    (hx : X ∈ M) (hu : U ∈ M) (s : X ⊆ U)
    (ha : A ∈ M) (k : A ⊆ CountableIn M X) :
    OnClub M X A ↔ OnClub M U (pull (CountableIn M U) X A) := by
  obtain ⟨δ,lt,lim,⟨t⟩⟩ := high _ (m.1.rankOrdinal hu)
  let V := CountableIn M U
  let L := pull V X A
  have hv := countable_in m.1 hu
  have hl := pull_mem m.1 hv hx ha
  rw [seed_iff m hx lim ((rank_mono s).trans_lt lt) t ha k,seed_iff m hu lim lt t hl sep_subset]
  apply forall_congr'
  intro i
  let j := t.images i
  have h : Rule (j.map V) (j.map X) (j.map A) (j.map L) :=
    ((rule_code (ι := Fin 4) 0 1 2 3).transfer j.elem m.1.trans j.trans ![V,X,A,L]
      (by intro n; fin_cases n; exact hv; exact hx; exact ha; exact hl)).mp (rule_iff.mpr rfl)
  have q := h.2 _ (t.domain U hu lt i)
  have r := restrict_seed m.1 j hx hu s
  exact ⟨fun l => q.mpr ⟨_,l,r⟩,fun l => by
    obtain ⟨b,hb,d⟩ := q.mp l
    rwa [← d.unique r]⟩

end
end UniversalDet.Foundations.Projection
