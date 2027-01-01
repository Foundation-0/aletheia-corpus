import VerificationMaster.Samples
import Foundations.HullCollapse

namespace VerificationMaster.SC
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Search.Code.Small Measure TA Boundary
variable {M I U J W F A B X Y R x y H T D S : Z} {δ κ η α β : Ord} {p : Z → Z → Prop}

open Foundations Tower
variable {P : Z → Prop}

theorem Samples.requires (m : ModelsZF M) (v : Samples M W U δ) (h : Hull.Require M W P) :
    AE U P := by
  obtain ⟨R,g,b⟩ := h
  have w := v.ground
  have k := v.law
  have t : AE U (Closes R W) := by
    apply AE.count m k g (P := fun F s => Tower.Closed W F s)
    · unfold Tower.Closed Tower.Link; model
    intro F a
    obtain ⟨hf,s⟩ := book_iff.mp ((countable_parts g).2 a)
    apply v.normal (fun x H => ∀ y ∈ H, ∀ z ∈ W, Tower.Link F x y z → z ∈ H)
    · unfold Rule Tower.Link; model
    intro x hx
    have tx := m.trans _ w hx
    apply v.normal (fun y H => ∀ z ∈ W, Tower.Link F x y z → z ∈ H)
    · unfold Rule Tower.Link; model
    intro y hy
    obtain ⟨z,hz,r⟩ := s.2 _ (pair_mem_prod.mpr ⟨hx,hy⟩)
    exact (v.fine z (pair_mem_prod.mp (s.1 hz)).2).mono k fun H _ a z _ h => (r _ h).symm ▸ a
  exact t.mono k fun H r => b H (mem_powers.mp r).2

theorem Samples.contains (v : Samples M W U δ)
    (t : J ∈ δ.toZFSet) (s : J ⊆ W) :
    AE U fun H => ∀ x ∈ J, x ∈ H :=
  v.closed _ t _ (by unfold Rule; model) fun _ i => v.fine _ (s i)

theorem Samples.initial (m : ModelsZF M) (v : Samples M W U δ)
    (d : δ.toZFSet ∈ M) (s : δ.toZFSet ⊆ W) :
    AE U fun H => (H ∩ δ.toZFSet).IsTransitive := by
  have k := v.law
  have p : Rule M (fun x H => x ∈ δ.toZFSet → ∀ i ∈ x, i ∈ H) := by unfold Rule; model
  refine (v.normal _ p ?_).mono k ?_
  · intro x _
    by_cases h : x ∈ δ.toZFSet
    · exact (v.contains h (fun _ z => s ((isOrdinal_toZFSet _).isTransitive _ h z))).mono k
        fun _ _ g _ => g
    exact .of_all k fun _ _ a => (h a).elim
  intro H _ a x u i z
  obtain ⟨l,t⟩ := mem_inter.mp u
  exact mem_inter.mpr ⟨a x l t i z,(isOrdinal_toZFSet _).isTransitive _ t z⟩

theorem Samples.pin (m : ModelsZF M) (v : Samples M W U δ)
    (r : Rule M p) (h : AE U fun H => ∃ x ∈ H, p x H) :
    ∃ x ∈ W, AE U (p x) := by
  by_contra! bad
  have k := v.law
  have z := v.normal (fun x H => ¬p x H) (Rel.neg r) fun x i =>
    AE.other (bad x i) m k (r.fixed x (m.trans _ v.ground i))
  obtain ⟨_,_,⟨x,hx,l⟩,a⟩ := (h.and k z).get k
  exact a x hx l

end
end VerificationMaster.SC
