import Continuum.ShiftPairs
import UniversalDet.IterationRule

/- Adapted from UniversalDet.IterationLocal and IterationSigns. Row sizes are compared only from block boundaries. -/
namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet 
local notation "Ord" => UniversalDet.Ord

section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E F Y O : Z}
  {C : Coding D T} {p q s t : P} {i k b : Ord} {a : Alphabet C} {worlds : Bundle C}
  {L : Action P} {back : Bool}

theorem test_decoded (e : Decoded C F Y L b p q false i)
    (pres : T.Presentation) (w : Bundle C) (hi : i < T.endPt)
    (full : T.Complete L i) (s t : P) :
    signed C F Y i s = T.read t i ↔ T.Carries L b p q i s t := by
  constructor
  · intro eq g hg h hh pair
    have val := e.value s hg hh pair
    rw [eq] at val
    exact val
  · intro law
    ext ⟨u,x,y⟩
    rw [e.meaning,← pres.readNormal t i hi]
    constructor
    · rintro ⟨fix,tok,hit⟩
      refine ⟨fix,tok,?_⟩
      intro h hh hu
      have vk := global_valid pres (fun j hj z hz => (w.atCut j hj z hz).row) t hi hh
      refine ⟨vk,?_⟩
      obtain ⟨g,hg,pair⟩ := full.right h hh
      change (x,T.value i h y) ∈ T.entries t i h
      rw [law g hg h hh pair]
      exact hit g hg h hh pair hu
    · intro h
      refine ⟨h.1,h.2.1,?_⟩
      intro g hg r hr pair hu
      have hit : (x,T.value i r y) ∈ T.entries t i r := (h.2.2 r hr hu).2
      rw [law g hg r hr pair] at hit
      exact hit



end
section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E F Y O : Z}
  {C : Coding D T} {p q s t : P} {i k b : Ord} {a : Alphabet C} {worlds : Bundle C}
  {L : Action P} {back : Bool} {signs : Bool → Z}

theorem rules_of_signs (h : Signs a b p q signs) (pres : T.Presentation) (d : ModelsZF D)
    (worlds : Bundle C) : LocalRules C b p q (stepTable a (signs false)) := by
  let O := stepTable a (signs false)
  have ho : O ∈ D := stepTable_mem d a (h.ground false)
  have row (i : Ord) (hi : i ≤ T.endPt) : C.row O i ∈ C.candidates :=
    Coding.seq_right ((Coding.row_iff d a.height ho hi).mpr rfl)
  have read (back : Bool) (i : Ord) (hi : i < T.endPt) :=
    h.read back i hi _ (row _ hi.le) (C.action O) (fun _ _ => Iff.rfl)
  refine ⟨ho,?_,?_⟩
  · intro i hi change rule full kind s t
    apply (stepTable_iff d a (h.ground false) hi (row _ hi.le)
      (h.token false i hi _ (row _ hi.le) s)).trans
    exact test_decoded (read false i hi change rule full kind) pres worlds hi full s t
  · intro k hk change rule full kind back s
    have atI (i : Ord) (hi : i < k) := read back i (hi.trans_le hk) (change i hi)
      (rule i hi) (full i hi) (kind i hi)
    refine ⟨selectLabels C O (signs back) s k,
      select_ground d a ho (h.ground back) hk
        (fun i hi => h.token back i (hi.trans_le hk) _ (row _ (hi.le.trans hk)) s),?_,?_,?_⟩
    · rintro i _ u ⟨x,y⟩ he
      rw [selectLabels] at he
      split at he
      next hi =>
        have hm := ((atI i hi).meaning s u x y).mp he
        exact ⟨hm.1,hm.2.1⟩
      · exact False.elim he
    · intro i hi _
      exact ite_eq_right (not_lt_of_ge hi)
    · intro i hi g hg r hr pair
      rw [selectLabels,ite_eq_left hi]
      exact (atI i hi).value s hg hr pair

theorem homogeneous_of_signs (pres : T.Presentation) (d : ModelsZF D)
    (real : Realized E a worlds) (size : AtLeastThree worlds) (hb : b < T.endPt)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (data : ∀ p q, ∃ signs, Signs a b p q signs) :
    RelativeHomogeneous D C.poset a.relation (a.earlier b) := by
  apply homogeneous pres d real size hb tail
  intro p q
  obtain ⟨sig,h⟩ := data p q
  exact ⟨_,rules_of_signs h pres d worlds⟩

end

end
end CanonicalContinuum.Flat.Shift
