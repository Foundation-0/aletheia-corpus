import SmallRange.Continuous

namespace VerificationMaster.SmallRange
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
variable {M D N I K A B S R X Y F G U u v s t a b z x y i j : Z} {κ α β : Ord} {ι : Type}
open Classical
set_option maxHeartbeats 1000000

namespace Test

def Bad (M K : Z) := ChoiceSentence M ∧ Reg M K ∧
    ∃ I ∈ M, ∃ U ∈ M, Law M I U ∧ ¬ ∃ X ∈ U, ∃ b ∈ K, List M b X

theorem bad_code (k : ι) : Expressible fun M v => Bad M (v k) := by
  unfold Bad
  apply Expressible.conj
  · unfold ChoiceSentence
    firstOrder
  apply Expressible.conj (reg_code _)
  iterate 2 apply Expressible.bound
  apply Expressible.conj (law_code _ _)
  unfold List
  firstOrder

theorem bad_iff (m : ModelsZF M) (k : K ∈ M) :
    Bad M K ↔ ModelsZFC M ∧ Regular M K ∧ ∃ I U, IsMeasure M I U ∧ ¬Supported M K U := by
  rw [Bad,choice_sentence m,reg_iff m k]
  constructor
  · rintro ⟨c,r,I,i,U,u,t,n⟩
    refine ⟨⟨m,c⟩,r,I,U,(law_iff m i u).mp t,?_⟩
    rintro ⟨X,h,b,e,v⟩
    exact n ⟨X,h,b,e,(list_iff m (m.trans _ k e) (m.trans _ u h)).mpr v⟩
  rintro ⟨c,r,I,U,t,n⟩
  refine ⟨c.2,r,_,dom t,U,t.internal,(law_iff m (dom t) t.internal).mpr t,?_⟩
  rintro ⟨X,h,b,e,v⟩
  exact n ⟨X,h,b,e,(list_iff m (m.trans _ k e) (m.trans _ t.internal h)).mp v⟩

def formula : Form (Fin 1) := (bad_code (0 : Fin 1)).choose

theorem formula_iff (m : ModelsZF M) (k : K ∈ M) :
    Holds M formula (fun _ => K) ↔ Bad M K :=
  (bad_code (0 : Fin 1)).choose_spec M m.trans (fun _ => False)
    (fun _ => K) (fun _ => k)

def Cut (A x B : Z) := (∀ z ∈ B, z ∈ A ∧ z ∈ x) ∧ ∀ z ∈ A, z ∈ x → z ∈ B

theorem cut_iff : Cut A x B ↔ B = A ∩ x := by
  constructor
  · intro h
    ext z
    rw [mem_inter]
    exact ⟨h.1 _,fun t => h.2 _ t.1 t.2⟩
  rintro rfl
  exact ⟨fun _ t => mem_inter.mp t,fun _ a h => mem_inter.mpr ⟨a,h⟩⟩

def Earlier (M A K : Z) :=
  ∃ x ∈ K, ∃ B ∈ M, Cut A x B ∧ ∃ o ∈ M, Empty o ∧
    Holds (Construct.sectionL M o B) formula (fun _ => x)

theorem earlier_code (a k : ι) : Expressible fun M v => Earlier M (v a) (v k) := by
  unfold Earlier
  apply Expressible.bounded
  apply Expressible.bound
  apply Expressible.conj
  · unfold Cut
    firstOrder
  apply Expressible.bound
  apply Expressible.conj
  · unfold Empty
    firstOrder
  refine Block.change (Construct.truth_code (Forcing.erase formula) none (some none)
    (fun _ => some (some none))) ?_
  intro N w
  exact Forcing.erase_eq _ _ _ _

theorem earlier_iff (m : ModelsZF M) (a : A ∈ M) (k : K ∈ M) (q : K.IsOrdinal) :
    Earlier M A K ↔ ∃ x ∈ K, Bad (L M (A ∩ x)) x := by
  constructor
  · rintro ⟨x,l,B,b,e,o,_,v,t⟩
    obtain rfl := cut_iff.mp e
    obtain rfl := empty_iff.mp v
    exact ⟨x,l,(formula_iff (L.model m b) (L.all m b (m.trans _ k l) (q.mem l))).mp t⟩
  rintro ⟨x,l,p⟩
  have h := m.trans _ k l
  have b := m.intersection a h
  exact ⟨x,l,_,b,cut_iff.mpr rfl,∅,m.empty,empty_iff.mpr rfl,
    (formula_iff (L.model m b) (L.all m b h (q.mem l))).mpr p⟩
end Test

theorem Frame.earlier (w : Frame M I K U) (r : Regular M K) (a : A ∈ M)
    (s : A ⊆ K) (h : M = L M A) (n : ¬Supported M K U) : Test.Earlier M A K := by
  have k := w.index
  have d := w.discontinuous r a s h n
  have c : Test.Bad M K := (Test.bad_iff w.model k).mpr ⟨w.zfc,r,I,U,w.law,n⟩
  have v : Test.Bad w.target (w.up K) :=
    ((Test.bad_code (0 : Fin 1)).transfer w.elem w.model.trans w.trans
      (fun _ => K) (fun _ => k)).mp c
  have b : w.up A ∈ w.full.target := by
    rw [w.truncate r a s]
    exact w.full.world.1.intersection (w.full.elem.maps a)
      (w.full.trans _ (w.full.elem.maps k) d)
  apply ((Test.earlier_code (0 : Fin 2) 1).transfer w.full.elem w.model.trans w.full.trans
    ![A,K] (by intro j; fin_cases j; exact a; exact k)).mpr
  apply (Test.earlier_iff w.full.world.1 (w.full.elem.maps a) (w.full.elem.maps k)
    (w.full.ordinal k r.ordinal)).mpr
  refine ⟨w.up K,d,?_⟩
  rwa [← w.truncate r a s,← w.shared a h b]

end
end VerificationMaster.SmallRange
