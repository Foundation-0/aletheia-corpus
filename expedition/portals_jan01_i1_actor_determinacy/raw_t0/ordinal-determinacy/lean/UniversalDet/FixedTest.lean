import UniversalDet.SuccessorCompare

/-!
# Ground tests on enlarged supports

To test a particular set S of ordinal outputs, it suffices to recover
its inverse image on a club. The support of the recovered test can
include the forcing conditions and the countable traces.
-/
namespace UniversalDet.Fixed
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing
variable {D M X Y F S Z' T L a : Z}

def Test (D X Y F S a : Z) :=
  ∃ x ∈ CountableIn D X, Restricts X a x ∧ ∃ v ∈ Y, pair x v ∈ F ∧ v ∈ S

def agreement (D X Y F S Z' T : Z) :=
  (CountableIn D Z').sep (fun a => a ∈ T ↔ Test D X Y F S a)

def answers (D X Y F S L : Z) := L.sep (Test D X Y F S)

theorem answers_in (d : ModelsZF D) (m : ModelsZF M) (sub : D ⊆ M)
    (hx : X ∈ D) (hy : Y ∈ D) (hf : F ∈ M) (hs : S ∈ D) (hl : L ∈ D) :
    answers D X Y F S L ∈ M := by
  have code : Expressible (fun _ (v : Option (Fin 5) → Z) =>
      ∃ x ∈ v (some 0), Restricts (v (some 1)) (v none) x ∧
        ∃ y ∈ v (some 2), pair x y ∈ v (some 3) ∧ y ∈ v (some 4)) := by
    unfold Restricts
    firstOrder
  exact code.sep m (sub hl) ![CountableIn D X,X,Y,F,S] (by
    intro i; fin_cases i
    · exact sub (countable_in d hx)
    · exact sub hx
    · exact sub hy
    · exact hf
    · exact sub hs)

theorem test_iff {x v : Z} (fn : IsFunc (CountableIn D X) Y F)
    (hx : x ∈ CountableIn D X) (r : Restricts X a x) (val : pair x v ∈ F) :
    Test D X Y F S a ↔ v ∈ S := by
  constructor
  · rintro ⟨y,_,q,t,_,l,ht⟩
    obtain rfl := r.unique q
    exact (fn.2 _ hx).unique l val ▸ ht
  exact fun k => ⟨x,hx,r,v,(pair_mem_prod.mp (fn.1 val)).2,val,k⟩

theorem test_restrict {U b : Z} (sub : X ⊆ U) (r : Restricts U a b) :
    Test D X Y F S a ↔ Test D X Y F S b := by
  have eq (x : Z) : Restricts X a x ↔ Restricts X b x := by
    constructor
    · intro k
      exact ⟨fun z hz => ⟨(k.1 z hz).1,r.2 z (k.1 z hz).2 (sub (k.1 z hz).1)⟩,
        fun z hz => k.2 z (r.1 _ hz).2⟩
    intro k
    exact ⟨fun z hz => ⟨(k.1 z hz).1,(r.1 z (k.1 z hz).2).2⟩,
      fun z hz h => k.2 z (r.2 z hz (sub h)) h⟩
  simp only [Test,eq]

end
end UniversalDet.Fixed
