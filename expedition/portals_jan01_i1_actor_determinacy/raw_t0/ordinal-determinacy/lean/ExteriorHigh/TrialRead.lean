import ExteriorHigh.TrialBranch
namespace UniversalDet.ExteriorHigh.Flow
noncomputable section
open Foundations ZFSet Search.Code Search.Code.Small Iteration Order Preserve
open Foundations.Tower Foundations.Stretch Companion Successor Forcing
open Foundations.Program Foundations.Auxiliary Foundations.Band
open Foundations.Race (AtNode Deck Ready Frame Bid Stream Can Landing Landed Answer Answered Past Stored
  State Linked Request Motion FromParent Route Round init Upper Scale Logged Listed Interlace Low)
variable {M P X Y Z' C Q R S T E K U V G F A B I J L H D a w : Z}
variable {α β κ δ η ζ : Ord} {ι : Type} {n : ℕ}
variable {j ρ : Z → Z}

variable {p q v z i k j' t f y x o u b c : Z}
open Descriptive

def Good (K X : Z) (x : Play (Letter K)) (i : ℕ) :=
  Grant K X (left x i).val (right x i).val

def Chose (L : Z) (x : Play (Letter K)) (i : ℕ) :=
  pair (posZ (prefixAt (right x) i)) (left x i).val ∈ L

def Reports (x : Play (Letter K)) (r : Play (Letter X)) :=
  ∀ i, ∃ v ∈ K, ∃ w ∈ K, Auxiliary.Record K v w (r i).val (right x i).val

theorem record_unique {v' w' x' : Z} (g : Auxiliary.Record K v w x z)
    (h : Auxiliary.Record K v' w' x' z) : x = x' := by
  obtain ⟨_,_,rfl,a⟩ := g
  obtain ⟨_,_,rfl,b⟩ := h
  exact (pair_inj.mp (pair_inj.mp (a.symm.trans b)).2).2

theorem report_match {x : Play (Letter K)} {r : Play (Letter X)} (h : Reports x r)
    (i : ℕ) : Matches X K (natZ i) (posZ (prefixAt r i)) (posZ (prefixAt (right x) i)) := by
  intro j hj
  obtain ⟨j,l,rfl⟩ := natZ_cases hj
  obtain ⟨v,a,w,b,g⟩ := h j
  exact ⟨_,(r j).property,(entry_pre _ l).mpr rfl,v,a,w,b,_,(right x j).property,
    (entry_pre _ l).mpr rfl,g⟩

theorem match_eq {x : Play (Letter K)} {r : Play (Letter X)} (h : Reports x r)
    {i : ℕ} (f : IsFunc (natZ i) X p) (g : Matches X K (natZ i) p (posZ (prefixAt (right x) i))) :
    p = posZ (prefixAt r i) := by
  have e (j : ℕ) (l : j < i) : pair (natZ j) (r j).val ∈ p := by
    obtain ⟨_,_,u,_,_,_,_,_,_,a,b⟩ := g _ (natZ_lt.mpr l)
    obtain rfl := (entry_pre _ l).mp a
    obtain ⟨_,_,_,_,v⟩ := h j
    rwa [← record_unique b v]
  ext z
  constructor
  · intro t
    obtain ⟨j,hj,y,_,rfl⟩ := mem_prod.mp (f.1 t)
    obtain ⟨j,l,rfl⟩ := natZ_cases hj
    exact (entry_pre _ l).mpr ((f.2 _ hj).unique (e j l) t)
  intro t
  obtain ⟨j,l,rfl⟩ := (Match.history_mem _ _ _).mp t
  exact e j l

theorem chose_of_branch {x : Play (Letter K)} {y : Play (Letter (markers U))}
    (t : ∀ i, exam M X L T x y i) (i : ℕ) (g : ∀ j < i, Good K X x j) : Chose L x i := by
  apply (t i).2.1
  rcases (t i).1 with a|a
  · obtain ⟨j,e⟩ := omegaZ_cases a
    rcases lt_trichotomy i j with l|l|l
    · exact .inl (e.symm ▸ natZ_lt.mpr l)
    · exact .inr ((congrArg natZ l).trans e)
    exact False.elim ((t j).2.2.1 e (g j l))
  exact .inl (a.symm ▸ natZ_in_omega _)

theorem projects_bad (m : ModelsZF M) (hk : K ∈ M) (hu : U ∈ M)
    {E : Z} (d : ModelsZF E) (lo : M ⊆ E) {x : Play (Letter K)}
    (h : ∀ i, Chose L x i) (i : ℕ) (g : ¬ Good K X x i) :
    Projects (gameTree M K X U L T) (Tracks E _) x := by
  let a : Letter (markers U) := ⟨_,mark_nat i⟩
  refine ⟨_,const_mem d (lo (markers_mem m hu)) a,(branch_iff m hk hu _ _).mpr ?_⟩
  intro j
  exact ⟨.inl (natZ_in_omega i),fun _ => h j,
    fun b => (natZ_inj.mp b).symm ▸ g,fun b => False.elim (ZFSet.mem_irrefl _ (b ▸ natZ_in_omega i))⟩

end
end UniversalDet.ExteriorHigh.Flow
