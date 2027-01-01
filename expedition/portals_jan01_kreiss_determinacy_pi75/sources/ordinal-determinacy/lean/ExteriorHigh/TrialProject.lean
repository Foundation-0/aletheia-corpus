import ExteriorHigh.TrialRead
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

variable {x : Play (Letter K)} {y : Play (Letter (markers U))}
  {r : Play (Letter X)} {t : tree (Letter X × Letter U)}

theorem shifted {i : ℕ} (s : Shift omegaZ U (natZ i) (posZ (prefixAt y (2*i+1+1))) q)
    {j : ℕ} (l : j < i) :
    pair (natZ j) (y (j+1)).val ∈ q ∧ (y (j+1)).val ∈ U := by
  obtain ⟨_,_,h,_,a,b,c⟩ := s.2 _ (natZ_lt.mpr l)
  obtain rfl := (succ_iff _ _).mp h
  obtain rfl := (entry_pre _ (i := j+1) (by omega)).mp c
  exact ⟨b,a⟩

theorem shift_eq {i : ℕ} (s : Shift omegaZ U (natZ i) (posZ (prefixAt y (2*i+1+1))) q)
    {v : Play (Letter U)} (e : ∀ j, (v j).val = (y (j+1)).val) :
    q = posZ (prefixAt v i) := by
  ext z
  constructor
  · intro a
    obtain ⟨j,hj,_,_,rfl⟩ := mem_prod.mp (s.1.1 a)
    obtain ⟨j,l,rfl⟩ := natZ_cases hj
    exact (entry_pre _ l).mpr ((e j).trans ((s.1.2 _ hj).unique (shifted s l).1 a))
  intro a
  obtain ⟨j,l,rfl⟩ := (Match.history_mem _ _ _).mp a
  rw [e]
  exact (shifted s l).1

theorem project_read (m : ModelsZF M) (hu : U ∈ M) (k : playZ y ∈ M)
    (h : ∀ i, exam M X L (treeZ t) x y i) (g : ∀ j, Good K X x j) (p : Reports x r) :
    Projects t (Tracks M _) r := by
  have top : (y 0).val = omegaZ := by
    rcases (h 0).1 with a|a
    · obtain ⟨j,b⟩ := omegaZ_cases a
      exact False.elim ((h j).2.2.1 b (g j))
    exact a
  have ok (j : ℕ) : (y (j+1)).val ∈ U := by
    obtain ⟨_,_,_,_,_,_,s,_⟩ := (h (j+1)).2.2.2 top
    exact (shifted s (Nat.lt_succ_self j)).2
  let v : Play (Letter U) := fun i => ⟨_,ok i⟩
  refine ⟨v,skip_mem m (markers_mem m hu) (x := y) k,?_⟩
  intro i
  obtain ⟨_,_,_,_,a,b,s,c⟩ := (h i).2.2.2 top
  rw [match_eq p a b,shift_eq s (v := v) (fun _ => rfl),← zip_prefix] at c
  exact (mem_treeZ t _).mp c

theorem projects_good (m : ModelsZF M) (hk : K ∈ M) (hx : X ∈ M) (hu : U ∈ M)
    (d : ModelsZF E) (lo : M ⊆ E) (h : ∀ i, Chose L x i) (p : Reports x r)
    (g : Projects t (Tracks E _) r) :
    Projects (gameTree M K X U L (treeZ t)) (Tracks E _) x := by
  obtain ⟨v,hv,b⟩ := g
  let a : Letter (markers U) := ⟨_,mark_top⟩
  let y := prepend a (incl mark_sub ∘ v)
  refine ⟨y,prepend_mem d (lo (markers_mem m hu)) a _ hv,(branch_iff m hk hu _ _).mpr ?_⟩
  intro i
  refine ⟨.inr rfl,fun _ => h i,fun e => False.elim (ZFSet.mem_irrefl _ (e ▸ natZ_in_omega i)),
    fun _ => ⟨_,posZ_internal m hx (prefixAt r i),_,posZ_internal m hu (prefixAt v i),
      Match.history _ _,report_match p i,⟨Match.history _ _,?_⟩,?_⟩⟩
  · intro j hj
    obtain ⟨j,l,rfl⟩ := natZ_cases hj
    exact ⟨_,natZ_in_omega _,(succ_iff _ _).mpr rfl,_,(v j).property,(entry_pre _ l).mpr rfl,
      (entry_pre y (i := j+1) (by omega)).mpr rfl⟩
  rw [← zip_prefix]
  exact (mem_treeZ _ _).mpr (b i)

end
end UniversalDet.ExteriorHigh.Flow
