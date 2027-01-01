import ExteriorHigh.GameHistory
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

variable {s : Strategy (Letter K)} {x : Play (Letter K)} {r : Play (Letter X)}
  {t : tree (Letter X × Letter U)}

theorem safe (m : ModelsZF M) (hk : K ∈ M)
    (f : Follows .first s x) (h : ∀ i, posZ (prefixAt (right x) i) ∈ board M X s) :
    ∀ i, Good K X x i := by
  intro i
  obtain ⟨y,_,j,e,g⟩ := (board_iff m hk _).mp (h (i+1))
  rw [Search.prefix_length] at e g
  exact earlier j f e g i (Nat.lt_succ_self _)

theorem reported (h : ∀ n, posZ (prefixAt (right x) n) ∈ tests K B r n) :
    Reports x r := by
  intro i
  have p := h (i+1)
  unfold tests slice at p
  obtain ⟨_,_,a,v,t,w,g,_,_,b,c⟩ := (mem_sep.mp p).2.2 _ (natZ_lt.mpr (Nat.lt_succ_self i))
  obtain rfl := (at_nat _ _).mp a
  obtain rfl := (entry_pre _ (Nat.lt_succ_self i)).mp b
  exact ⟨v,t,w,g,c⟩

theorem board_correct (m : ModelsZF M) (hk : K ∈ M) (hu : U ∈ M)
    (hs : strategyZ s ∈ M)
    (win : ∀ x, playZ x ∈ M → Follows .first s x →
      Projects (gameTree M K X U L (treeZ t)) (Tracks M _) x)
    (g : ∀ x, playZ x ∈ M → Projects t (Tracks M _) x → playZ x ∈ A) :
    Correct M K X A (board M X s) := by
  intro r i y j h
  obtain ⟨x,b,f,rfl⟩ := continued m hk hs j
  obtain ⟨v,hv,k⟩ := win x b f
  have a := safe (X := X) m hk f (fun n => by have p := h n; unfold tests slice at p;exact (mem_sep.mp p).1)
  exact g r i (project_read m hu hv ((branch_iff m hk hu _ _).mp k) a (reported h))

theorem plan (m : ModelsZF M) (hk : K ∈ M) (d : ModelsZF K) (hx : X ∈ K) (hu : U ∈ M)
    (win : (worldGames M K).Can .first
      (Projects (gameTree M K X U (guarded M K X V a) (treeZ t)) (Tracks M _)))
    (g : ∀ x, playZ x ∈ M → Projects t (Tracks M _) x → playZ x ∈ A) :
    ∃ B, Plan M K X A V a B := by
  obtain ⟨s,hs,w⟩ := win
  obtain ⟨x,i,j,e⟩ := finite m hk hs []
  refine ⟨_,board_mem m hk (m.trans _ hk hx) hs,sep_subset,
    (board_iff m hk _).mpr ⟨x,i,j,e,by simp⟩,closed m hk,board_correct m hk hu hs w g,?_⟩
  intro p hp
  obtain ⟨l,rfl⟩ := as_list (show p ∈ Positions M K from sep_subset hp)
  obtain ⟨y,b,f,q,r⟩ := (board_iff m hk _).mp hp
  obtain ⟨u,_,c⟩ := w y b f
  have z := chose_of_branch ((branch_iff m hk hu _ _).mp c) l.length r
  unfold Chose at z
  rw [q] at z
  obtain ⟨k,t'⟩ := (guarded_iff m hk).mp z
  refine ⟨_,(left y l.length).property,k,t',?_⟩
  intro z hz a x h
  have h' := d.trans _ hx h
  let u : Letter K := ⟨_,record_mem d (left y l.length).property hz h'⟩
  have rec' : Auxiliary.Record K (left y l.length).val z x u.val := (record_iff d hz h').mpr rfl
  exact ⟨_,u.property,rec',_,extend_board m hk hs l f q r u ⟨_,hz,a,_,h,rec'⟩,
    (Arena.extend_iff m l u).mpr rfl⟩

end
end UniversalDet.ExteriorHigh.Flow
