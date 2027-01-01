import Erdos1183.TerminalWitness

/-! Bounded recursion over denominator increases and the initial free
column. All exponents below count explicitly selected records. -/

namespace Erdos1183.Terminal

open Finset Tree
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {wt : α → ℕ} {S : Finset ℕ}
variable {d Q h g A T a e R j : ℕ}
variable {B U I H W : Finset α} {F : Finset (Finset α)}

def openCost (Q g T : ℕ) : ℕ := 1 + (g+1)*(Q+Q*T)
def stageCost (Q g T j : ℕ) : ℕ := 1 + (g + traceCost Q g) + j*openCost Q g T

theorem stageCost_step {i j : ℕ} (hij : i < j) :
    openCost Q g T + stageCost Q g T i ≤ stageCost Q g T j := by
  have h := Nat.mul_le_mul_right (openCost Q g T) (Nat.succ_le_of_lt hij)
  rw [Nat.succ_mul] at h
  unfold stageCost
  omega

theorem Stage.witness (j : ℕ) (s : Stage wt S d Q h T B U a e R)
    (hr : Rules wt S d Q h g A T) (hv : Varies F (U \ B))
    (hf : Targets wt d (need h (Q-d/e)) B U F) (hn : F.Nonempty)
    (hj : Q-d/e ≤ j) :
    Witness wt d Q A T (stageCost Q g T j) F := by
  induction j using Nat.strong_induction_on generalizing F B U a e R with
  | ind j ih =>
    let P := ClosedAt wt d Q h T e B U
    let C := F.filter P
    let O := F.filter fun I => ¬ P I
    have hpos := card_pos.mpr hn
    have hcs : C ⊆ F := filter_subset _ _
    by_cases hc : F.card ≤ 2*C.card
    · have hn' : C.Nonempty := card_pos.mp (by omega)
      have hw := s.closed_witness hr (hv.sub hcs) (hf.sub hcs) hn'
        (fun _ hi => (mem_filter.mp hi).2)
      exact hw.lift hcs (q := 1) hc (by unfold stageCost; omega)
    have hsum : C.card + O.card = F.card := card_filter_add_card_filter_not P
    have hos : O ⊆ F := filter_subset _ _
    have ho : F.card ≤ 2*O.card := by omega
    have hn' : O.Nonempty := card_pos.mp (by omega)
    have hw : ∀ I ∈ O, ∃ W, W.card ≤ Q ∧ (changes B U W I).card ≤ Q*T ∧
        Opening wt d Q h T e B U I W := by
      intro I hi
      have h : ¬ClosedAt wt d Q h T e B U I := (mem_filter.mp hi).2
      obtain ⟨W,hh⟩ := not_forall.mp h
      have hp := not_not.mp hh
      exact ⟨W,hp.size.le,hp.cost,hp⟩
    obtain ⟨W,D,E,he,hen,he',hd,hm⟩ :=
      choose_changes O B U (fun I W => Opening wt d Q h T e B U I W) hr.universe hn' hw
    obtain ⟨a',e',R',s',hlt,hf'⟩ := s.advance hr hen he'
    have heF := he.trans hos
    have hv' := (hv.sub heF).after_free s'.valid hd
    have hlt' := hlt.trans_le hj
    have hw' := ih (Q-d/e') hlt' s' hv' hf' hen (le_refl _)
    have hcost : F.card ≤ 2^(openCost Q g T) * E.card := by
      rw [openCost,Nat.pow_add,Nat.mul_assoc]
      exact ho.trans (Nat.mul_le_mul_left _ hm)
    exact hw'.lift heF hcost (stageCost_step hlt')

def initialWidth (Q T : ℕ) : ℕ := Q*Q*T
def initialNeed (Q T h : ℕ) : ℕ := initialWidth Q T + need h Q
def localCost (Q g T : ℕ) : ℕ :=
  (g+1)*(initialWidth Q T + initialWidth Q T) + stageCost Q g T Q

omit [Fintype α] in
theorem Peaks.separate (hp : Peaks wt d I H) (hw : W ⊆ H) : Apart (H \ W) W := by
  intro x y hx hy h
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  rcases h with hxy | hyx
  · exact hx' ((hp.flat.anti hx (hw hy) hxy).symm ▸ hy)
  · exact hx' (hp.flat.anti (hw hy) hx hyx ▸ hy)

theorem local_witness (hr : Rules wt S d Q h g A T)
    (hb : Valid B U) (hc : Compatible wt B U d Q h)
    (hs : ∀ I ∈ box B U, weight wt I ∈ S)
    (hv : Varies F (U \ B)) (ht : Targets wt d (initialNeed Q T h) B U F)
    (hn : F.Nonempty) :
    Witness wt d Q A T (localCost Q g T) F := by
  let n := initialWidth Q T
  let P := fun I W => (W : Finset α).card = n ∧ ∃ H, W ⊆ H ∧ Peaks wt d I H ∧
    H ⊆ U \ B ∧ initialNeed Q T h ≤ H.card
  have he : ∀ I ∈ F, ∃ W, W.card ≤ n ∧ (changes B U W I).card ≤ n ∧ P I W := by
    intro I hi
    obtain ⟨H,hp,hh,hsize⟩ := ht I hi
    have hnH : n ≤ H.card := (Nat.le_add_right _ _).trans hsize
    obtain ⟨W,hw,hw'⟩ := exists_subset_card_eq hnH
    exact ⟨W,hw'.le,(card_le_card (hp.restrict hw).changes).trans hw'.le,
      hw',H,hw,hp,hh,hsize⟩
  obtain ⟨W,D,E,hE,hEn,hP,hD,hm⟩ := choose_changes F B U P hr.universe hn he
  obtain ⟨I,hI⟩ := hEn
  obtain ⟨hw',H,hw,hp,hh,-⟩ := hP I hI
  have hwi := hw.trans hh
  have hflat := (hp.restrict hw).flat
  have hanch := initial_anchor hs hwi hflat
  have s : Stage wt S d Q h T (floorBox B W) (ceilBox U W) 0 d W.card := by
    refine ⟨hb.free hflat.anti hwi,hc.sub floor_sub ceil_sub,Step.initial hr.dpos Q,hanch,?_⟩
    rw [hw',Nat.div_self hr.dpos,Nat.sub_add_cancel hr.qpos]
    exact le_refl _
  have hv' := (hv.sub hE).after_free s.valid hD
  have ht' : Targets wt d (need h (Q-d/d)) (floorBox B W) (ceilBox U W) E := by
    intro J hj
    obtain ⟨-,G,hG,hp',hh',hsize⟩ := hP J hj
    have hi := sdiff_subset (s := G) (t := W)
    refine ⟨G \ W,hp'.restrict hi,(hp'.separate hG).stays (hi.trans hh'),?_⟩
    have hk := card_sdiff_add_card_eq_card hG
    have hn := need_mono h (Nat.sub_le Q (d/d))
    change n + need h Q ≤ G.card at hsize
    omega
  have hwit := s.witness Q hr hv' ht' ⟨I,hI⟩ (Nat.sub_le _ _)
  exact hwit.lift hE hm le_rfl

end Erdos1183.Terminal
