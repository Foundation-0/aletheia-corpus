import Erdos1183.TerminalPanel

/-! VC bounds for one deficit grade of exceptional traces. -/

namespace Erdos1183.Terminal

open Finset Tree
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {wt : α → ℕ} {S : Finset ℕ}
variable {d Q h g A T a e R t k : ℕ}
variable {B U C V I J H X Y Z : Finset α} {F : Finset (Finset α)}

/-- An impossible number of simultaneous costly positions. -/
def threshold (Q g T t : ℕ) : ℕ := Q*Q+Q*g+(20*Q*g*(t+1))/T+1

def traceCost (Q g : ℕ) : ℕ := (g+1)*(32*g)*(Q*Q+Q*g+1)+1

omit [PartialOrder α] [DecidableEq α] [Fintype α] in
theorem not_sparse (ht : 0 < T) (hz : Z.card = threshold Q g T t) :
    ¬ Sparse Z Q g T (20*(t+1)) := by
  intro hs
  let n := 20*Q*g*(t+1)
  have heq : Z.card - Q*Q - Q*g = n/T + 1 := by
    change Z.card = Q*Q+Q*g+n/T+1 at hz
    generalize n/T = i at hz ⊢
    omega
  have hmul : Q*g*(20*(t+1)) = n := by unfold n; ac_rfl
  unfold Sparse at hs
  rw [heq,hmul] at hs
  have hh := (Nat.le_div_iff_mul_le ht).mpr hs
  exact Nat.not_succ_le_self _ hh

omit [PartialOrder α] [DecidableEq α] in
theorem Rules.trace_budget (hr : Rules wt S d Q h g A T) (t : ℕ) :
    (g+1)*(32*g*threshold Q g T t) ≤ traceCost Q g + t/2 := by
  let p := (g+1)*(32*g)
  let m := 20*Q*g
  let n := m*(t+1)/T
  have hle : 2*(p*n) ≤ t+1 := by
    apply Nat.le_of_mul_le_mul_right _ hr.positive
    calc
      2*(p*n)*T = 2*p*(n*T) := by ac_rfl
      _ ≤ 2*p*(m*(t+1)) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ = 2*(p*m)*(t+1) := by ac_rfl
      _ ≤ T*(t+1) := Nat.mul_le_mul_right _ hr.slope
      _ = (t+1)*T := Nat.mul_comm _ _
  rw [← Nat.mul_assoc]
  change p*(Q*Q+Q*g+n+1) ≤ p*(Q*Q+Q*g+1)+1+t/2
  rw [Nat.add_right_comm (Q*Q+Q*g) n 1,Nat.mul_add p (Q*Q+Q*g+1)]
  omega

omit [Fintype α] in
theorem one_side (hg : 0 < g) (hy : 32*g*k ≤ Y.card)
    (he : Y ∩ C = Y ∩ V) (ht : ∀ x ∈ H, (neighbors Y x).card ≤ 2*g) :
    ∃ Z ⊆ Y, Z.card = k ∧ 7*H.card ≤ 8*(keep H Z).card ∧
      (Z ⊆ C ∨ Disjoint Z V) := by
  have hmul : 32*g*k = 2*(16*g*k) := by rw [← Nat.mul_assoc,← Nat.mul_assoc]
  rw [hmul] at hy
  by_cases hl : 16*g*k ≤ (Y ∩ C).card
  · obtain ⟨Z,hz,hk,hs⟩ := select_incomparable (H := H) hg hl
      (fun _ hx => (card_le_card (neighbors_sub inter_subset_left)).trans (ht _ hx))
    exact ⟨Z,hz.trans inter_subset_left,hk,hs,Or.inl (hz.trans inter_subset_right)⟩
  · have hm := card_sdiff_add_card_inter Y V
    rw [he] at hl
    have hh : 16*g*k ≤ (Y \ V).card := by omega
    obtain ⟨Z,hz,hk,hs⟩ := select_incomparable (H := H) hg hh
      (fun _ hx => (card_le_card (neighbors_sub sdiff_subset)).trans (ht _ hx))
    exact ⟨Z,hz.trans sdiff_subset,hk,hs,Or.inr (sdiff_disjoint.mono_left hz)⟩

omit [Fintype α] in
theorem Balanced.sub_down (hb : Balanced Y X g) (hi : IsIdeal I) (he : Y ∩ I = X)
    (hz : Z ⊆ Y) : ∀ x ∈ I, (below Z x).card ≤ g :=
  fun _ hx => (card_le_card (below_sub hz)).trans (hb.down hi he hx)

omit [Fintype α] in
theorem Balanced.sub_up (hb : Balanced Y X g) (hi : IsIdeal I) (he : Y ∩ I = X)
    (hz : Z ⊆ Y) : ∀ x ∉ I, (above Z x).card ≤ g :=
  fun _ hx => (card_le_card (above_sub hz)).trans (hb.up hi he hx)


theorem Stage.low_profile (s : Stage wt S d Q h T B U a e R)
    (hr : Rules wt S d Q h g A T) (hc : ClosedAt wt d Q h T e B U I)
    (hp : Peaks wt d I H) (hh : H ⊆ U \ B) (hn : need h (Q-d/e) ≤ H.card)
    (hy : Y ⊆ exceptions wt e T (U \ B)) (ha : Anti Y) (hb : Balanced Y (Y ∩ I) g)
    (hsize : 32*g*k ≤ Y.card) : ∃ Z : Finset α, Z.card = k ∧ Sparse Z Q g T A := by
  let J := clampIdeal B U I
  have ht : ∀ x ∈ H, (neighbors Y x).card ≤ 2*g := by
    intro x hx
    apply hp.touches hb hx
    intro hx'
    apply (mem_exceptions.mp (hy hx')).2
    rw [hp.equal x hx]
    have h1 := Nat.le_of_dvd (Nat.mul_pos hr.qpos s.step.pos) s.step.multiple
    exact ⟨s.step.divisor,h1.trans (Nat.mul_le_mul_right _ hr.qt)⟩
  have hj : IsIdeal J := (mem_box.mp (s.valid.clamp hp.ideal)).1
  have he : Y ∩ J = Y ∩ I := clamp_trace (hy.trans exceptions_sub)
  obtain ⟨Z,hz,hz',hs,hs'⟩ := one_side hr.gpos hsize (V := J) (C := J) rfl ht
  have hk : 7 * need h (Q-d/e) ≤ 8 * (keep H Z).card := by omega
  have hp' := hp.restrict (show keep H Z ⊆ H from keep_subset)
  refine ⟨Z,hz',?_⟩
  rcases hs' with hin | hout
  · exact hc.low s hr hp' (keep_subset.trans hh) hk (hz.trans hy) (ha.sub hz) (apart_keep _ _)
      hin (hb.sub_down hj he hz)
  · exact hc.high s hr hp' (keep_subset.trans hh) hk (hz.trans hy) (ha.sub hz) (apart_keep _ _)
      hout (hb.sub_up hj he hz)

theorem Panel.high_profile (p : Panel wt B U C V e T F)
    (s : Stage wt S d Q h T B U a e R) (hr : Rules wt S d Q h g A T)
    (hf : ∀ I ∈ F, IsIdeal I) (hgrade : Grade A t F.card) (ht : 20*(t+1) ≤ A)
    (hi : I ∈ F) (hy : Y ⊆ exceptions wt e T (U \ B)) (ha : Anti Y)
    (hb : Balanced Y (Y ∩ I) g) (hsize : 32*g*k ≤ Y.card) :
    ∃ Z : Finset α, Z.card = k ∧ Sparse Z Q g T (20*(t+1)) := by
  obtain ⟨G,hn⟩ := p.near s hr hf hgrade (by omega)
  obtain ⟨hC,hV⟩ := p.fixed I hi Y hy
  have hneigh : ∀ x ∈ G, (neighbors Y x).card ≤ 2*g := by
    intro x hx
    obtain ⟨hxv,hxc⟩ := mem_sdiff.mp (hn.inside hx)
    exact hb.touches p.valid.hi hV hxv p.valid.lo hC hxc
  obtain ⟨Z,hz,hz',hs,hs'⟩ := one_side hr.gpos hsize (hC.trans hV.symm) hneigh
  have hh : keep G Z ⊆ G := keep_subset
  have hm : 4*(5*(t+1)) ≤ A := by omega
  refine ⟨Z,hz',?_⟩
  rcases hs' with hin | hout
  · have h := hn.low hm s hr p.lo p.hi hh hs (hz.trans hy) (ha.sub hz) (apart_keep _ _)
      hin (hb.sub_down p.valid.hi hV hz)
    exact h.mono (by omega)
  · have h := hn.high hm s hr p.lo p.hi hh hs (hz.trans hy) (ha.sub hz) (apart_keep _ _)
      hout (hb.sub_up p.valid.lo hC hz)
    exact h.mono (by omega)

theorem Stage.grade_trace (s : Stage wt S d Q h T B U a e R)
    (hr : Rules wt S d Q h g A T) (hv : Varies F (U \ B))
    (hf : Targets wt d (need h (Q-d/e)) B U F)
    (hc : ∀ I ∈ F, ClosedAt wt d Q h T e B U I) (t : ℕ) :
    let W := exceptions wt e T (U \ B)
    (traces (gradeClass F W A t) W).card ≤ 2^(traceCost Q g + t/2) := by
  intro W
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide) (hr.trace_budget t))
  apply trace_count hr.universe
  intro Y hy hs
  by_contra! hlarge
  have ha : Anti Y := fun _ _ hx hy' hxy =>
    shatter_anti (fun _ h => hf.ideal (gradeClass_sub h)) hs hx hy' hxy
  obtain ⟨P,hp,hb⟩ := exists_balanced Y hr.big
  obtain ⟨I,hi,rfl⟩ := hs hp
  obtain ⟨hi,hgrade⟩ := mem_gradeClass.mp hi
  by_cases ht : 20*(t+1) ≤ A
  · have hi' : I ∈ fibre F W (W ∩ I) := mem_fibre.mpr ⟨hi,rfl⟩
    obtain ⟨C,V,p⟩ := panel_of_fibre s.valid hv (fun _ h => hf.ideal h)
      (show (fibre F W (W ∩ I)).Nonempty from ⟨I,hi'⟩)
    obtain ⟨Z,hz,hm⟩ := p.high_profile s hr (fun _ h => hf.ideal (mem_fibre.mp h).1)
      hgrade ht hi' hy ha hb hlarge.le
    exact not_sparse hr.positive hz hm
  · obtain ⟨H,hp,hh,hn⟩ := hf I hi
    obtain ⟨Z,hz,hm⟩ := s.low_profile hr (hc I hi) hp hh hn hy ha hb hlarge.le
    exact not_sparse hr.positive hz (hm.mono (by omega))

end Erdos1183.Terminal
