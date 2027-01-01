import Erdos1183.CleanLidHeavy

/-!
All auxiliary witnesses assigned by the present epoch and still
within their ordinary horizon receive a thinning restriction.
-/
namespace Erdos1183.World.Lid
open Finset Filter Near Near.Schedule Growth Growth.Time Growth.Design
open scoped Classical
noncomputable section

variable {P : World} {S : Finset ℕ} {i n J : ℕ}

structure Fees (P : World) : Prop where
  price : ∀ i > P.B, priced P i
  slots : ∀ J > P.B, (assign J:ℝ) ≤ Real.exp J
  windows : ∀ i > P.B, ∀ J, i < assign J → J ≤ horizon i →
    ∀ n ≤ 32*(lg J+1), Remote.Window i J n

theorem fees {H : ℕ} (v : Kit H) :
    ∀ᶠ B in atTop, ∀ P : World, P.B = B → P.book = v.book → Fees P := by
  obtain ⟨u,hu⟩ := eventually_atTop.mp Remote.assigned_size
  obtain ⟨t,ht⟩ := eventually_atTop.mp Remote.windows
  filter_upwards [prices v,eventually_ge_atTop u,eventually_ge_atTop t] with B hc hb hk
  intro P he hv
  subst B
  exact ⟨hc P rfl hv,fun J hJ => (hu _ (hb.trans hJ.le)).2,
    fun i hi => ht i (hk.trans hi.le)⟩

def Live (P : World) (J i : ℕ) := P.B < i ∧ i < assign J ∧ J ≤ horizon i

def early (P : World) (S : Finset ℕ) (J : ℕ) :=
  ((range (assign J)).filter (Live P J)).biUnion fun i => (heavy P S i).issues J Set.univ

abbrev Early (P : World) (S : Finset ℕ) (J : ℕ) := ↥(early P S J)

def earlyTest (P : World) (S : Finset ℕ) (J n : ℕ) (u : Early P S J) :=
  u.val.test n

theorem elive (u : Early P S J) :
    Live P J u.val.height ∧ u.val ∈ (heavy P S u.val.height).issues J Set.univ := by
  obtain ⟨i,hi,ht⟩ := mem_biUnion.mp u.property
  have he : u.val.height = i := ((heavy P S i).specs ht 0).1
  rw [he]
  exact ⟨(mem_filter.mp hi).2,ht⟩

theorem touch {K τ : Type*} [DecidableEq K] {f : τ → Remote.Restriction K}
    {x : τ} {w : K} {T : Finset τ} (h : x ∈ Remote.incident f T w) :
    x ∈ T ∧ w ∈ (f x).test.scope := mem_filter.mp h

def Fees.witnesses (a : Fees P) (S : Finset ℕ) (hj : P.B < J) (hn : n ≤ 32*(lg J+1)) :
    Remote.Witnesses (earlyTest P S J n) J n where
  height u := u.val.height
  window u := a.windows _ (elive u).1.1 J (elive u).1.2.1 (elive u).1.2.2 n hn
  cardinal := a.slots _ hj
  pos u := ((heavy P S u.val.height).specs (elive u).2 n).2.2.1
  length u := by
    obtain ⟨r,hr,hl⟩ := ((heavy P S u.val.height).specs (elive u).2 n).2.2.2.2
    exact hl.trans (witness_length hr)
  double u := ((heavy P S u.val.height).specs (elive u).2 n).2.2.2.1
  damage u := by
    have he : u.val.amount = Remote.witnessBudget u.val.height :=
      ((heavy P S u.val.height).specs (elive u).2 n).2.1
    exact congrArg (fun b => Remote.quota b n) he
  through i w := by
    let T := Remote.incident (earlyTest P S J n) (Remote.byBand (fun u => u.val.height) i) w
    change T.card ≤ _
    rcases T.eq_empty_or_nonempty with ht|⟨u,hu⟩
    · simp [ht]
    have he : u.val.height = i := (mem_filter.mp (touch hu).1).2
    have hh : Live P J i := he ▸ (elive u).1
    refine early_through (w := w) (X := Set.univ) (n := n)
      hh.2.2 hh.1 (a.price _ hh.1) ?_
    intro q hq
    obtain ⟨hq,hw⟩ := touch hq
    have hi : q.val.height = i := (mem_filter.mp hq).2
    exact ⟨hi ▸ (elive q).2,hw⟩

theorem early_kept {f : P.phase.Alphabet S J 0 → Bool} {r : Ray}
    (hs : ∀ u, (earlyTest P S J n u).keeps f)
    (hl : Live P J r.i) (hr : r.Fits P S) (hd : r.Deficient P) :
    (((r.witness P).filter fun j => f (hr.name J j)).card:ℝ) ≤
      Remote.quota (Remote.witnessBudget r.i) n := by
  let d := heavy P S r.i
  have hm : r ∈ d.rows := heavy_mem rfl hr hd
  have hn : (r.witness P).Nonempty := by
    have hu := hd.picked_sites.gain
    have hv := stretch_pos r.i
    unfold Kit.defect at hu
    exact card_pos.mp (by omega)
  let u := hr.slip J (r.witness P) (Remote.witnessBudget r.i) Set.univ
  have hu : u ∈ early P S J := by
    refine mem_biUnion.mpr ⟨r.i,mem_filter.mpr ⟨mem_range.mpr hl.2.1,hl⟩,
      d.mem.mpr ⟨r,hm,?_,rfl⟩⟩
    rw [Ray.Fits.all]
    exact hn
  have ht := (hr.keeps (b := Remote.witnessBudget r.i) (I := r.witness P)
    (X := Set.univ) (n := n) f).mp (hs ⟨u,hu⟩)
  rwa [hr.all] at ht

end
end Erdos1183.World.Lid
