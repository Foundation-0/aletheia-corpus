import Erdos1183.CleanEvent

/-!
A private series can be described by literal table addresses from the
initiating height through the failed slot. Separation in time and
projection to a common coarse key imply all the needed rate and
survival conditions, including the sum over arbitrarily many heights.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

variable {s u i t n : ℕ} {R : ℝ} {ι : Type*} {κ : ℕ → ℕ → Type*}
  {p : Epoch s κ}

theorem Large.later (hi : Large i) (ht : i ≤ t) : Large t :=
  ⟨hi.1.trans_le ht,hi.2.trans (Nat.log_mono_right ht)⟩

theorem Epoch.in_span {g : Step s} (hg : g ∈ p.span i R t n) :
    ∃ v, t ≤ v ∧ v < t+n ∧ g = p.step i R v := by
  induction n generalizing t with
  | zero => simp [span] at hg
  | succ n ih =>
    rw [span,List.mem_cons] at hg
    rcases hg with rfl|hg
    · exact ⟨t,le_rfl,by omega,rfl⟩
    obtain ⟨v,hv,hw,rfl⟩ := ih hg
    exact ⟨v,by omega,by omega,rfl⟩

namespace Event

structure Trail (r : Event s ι κ) (u : ℕ) (bank : Bank ι) where
  after : r.i ≤ u
  before : u ≤ r.t
  key : Fin s → κ u (group u)
  double : Double key
  tag : ℕ → Fin s → ι
  stale : Sites s
  small : stale.card ≤ 4
  separates : ∀ v, u ≤ v → v ≤ r.t → ∀ w, u ≤ w → w ≤ r.t →
    ∀ j k, tag v j = tag w k → v = w ∧ key j = key k
  probability : ∀ v, u ≤ v → v ≤ r.t → ∀ j ∉ stale,
    (bank (tag v j)).1 = rate v (group v) (group u)
  addresses : ∀ x ∈ r.bad, ∀ v, u ≤ v → v ≤ r.t →
    ((r.sample x).masks v).trial (group u) = draw (tag v) x

namespace Trail
variable [DecidableEq ι] {r : Event s ι κ} {bank : Bank ι} (a : r.Trail u bank)

def series : Series s (κ u (group u)) ι where
  key := a.key
  first := a.tag u
  later j := (range (r.t-u)).image (fun k => a.tag (u+(k+1)) j)
  stale := a.stale

theorem slot {j : Fin s} {k : ι} (hk : k ∈ a.series.slots j) :
    ∃ v, u ≤ v ∧ v ≤ r.t ∧ a.tag v j = k := by
  rcases mem_union.mp hk with he|he
  · exact ⟨u,le_rfl,a.before,(mem_singleton.mp he).symm⟩
  obtain ⟨m,hm,hk⟩ := mem_image.mp he
  have := mem_range.mp hm
  exact ⟨u+(m+1),by omega,by omega,hk⟩

theorem valid : a.series.Valid bank (1 / root4 u) := by
  have hl := r.scale.large.later a.after
  have hp : rate u (group u) (group u) = 1 / root4 u := by
    rw [rate,divisor,ite_eq_left (Nat.le_succ _)]
  refine ⟨a.double,?_,?_,by positivity,?_,?_⟩
  · intro j k hne
    apply disjoint_left.mpr
    intro b hj hk
    obtain ⟨v,hv,hv',hev⟩ := a.slot hj
    obtain ⟨w,hw,hw',hew⟩ := a.slot hk
    exact hne (a.separates v hv hv' w hw hw' j k (hev.trans hew.symm)).2
  · intro j _ he
    obtain ⟨m,hm,hk⟩ := mem_image.mp he
    have := mem_range.mp hm
    have heq := (a.separates (u+(m+1)) (by omega) (by omega) u le_rfl a.before j j hk).1
    omega
  · intro j hj
    have he := a.probability u le_rfl a.before j hj
    rw [← hp]
    exact ⟨he.ge,he.le.trans (rate_bounds hl.sixteen _ _).2⟩
  · intro j hj
    change (∑ k ∈ (range (r.t-u)).image (fun m => a.tag (u+(m+1)) j),
      (bank k).1) ≤ _
    refine (sum_image_le_of_nonneg (fun k _ => (bank k).2.1)).trans ?_
    refine le_trans ?_ ((hl.total_hits (Nat.le_succ (group u)) (r.t-u)).trans
      (by norm_num : (1:ℝ)/256 ≤ 1/2))
    apply sum_le_sum
    intro m hm
    have := mem_range.mp hm
    exact (a.probability _ (by omega) (by omega) j hj).le

theorem tracks {x : ι → Bool} (hx : x ∈ r.bad) :
    a.series.Tracks x (group u)
      ((r.sample x).span r.i r.R (u+1) (r.t-u)) := by
  intro g hg j hj
  obtain ⟨v,hv,hw,rfl⟩ := Epoch.in_span hg
  change j ∈ ((r.sample x).masks v).trial (group u) at hj
  rw [a.addresses x hx v (by omega) (by omega)] at hj
  refine ⟨a.tag v j,?_,(mem_filter.mp hj).2⟩
  exact mem_image.mpr ⟨v-(u+1),mem_range.mpr (by omega),
    by rw [show u+(v-(u+1)+1) = v by omega]⟩

end Trail
end Event
end
end Erdos1183.Near.Schedule
