import Erdos1183.CleanPlot
import Erdos1183.CleanPrefixFailure

/-! Deduplication before the ordinary draw. The contributing labels
are those through the maximum of the opening and tested prefixes. -/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

variable {α : Type*} {κ : ℕ → ℕ → Type*} {U : Finset Slot} {g : Slot}
    {A : ℕ → ℝ} {s i J b H : ℕ} {x : Store α κ U}

theorem Track.record_iff (r : Track α κ) (hg : g ∈ U) (ht : J ≤ g.1)
    (v : Column κ g) :
    v ∈ (r.trial J A g x).bad ↔ (r.seen J (record g x v)).Failed
      r.birth r.height (A r.height) (r.target x.1) g.1 g.2 := by
  refine ⟨fun h => r.recorded_failure hg ht h,fun h => ?_⟩
  by_contra hn
  apply r.passed (x := record g x v) hg ht _ h
  rw [recorded hg,r.stable (Or.inl rfl)]
  exact hn

theorem Epoch.same_test {p q : Epoch s κ} {z z' : Word s} {t l : ℕ}
    (hs : Scale b i s (A i)) (hi : i ≤ t) (hl : l ≤ group t)
    (ht : i < t → group i ≤ l) (he : group i ⊔ l ≤ H)
    (hp : p.word = q.word) (hz : z = z') (hc : p.Z = q.Z)
    (hr : ∀ u ≤ t, ∀ k ≤ H, p.key u k = q.key u k)
    (hd : p.table = q.table) :
    p.Failed b i (A i) z t l ↔ q.Failed b i (A i) z' t l := by
  subst z'
  have hread (m : ℕ) (hm : m ≤ H) : p.Prefix q b t m := by
    refine ⟨hp,?_⟩
    intro u _ hu k hk _
    ext j
    rw [through_iff,through_iff,hc,hd]
    exact and_congr_right fun _ => forall_congr' fun a => forall_congr' fun ha => by
      rw [hr u hu a (ha.trans (hk.trans hm))]
  rcases hi.eq_or_lt with rfl|hi
  · exact (hread H le_rfl).opening_iff hs (le_sup_left.trans he) hc hl
  exact (hread l (le_sup_right.trans he)).later_iff hs hi (ht hi) hl

structure Panel (α : Type*) (κ : ℕ → ℕ → Type*) (s : ℕ) where
  start : α → Word s
  target : Word s
  gate : α → Sites s
  key : ∀ t h, Fin s → κ t h

namespace Panel

def track (p : Panel α κ s) (b i : ℕ) (D : α → Deck κ)
    (O : α → ∀ t, κ t 0 → Bool) : Track α κ :=
  ⟨⟨s,i,p.start,fun _ => p.target,p.gate,fun _ => p.key⟩,b,D,O⟩

theorem same_bad {p q : Panel α κ s} (D : α → Deck κ)
    (O : α → ∀ t, κ t 0 → Bool) (hg : g ∈ U) (ht : J ≤ g.1)
    (hs : Scale b i s (A i)) (hi : i ≤ g.1) (hl : g.2 ≤ group g.1)
    (ha : i < g.1 → group i ≤ g.2) (he : group i ⊔ g.2 ≤ H)
    (hp : p.start x.1 = q.start x.1) (hz : p.target = q.target)
    (hc : p.gate x.1 = q.gate x.1)
    (hr : ∀ u ≤ g.1, ∀ k ≤ H, p.key u k = q.key u k) :
    ((p.track b i D O).trial J A g x).bad = ((q.track b i D O).trial J A g x).bad := by
  ext v
  rw [Track.record_iff _ hg ht,Track.record_iff _ hg ht]
  have hm : ((p.track b i D O).seen J (record g x v)).Z =
      ((q.track b i D O).seen J (record g x v)).Z := by
    change (if i < J then (univ : Sites s) else p.gate x.1) =
      (if i < J then univ else q.gate x.1)
    rw [hc]
  exact Epoch.same_test hs hi hl ha he hp hz hm hr rfl
end Panel
end
end Erdos1183.Near.Schedule
