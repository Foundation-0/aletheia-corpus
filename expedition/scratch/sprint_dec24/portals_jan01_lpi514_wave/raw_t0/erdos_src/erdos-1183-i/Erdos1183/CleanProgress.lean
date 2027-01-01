import Erdos1183.CleanTrack

/-!
A carried row needs only its current open-error allowance and initial
guard. At each intermediate checkpoint the earlier raw trials are
still sufficient, regardless of all later columns in the stored bank.
-/
namespace Erdos1183.Near.Schedule.Track
open Finset Law
open scoped Classical
noncomputable section

variable {α : Type*} {κ : ℕ → ℕ → Type*} {U : Finset Slot} {J n t : ℕ}
  {r : Track α κ} {A : ℕ → ℝ} {x : Store α κ U} {g : Slot}

structure Fit (r : Track α κ) (J n : ℕ) (A : ℕ → ℝ) : Prop where
  scale : Scale r.birth r.height r.length (A r.height)
  opened : J ≤ r.height → r.birth = J
  reaches : r.height < J+n
  near : J+n ≤ r.height^2+1

def carried (r : Track α κ) (J : ℕ) (A : ℕ → ℝ) (a : α) :=
  if r.height < J then
    (r.earlier J a).Held r.birth r.height (A r.height) (r.target a) J
  else (r.earlier J a).admitted r.birth r.height (A r.height) (r.target a)

def held (r : Track α κ) (J : ℕ) (A : ℕ → ℝ) (t : ℕ) (x : Store α κ U) :=
  (r.seen J x).Held r.birth r.height (A r.height) (r.target x.1) t

def marginAt (r : Track α κ) (J : ℕ) (A : ℕ → ℝ) (t : ℕ) (x : Store α κ U) :=
  A r.height/(4096*r.height) <
    ((errors ((r.seen J x).output r.birth (t-r.birth)) (r.target x.1)).card:ℝ)

theorem Fit.length (v : r.Fit J n A) : 0 < r.length := by
  have hp : 0 < 2*(r.length:ℝ) := lt_of_lt_of_le (by positivity) v.scale.length_lo
  exact Nat.cast_pos.mp (pos_of_mul_pos_right hp (by norm_num))

theorem Fit.resume (v : r.Fit J n A) (hU : U = (program J n).toFinset)
    (hi : r.height < J) (hc : r.carried J A x.1) : r.held J A J x := by
  rw [carried,ite_eq_left hi] at hc
  have ht : r.height ≤ J-1 := by omega
  have hz : (r.seen J x).Z = univ := by simp [seen,admission,hi]
  have he : (r.earlier J x.1).Prefix (r.seen J x) r.birth (J-1) (group (J-1)) := by
    refine ⟨rfl,?_⟩
    intro u _ hu l _ _
    have hn : ∀ k, (u,k) ∉ U := by
      intro k
      rw [hU,List.mem_toFinset,mem_program]
      omega
    have hh : (r.seen J x).table u = r.history x.1 u := by
      funext k
      exact ite_eq_right (hn _)
    unfold Epoch.masks
    rw [hh]
    rfl
  have he' : J-1+1 = J := by omega
  apply (show (r.seen J x).Held r.birth r.height (A r.height) (r.target x.1) (J-1+1) →
      r.held J A J x from fun h => by rw [he'] at h; exact h)
  exact he.held v.scale ht le_rfl (by rw [hz]; exact v.scale.admitted_all)
    (by rw [he']; exact hc)

theorem Fit.progress (v : r.Fit J n A) (hU : U = (program J n).toFinset)
    (ht : J ≤ t) (hu : t ≤ J+n) (hi : r.height < t)
    (hc : r.carried J A x.1)
    (hs : ∀ g ∈ program J n, g.1 < t →
      unwrap x.2 g.1 g.2 ∉ (r.trial J A g x).bad) : r.held J A t x := by
  have he : ∀ u, J ≤ u → u < t →
      (r.seen J x).PassedAt r.birth r.height (A r.height) (r.target x.1) u := by
    intro u h₁ h₂ l hl
    have hm : (u,l) ∈ program J n := mem_program.mpr ⟨h₁,h₂.trans_le hu,hl⟩
    exact r.passed (g := (u,l)) (by rw [hU,List.mem_toFinset]; exact hm) h₁
      (hs _ hm h₂)
  rcases lt_or_ge r.height J with hh|hh
  · exact Epoch.Held.extend (v.resume hU hh hc) v.scale ht he
  rw [carried,ite_eq_right (not_lt.mpr hh)] at hc
  have hz : (r.seen J x).admitted r.birth r.height (A r.height) (r.target x.1) := hc
  exact ((he _ hh hi).initial v.scale hz).extend v.scale hi
    (fun u hl => he u (by omega))

theorem Fit.margin (v : r.Fit J n A) (hp : r.held J A t x) : r.marginAt J A t x :=
  Epoch.Held.margin hp v.scale

theorem recorded_failure {v : Column κ g} (hg : g ∈ U) (ht : J ≤ g.1)
    (hf : v ∈ (r.trial J A g x).bad) :
    (r.seen J (record g x v)).Failed r.birth r.height (A r.height)
      (r.target x.1) g.1 g.2 := by
  by_contra hn
  have he : unwrap (record g x v).2 g.1 g.2 ∈ (r.trial J A g (record g x v)).bad := by
    rw [recorded hg,r.stable (Or.inl rfl)]
    exact hf
  by_cases ho : J ≤ r.height ∨ 0 < g.2
  · apply hn
    rw [Epoch.Failed,r.table_eq hg ho]
    exact he
  obtain ⟨u,l⟩ := g
  have hi : r.height < J := lt_of_not_ge (fun h => ho (Or.inl h))
  have hl : l = 0 := Nat.eq_zero_of_not_pos (fun h => ho (Or.inr h))
  subst l
  exact r.old_zero hi ht x v hf

end
end Erdos1183.Near.Schedule.Track
