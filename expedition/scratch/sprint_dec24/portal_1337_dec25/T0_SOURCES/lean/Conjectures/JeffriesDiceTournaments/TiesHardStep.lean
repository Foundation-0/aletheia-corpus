import Conjectures.JeffriesDiceTournaments.TiesEven
import Conjectures.JeffriesDiceTournaments.TiesHardAperiodic
import Conjectures.JeffriesDiceTournaments.TiesPeriodic
import Mathlib.Tactic

open Complex Filter Topology Set

namespace JeffriesDiceTournaments.Ties

theorem mgf_eq_Fr {S : Finset ℤ} {p : ℤ → ℝ} {a d : ℤ} (hd : d ≠ 0) (hdiv : ∀ z ∈ S, d ∣ z - a)
    (u : ℝ) :
    mgf S p u = Fr (redSupp S a d) (redLaw p a d) (-(a : ℝ) / d) ((d : ℝ) * u) := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  unfold Fr mgf
  rw [redLaw_sum_gen hdiv (fun y => Real.exp (((y : ℝ) - (-(a : ℝ) / d)) * ((d : ℝ) * u)))]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hc : (((z - a) / d : ℤ) : ℝ) = ((z : ℝ) - a) / d := by
    have := Int.cast_div (α := ℝ) (hdiv z hz) hdR
    simpa using this
  rw [hc]
  congr 2
  field_simp
  ring

theorem hardStep_core {S : Finset ℤ} {p : ℤ → ℝ} (hn : ∀ z, 0 ≤ p z) (hs : ∀ z ∉ S, p z = 0)
    (hS : ∀ z ∈ S, p z ≠ 0) (hsum : ∑ z ∈ S, p z = 1) (hmean : ∑ z ∈ S, (z : ℝ) * p z = 0)
    (hvar : 0 < ∑ z ∈ S, p z * (z : ℝ) ^ 2) (hasymm : ∃ z, p z ≠ p (-z)) :
    ∀ᶠ n : ℕ in atTop, imbalance S p n ≠ 0 := by
  have hne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h] at hsum; simp at hsum
  obtain ⟨a, ha⟩ := hne
  have hz : ∃ z ∈ S, z ≠ a := by
    by_contra h
    push Not at h
    have h1 : ∑ z ∈ S, (z : ℝ) * p z = a * ∑ z ∈ S, p z := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z hz => by rw [h z hz]
    rw [hsum, mul_one] at h1
    have ha0 : (a : ℝ) = 0 := by linarith
    have h2 : ∑ z ∈ S, p z * (z : ℝ) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun z hz => ?_
      rw [h z hz, ha0]; ring
    linarith
  set d := span S a with hd
  have hd0 : d ≠ 0 := span_ne_zero hz
  have hdpos : 0 < d := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd0)
  have hdiv : ∀ z ∈ S, d ∣ z - a := fun z hz => span_dvd z hz
  have hsymm_of : ∀ r ∈ Finset.Ico (0:ℤ) d,
      ∀ᶠ n : ℕ in atTop, (n * a) % d = r → imbalance S p n ≠ 0 := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    obtain ⟨s, Γ, hf, h | h⟩ := periodic_dichotomy hn hsum hmean hvar hS ha hz r
    · exfalso
      have hRq : ∀ z, 0 ≤ redLaw p a d z := fun z => hn _
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
      have hcast : ∀ z ∈ S, (((z - a) / d : ℤ) : ℝ) = ((z : ℝ) - a) / d := by
        intro z hz
        have := Int.cast_div (α := ℝ) (hdiv z hz) hdR
        simpa using this
      have hsumR : ∑ y ∈ redSupp S a d, redLaw p a d y = 1 := by rw [redLaw_sum hdiv]; exact hsum
      have hmeanR : ∑ y ∈ redSupp S a d, redLaw p a d y * ((y : ℝ) - (-(a : ℝ) / d)) = 0 := by
        rw [redLaw_sum_gen hdiv (fun y => (y : ℝ) - (-(a : ℝ) / d))]
        have : ∀ z ∈ S, p z * ((((z - a) / d : ℤ) : ℝ) - (-(a : ℝ) / d)) = (1 / d) * ((z : ℝ) * p z) := by
          intro z hz; rw [hcast z hz]; field_simp; ring
        rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hmean, mul_zero]
      have hvarR : 0 < ∑ y ∈ redSupp S a d, redLaw p a d y * ((y : ℝ) - (-(a : ℝ) / d)) ^ 2 := by
        rw [redLaw_sum_gen hdiv (fun y => ((y : ℝ) - (-(a : ℝ) / d)) ^ 2)]
        have : ∀ z ∈ S, p z * ((((z - a) / d : ℤ) : ℝ) - (-(a : ℝ) / d)) ^ 2 =
            (1 / (d : ℝ) ^ 2) * (p z * (z : ℝ) ^ 2) := by
          intro z hz; rw [hcast z hz]; field_simp; ring
        rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
        exact mul_pos (by positivity) hvar
      have hβ0 : 0 ≤ (r : ℝ) / d := div_nonneg (by exact_mod_cast hr.1) (by exact_mod_cast hdpos.le)
      have hβ1 : (r : ℝ) / d < 1 := by
        rw [div_lt_one (by exact_mod_cast hdpos)]; exact_mod_cast hr.2
      have hev := even_of_vanishing hRq hsumR hmeanR hvarR hβ0 hβ1 hf h
      have hmg : ∀ u : ℝ, mgf S p u = mgf S p (-u) := by
        intro u
        rw [mgf_eq_Fr (p := p) hd0 hdiv u, mgf_eq_Fr (p := p) hd0 hdiv (-u)]
        have := hev (((d : ℝ) * u : ℝ) : ℂ)
        rw [Fcx_ofReal'] at this
        have h2 : Fcx (redSupp S a d) (redLaw p a d) (-(a : ℝ) / d) (-(((d : ℝ) * u : ℝ) : ℂ)) =
            ((Fr (redSupp S a d) (redLaw p a d) (-(a : ℝ) / d) (-((d : ℝ) * u)) : ℝ) : ℂ) := by
          rw [← Fcx_ofReal']; push_cast; rfl
        rw [h2] at this
        have h3 : (d : ℝ) * (-u) = -((d : ℝ) * u) := by ring
        rw [h3]
        exact_mod_cast this
      obtain ⟨z, hz'⟩ := hasymm
      exact hz' (symm_of_mgf_even hs hmg z)
    · exact h
  have hall := (Filter.eventually_all_finset (Finset.Ico (0:ℤ) d)).mpr hsymm_of
  filter_upwards [hall] with n hn'
  have hr : (n * a) % d ∈ Finset.Ico (0:ℤ) d :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hd0, Int.emod_lt_of_pos _ hdpos⟩
  exact hn' _ hr rfl

/-- The hard step of `ties.md`: a mean-zero nonsymmetric bounded integer law has eventually
nonvanishing imbalance. -/
theorem hardStep : HardStep := by
  intro S p hn hs hsum hmean hasymm
  classical
  set S' := S.filter (fun z => p z ≠ 0) with hS'
  have hs' : ∀ z ∉ S', p z = 0 := by
    intro z hz
    by_cases hzS : z ∈ S
    · by_contra h
      exact hz (Finset.mem_filter.mpr ⟨hzS, h⟩)
    · exact hs z hzS
  have hsum' : ∑ z ∈ S', p z = 1 := by
    rw [← hsum, hS', Finset.sum_filter_of_ne]
    intro z _ h; exact h
  have hmean' : ∑ z ∈ S', (z : ℝ) * p z = 0 := by
    rw [← hmean, hS', Finset.sum_filter_of_ne]
    intro z _ h hz; exact h (by rw [hz]; ring)
  have hvar := var_pos_of_asymm S' p hn hs' hasymm
  have hcore := hardStep_core (S := S') hn hs' (fun z hz => (Finset.mem_filter.mp hz).2) hsum'
    hmean' hvar hasymm
  have heq : ∀ n, imbalance S p n = imbalance S' p n := fun n => by
    rw [imbalance_eq_E, imbalance_eq_E]; exact E_filter n sgnZ
  filter_upwards [hcore] with n hn'
  rw [heq n]; exact hn'

/-- The mission statement: infinitely many ties force ties at every roll count. -/
theorem jeffries_dice_ties (S : Finset ℤ) (p : ℤ → ℝ) (hn : ∀ z, 0 ≤ p z)
    (hs : ∀ z ∉ S, p z = 0) (ht : ∑ z ∈ S, p z = 1)
    (hi : {n : ℕ | 0 < n ∧ imbalance S p n = 0}.Infinite) :
    (∀ z, p z = p (-z)) ∧ ∀ n : ℕ, 0 < n → imbalance S p n = 0 :=
  infinite_ties_of_hardStep hardStep S p hn hs ht hi

end JeffriesDiceTournaments.Ties
