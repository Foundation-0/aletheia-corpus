import Mathlib
import AbelianVarieties.IsogenyEstimate.Elimination.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.E

namespace RamificationBound

open Polynomial IsogenyEstimate.G

section Ram

variable {κ K : Type} [Field κ] [Field K] [Algebra κ K] {s : K}
  {v : AddValuation K (WithTop ℤ)} {π : K}

theorem val_alg_nonneg (hv : IsPrimeVal (κ := κ) s v π) (c : κ) :
    0 ≤ v (algebraMap κ K c) := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [hv.1 c hc]

theorem val_aeval_nonneg (hv : IsPrimeVal (κ := κ) s v π) (f : κ[X]) :
    0 ≤ v (aeval s f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact le_trans (le_min hp hq) (v.map_add _ _)
  | monomial n c =>
    rw [aeval_monomial, v.map_mul, v.map_pow]
    exact add_nonneg (val_alg_nonneg hv c) (nsmul_nonneg hv.2.1 n)

theorem val_unit (hv : IsPrimeVal (κ := κ) s v π) (u : κ[X]) (hu : IsUnit u) :
    v (aeval s u) = 0 := by
  obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.mp hu
  rw [aeval_C]
  exact hv.1 r hr.ne_zero

theorem aeval_ne_zero_of_transc (hs : Transcendental κ s) {f : κ[X]} (hf : f ≠ 0) :
    aeval s f ≠ 0 := fun h => hs ⟨f, hf, h⟩

theorem val_irred (hv : IsPrimeVal (κ := κ) s v π) {p q : κ[X]} (hp : Irreducible p)
    (hq : Irreducible q) (hpos : 0 < v (aeval s p)) :
    v (aeval s q) = 0 ∨ v (aeval s q) = v (aeval s p) := by
  by_cases hd : p ∣ q
  · obtain ⟨c, rfl⟩ := hd
    have hc : IsUnit c := (hq.isUnit_or_isUnit rfl).resolve_left hp.not_isUnit
    right
    rw [map_mul, v.map_mul, val_unit hv c hc, add_zero]
  · left
    have hcop : IsCoprime p q := (Irreducible.coprime_iff_not_dvd hp).mpr hd
    obtain ⟨a, b, hab⟩ := hcop
    refine le_antisymm ?_ (val_aeval_nonneg hv q)
    by_contra hlt'
    have hlt := not_le.mp hlt'
    have h1 : v (aeval s (a * p + b * q)) = 0 := by rw [hab, map_one, v.map_one]
    have h2 : 0 < v (aeval s (a * p + b * q)) := by
      rw [map_add, map_mul, map_mul]
      refine lt_of_lt_of_le (lt_min ?_ ?_) (v.map_add _ _)
      · rw [v.map_mul]; exact lt_of_lt_of_le hpos (le_add_of_nonneg_left (val_aeval_nonneg hv a))
      · rw [v.map_mul]; exact lt_of_lt_of_le hlt (le_add_of_nonneg_left (val_aeval_nonneg hv b))
    rw [h1] at h2
    exact lt_irrefl _ h2

theorem val_aeval_mul (hv : IsPrimeVal (κ := κ) s v π) {p : κ[X]}
    (hp : Irreducible p) (e : ℕ) (he : v (aeval s p) = ((e : ℤ) : WithTop ℤ)) (hpos : 0 < e)
    (f : κ[X]) (hf : f ≠ 0) :
    ∃ n : ℕ, v (aeval s f) = (((n : ℤ) * e : ℤ) : WithTop ℤ) := by
  have hpos' : 0 < v (aeval s p) := by rw [he]; exact_mod_cast hpos
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hf
  | unit u hu => exact ⟨0, by rw [val_unit hv u hu]; simp⟩
  | mul a i ha hi ih =>
    obtain ⟨n, hn⟩ := ih ha
    rcases val_irred hv hp hi hpos' with h | h
    · exact ⟨n, by rw [map_mul, v.map_mul, h, zero_add, hn]⟩
    · refine ⟨n + 1, ?_⟩
      rw [map_mul, v.map_mul, h, hn, he, ← WithTop.coe_add]
      congr 1
      push_cast
      ring

theorem val_adjoin (hv : IsPrimeVal (κ := κ) s v π) {p : κ[X]}
    (hp : Irreducible p) (e : ℕ) (he : v (aeval s p) = ((e : ℤ) : WithTop ℤ))
    (hpos : 0 < e) (c : IntermediateField.adjoin κ {s}) (hc : c ≠ 0) :
    ∃ t : ℤ, v (c : K) = ((t * e : ℤ) : WithTop ℤ) := by
  obtain ⟨f, g, hfg⟩ := (IntermediateField.mem_adjoin_simple_iff (F := κ) (c : K)).mp c.2
  have hc' : (c : K) ≠ 0 := by exact_mod_cast hc
  have hg : aeval s g ≠ 0 := by intro h; rw [h, div_zero] at hfg; exact hc' hfg
  have hf : aeval s f ≠ 0 := by intro h; rw [h, zero_div] at hfg; exact hc' hfg
  have hg0 : g ≠ 0 := by rintro rfl; exact hg (map_zero _)
  have hf0 : f ≠ 0 := by rintro rfl; exact hf (map_zero _)
  obtain ⟨nf, hnf⟩ := val_aeval_mul hv hp e he hpos f hf0
  obtain ⟨ng, hng⟩ := val_aeval_mul hv hp e he hpos g hg0
  have hmul : (c : K) * aeval s g = aeval s f := by rw [hfg, div_mul_cancel₀ _ hg]
  obtain ⟨t0, ht0⟩ := WithTop.ne_top_iff_exists.mp (fun h => hc' ((v.top_iff).mp h))
  have h3 := congrArg v hmul
  rw [v.map_mul, hnf, hng, ← ht0, ← WithTop.coe_add, WithTop.coe_inj] at h3
  exact ⟨(nf : ℤ) - ng, by rw [← ht0]; congr 1; linarith⟩

theorem pow_indep (hv : IsPrimeVal (κ := κ) s v π) {p : κ[X]}
    (hp : Irreducible p) (e : ℕ) (he : v (aeval s p) = ((e : ℤ) : WithTop ℤ)) (hpos : 0 < e) :
    LinearIndependent (IntermediateField.adjoin κ {s}) (fun i : Fin e => π ^ (i : ℕ)) := by
  classical
  rw [linearIndependent_iff']
  intro S g hsum i hi
  by_contra hgi
  set T := S.filter (fun j => g j ≠ 0) with hT
  have hTne : T.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  have hval : ∀ j ∈ T, ∃ t : ℤ, v (g j • π ^ (j : ℕ)) = ((t * e + (j : ℕ) : ℤ) : WithTop ℤ) := by
    intro j hj
    obtain ⟨t, ht⟩ := val_adjoin hv hp e he hpos (g j) (Finset.mem_filter.mp hj).2
    refine ⟨t, ?_⟩
    rw [Algebra.smul_def, v.map_mul, v.map_pow, hv.2.2, IntermediateField.algebraMap_apply, ht,
      ← WithTop.coe_one, ← WithTop.coe_nsmul, ← WithTop.coe_add, nsmul_one]
  obtain ⟨i0, hi0T, hmin⟩ := T.exists_min_image (fun j => v (g j • π ^ (j : ℕ))) hTne
  obtain ⟨t0, ht0⟩ := hval i0 hi0T
  have hlt : ∀ j ∈ T.erase i0, v (g i0 • π ^ (i0 : ℕ)) < v (g j • π ^ (j : ℕ)) := by
    intro j hj
    obtain ⟨hji, hjT⟩ := Finset.mem_erase.mp hj
    refine lt_of_le_of_ne (hmin j hjT) ?_
    intro heq
    obtain ⟨tj, htj⟩ := hval j hjT
    rw [ht0, htj, WithTop.coe_inj] at heq
    apply hji
    apply Fin.ext
    have hm1 : (t0 * e + ((i0 : ℕ) : ℤ)) % (e : ℤ) = (i0 : ℕ) := by
      rw [add_comm, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i0.2)
    have hm2 : (tj * e + ((j : ℕ) : ℤ)) % (e : ℤ) = (j : ℕ) := by
      rw [add_comm, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.2)
    rw [heq, hm2] at hm1
    exact_mod_cast hm1
  have hsumT : ∑ j ∈ T, g j • π ^ (j : ℕ) = 0 := by
    rw [hT, Finset.sum_filter_of_ne]
    · exact hsum
    · intro x _ hx h0; rw [h0, zero_smul] at hx; exact hx rfl
  rw [← Finset.add_sum_erase T _ hi0T] at hsumT
  have htop : v (g i0 • π ^ (i0 : ℕ)) ≠ ⊤ := by rw [ht0]; exact WithTop.coe_ne_top
  have hrest := v.map_lt_sum htop hlt
  have := v.map_add_eq_of_lt_left hrest
  rw [hsumT, v.map_zero] at this
  exact htop this.symm

end Ram

end RamificationBound

open Polynomial in
theorem RamLe_holds : RamLe := by
  intro κ K _ _ _ _ s hs hfin v π hv p hp hpos
  have hne : aeval s p ≠ 0 := RamificationBound.aeval_ne_zero_of_transc hs hp.ne_zero
  obtain ⟨E, hE⟩ := WithTop.ne_top_iff_exists.mp (fun h => hne ((v.top_iff).mp h))
  have hEpos : 0 < E := by rw [← hE] at hpos; exact_mod_cast hpos
  lift E to ℕ using hEpos.le with e
  have hli := RamificationBound.pow_indep hv hp e hE.symm (by exact_mod_cast hEpos)
  have := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  rw [← hE]
  exact_mod_cast this


namespace RamificationBound

open Polynomial IsogenyEstimate.G

theorem val_le_deg_mul {κ K : Type} [Field κ] [CharZero κ] [Field K] [Algebra κ K] {s : K}
    (hs : Transcendental κ s) [FiniteDimensional (IntermediateField.adjoin κ {s}) K]
    {v : AddValuation K (WithTop ℤ)} {π : K}
    (hv : IsPrimeVal (κ := κ) s v π) (f : κ[X]) (hf : f ≠ 0) :
    v (aeval s f) ≤
      (((f.natDegree * Module.finrank (IntermediateField.adjoin κ {s}) K : ℕ) : ℤ) : WithTop ℤ) := by
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hf
  | unit u hu => rw [val_unit hv u hu]; exact_mod_cast (Nat.zero_le _)
  | mul a i ha hi ih =>
    have hq : v (aeval s i) ≤
        ((Module.finrank (IntermediateField.adjoin κ {s}) K : ℤ) : WithTop ℤ) := by
      rcases (val_aeval_nonneg hv i).lt_or_eq with h | h
      · exact RamLe_holds κ K s hs inferInstance v π hv i hi h
      · rw [← h]; exact_mod_cast (Nat.zero_le _)
    have hdi : 1 ≤ i.natDegree :=
      Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hi)
    rw [map_mul, v.map_mul, natDegree_mul hi.ne_zero ha]
    refine le_trans (add_le_add hq (ih ha)) ?_
    rw [← WithTop.coe_add, WithTop.coe_le_coe]
    push_cast
    nlinarith

end RamificationBound

end IsogenyEstimate.E
