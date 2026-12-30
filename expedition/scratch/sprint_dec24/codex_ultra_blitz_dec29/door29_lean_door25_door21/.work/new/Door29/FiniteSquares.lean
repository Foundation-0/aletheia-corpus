import Door29.FiniteTypes
import Door29.Weyl

/-! # Height descent and sums of squared simple pairings -/

namespace Door21.Torus

variable {n h : Nat} {A : Fin n → V n} {P : List (V n)} {rho : V n}

theorem DenData.reachable (d : DenData A P rho h)
    (step : ∀ r ∈ P, ∃ i, 0 < dot (A i) r) (r : V n) (hr : r ∈ P) :
    ∃ i, Orbit (refl A) (basis i) r := by
  obtain ⟨i, hi⟩ := step r hr
  obtain ⟨L, he, hl⟩ := d.flip i
  rcases List.mem_cons.mp (he.subset hr) with e | hm
  · subst r
    exact ⟨i, .start⟩
  · have hf : refl A i r ∈ P :=
      he.symm.subset (List.mem_cons_of_mem _ (hl.subset (List.mem_map.mpr ⟨r, hm, rfl⟩)))
    have pos := d.pos _ hf
    have lt : (ht (refl A i r)).toNat < (ht r).toNat := by
      rw [refl, Weyl.ht_plus, Weyl.ht_smul_basis] at pos ⊢
      omega
    obtain ⟨j, hj⟩ := DenData.reachable d step _ hf
    exact ⟨j, (Weyl.r_twice d.diag i r) ▸ Orbit.step i hj⟩
termination_by (ht r).toNat

set_option maxHeartbeats 100000000
set_option maxRecDepth 16384

theorem descent6 : ∀ r ∈ P6, ∃ i, 0 < dot (A6 i) r := by decide +kernel

theorem sq6 : ∀ i,
    ((P6 ++ P6.map neg).map fun v => dot (A6 i) v * dot (A6 i) v).sum =
      ((4 * Door21.h ⟨.E,6⟩ : Nat) : Int) := by decide +kernel

theorem descent7 : ∀ r ∈ P7, ∃ i, 0 < dot (A7 i) r := by decide +kernel

theorem sq7 : ∀ i,
    ((P7 ++ P7.map neg).map fun v => dot (A7 i) v * dot (A7 i) v).sum =
      ((4 * Door21.h ⟨.E,7⟩ : Nat) : Int) := by decide +kernel

theorem descent8 : ∀ r ∈ P8, ∃ i, 0 < dot (A8 i) r := by decide +kernel

theorem sq8 : ∀ i,
    ((P8 ++ P8.map neg).map fun v => dot (A8 i) v * dot (A8 i) v).sum =
      ((4 * Door21.h ⟨.E,8⟩ : Nat) : Int) := by decide +kernel

end Door21.Torus
