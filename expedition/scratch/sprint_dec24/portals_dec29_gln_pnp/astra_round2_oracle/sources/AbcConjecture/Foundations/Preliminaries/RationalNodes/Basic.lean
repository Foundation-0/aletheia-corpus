module

public import AbcConjecture.Foundations.JetTheory.BandUniqueness

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone
variable {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} (Kb p)} {C : Finset (OnePoint (ZMod p))}
  {z z' : OnePoint (ZMod p) → M.F}

private theorem rat_back (v : OnePoint (ZMod p)) : Function.invFun (rat (K := Kb p) p) (rat p v) = v :=
  Function.leftInverse_invFun (rat p).injective v
theorem forall_rat {P : OnePoint (ZMod p) → Prop} (h : ∀ v ∈ C, P v) :
    ∀ w ∈ C.map (rat (K := Kb p) p), P (Function.invFun (rat p) w) := fun w hw => by
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hw
  rw [rat_back]
  exact h v hv
theorem strongFiber_congr (h : ∀ v ∈ C, z v = z' v) (s) : hR p C z s = hR p C z' s := hInf_congr p _ _ _ _ (forall_rat h)
theorem hR_pos (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s) (u : M.F) :
    ∑ v ∈ C, ip (z v) u ≤ ip (hR p C z s) u := by
  simpa only [hR, Finset.sum_map, rat_back] using
    hInf_pos p (C.map (rat p)) (fun v => z (Function.invFun (rat p) v)) (rat p s) u
theorem strongFiber_empty (z : OnePoint (ZMod p) → M.F) (s) : hR p ∅ z s = 0 :=
  nrm_eq_zero.1 (le_antisymm (nrm_hInf_le p _ _ _) (nrm_nonneg _))
theorem strongFiber_single {a : OnePoint (ZMod p)} (ha : a ∈ C) (h0 : ∀ v ∈ C, v ≠ a → z v = 0) (s) : hR p C z s = z a := by
  rw [hR, hInf_subset p _ _ (N := {rat p a}) (by simpa using ha), hInf_single, rat_back]
  intro w hw hne
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hw
  rw [rat_back]
  exact h0 v hv fun e => hne (by simp [e])

variable {n n' : M.F} (hn : Fil.Opp n n') (hk : ∀ v ∈ C, Fil.Keeps n n' (z v))
include hn hk
theorem keeps_strongFiber (s) : Fil.Keeps n n' (hR p C z s) := hInf_keeps p _ _ _ hn (forall_rat hk)
theorem strongFiber_box_smul_level (c : ℝ≥0) (s) : hR p C (fun v => z v ⊞₂ c • n) s = hR p C z s ⊞₂ ((C.card : ℝ≥0) * c) • n := by
  simpa only [hR, Finset.sum_const, Finset.card_map, nsmul_eq_mul] using
    hInf_keep p (C.map (rat p)) (fun v => z (Function.invFun (rat p) v)) (rat p s) hn (forall_rat hk) fun _ => c
theorem inner_strongFiber_eq_sum (s) : ip n (hR p C z s) = ∑ v ∈ C, ip n (z v) := by
  have h₁ := hR_pos C z s n
  have h₂ := hR_pos C z s n'
  have h₃ := (hn.keeps_iff _).1 (keeps_strongFiber hn hk s)
  have h₄ : ∑ v ∈ C, ip (z v) n + ∑ v ∈ C, ip (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun v hv => (hn.keeps_iff _).1 (hk v hv)
  simp only [coneInner_comm n]
  linarith

end AbcFoundations.JetTheory
