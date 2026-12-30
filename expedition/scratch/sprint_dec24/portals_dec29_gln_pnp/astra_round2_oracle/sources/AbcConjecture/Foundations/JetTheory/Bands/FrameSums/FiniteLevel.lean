module

public import AbcConjecture.Foundations.JetTheory.Bands.FrameSums.TotalSum
public import AbcConjecture.Foundations.JetTheory.Bands.Degenerations

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace AbcFoundations.JetTheory.Top
open HCone
variable {K : Type} [Field K] {M N : FiniteLengthSystem.{0} K} {c : FiniteLengthSystem.Degen M N} {V' : N.F}

section Shift
variable {V : M.F} (h : FiniteLengthSystem.IsGrAlong c V V')
include h
theorem inner_fil_opposite_eq_neg (x : M.F) : ip (c.fil x) V' = -ip x V := by
  linarith [(h.opp.keeps_iff _).1 (h.keeps x), h.ip_eq x]
theorem inner_fil_box_opposite (x y : M.F) : ip (c.fil x) (c.fil y ⊞₂ V') = ip (c.fil x) (c.fil y) - ip x V := by
  rw [h.opp.symm.inner_box_of_keeps (h.keeps y).symm (h.keeps x).symm, inner_fil_opposite_eq_neg h, sub_eq_add_neg]
theorem nrm_opp : nrm V' = nrm V := (opp_nrm h.opp).1.trans (degen_nrm c V)
theorem inner_box_opposite_box_opposite (x y : M.F) :
    ip (c.fil x ⊞₂ V') (c.fil y ⊞₂ V') = ip (c.fil x) (c.fil y) - ip x V - ip y V + nrm V ^ 2 := by
  have low := h.opp.symm.keeps_box (h.keeps x).symm h.opp.symm.keeps_left
  rw [h.opp.symm.inner_box_of_keeps (h.keeps y).symm low, coneInner_comm, inner_fil_box_opposite h, coneInner_comm _ V', box_comm, inner_self_box, nrm_opp h,
    coneInner_comm V', inner_fil_opposite_eq_neg h, coneInner_comm]
  ring
theorem keeps_low {n n' x : M.F} (ho : Fil.Opp n n') (hV : Fil.Keeps n n' V) (hx : Fil.Keeps n n' x) :
    Fil.Opp (c.fil n) (c.fil n') ∧ Fil.Keeps (c.fil n) (c.fil n') (c.fil x ⊞₂ V') := by
  obtain ⟨opp, -, kept⟩ := grAlong_opp h ho hV
  exact ⟨opp, opp.keeps_box (degen_keeps c opp hx).1 kept⟩
end Shift

variable {p : ℕ} [Fact p.Prime] {a : Act (FinitaryGL p) M} {Q : Half a} (hQ : Q.Far) {E B B' C : Sp p}
  [FiniteDimensional (ZMod p) E] (h : FiniteLengthSystem.IsGrAlong c (tot Q E) V') {u v : Vec p} {φ ψ : Form p}
include hQ h

theorem nrm_low (le : B ≤ E) :
    nrm (c.fil (tot Q B) ⊞₂ V') ^ 2 = sq Q * (finrank (ZMod p) E - finrank (ZMod p) B) := by
  have := finiteDimensional_of_le le
  rw [← coneInner_self, inner_box_opposite_box_opposite h, coneInner_self, degen_nrm, nrm_tot hQ, nrm_tot hQ, inner_totalSum_of_le hQ le]
  ring
theorem le_inner_tot_box_opposite (le : B ≤ E) (le' : B' ≤ E) (hC : C ≤ B) (hC' : C ≤ B') :
    sq Q * (finrank (ZMod p) C - finrank (ZMod p) B - finrank (ZMod p) B' + finrank (ZMod p) E) ≤
      ip (c.fil (tot Q B) ⊞₂ V') (c.fil (tot Q B') ⊞₂ V') := by
  have := finiteDimensional_of_le le
  have := finiteDimensional_of_le le'
  rw [inner_box_opposite_box_opposite h, nrm_tot hQ, inner_totalSum_of_le hQ le, inner_totalSum_of_le hQ le']
  linarith [sq_mul_finrank_le_inner_tot hQ hC hC', inner_le_inner_degen c (tot Q B) (tot Q B')]
theorem inner_fil_F_totalSum_box_nonneg (le : B ≤ E) (hu : u ∈ B) (u0 : u ≠ 0) : 0 ≤ ip (c.fil (Q.F u)) (c.fil (tot Q B) ⊞₂ V') := by
  have := finiteDimensional_of_le le
  have sub : line u ≤ B := (span_singleton_le_iff_mem _ _).2 hu
  rw [inner_fil_box_opposite h, ← tot_line hQ u0, inner_totalSum_of_le hQ (sub.trans le), ← inner_totalSum_of_le hQ sub]
  exact sub_nonneg.2 (inner_le_inner_degen c _ _)
theorem opp_low (hu : u ∈ E) (hφ : φ u ≠ 0) :
    Fil.Opp (c.fil (Q.F u)) (c.fil (tot Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') := by
  have out : u ∉ E ⊓ LinearMap.ker φ := fun h => hφ h.2
  have sum : Q.F u ⊞₂ tot Q (E ⊓ LinearMap.ker φ) = tot Q E := by rw [← tot_step hQ out, line_sup_ker hu hφ]
  have coh : c.fil (tot Q E) = c.fil (Q.F u) ⊞₂ c.fil (tot Q (E ⊓ LinearMap.ker φ)) := by
    have u0 := ne_zero_of_notMem out
    have sub : line u ≤ E := (span_singleton_le_iff_mem _ _).2 hu
    rw [← sum]
    refine Fil.mapVal_box_of_dist _ _ _ (h.rig ?_)
    rw [sum, ← tot_line hQ u0, coneInner_self, coneInner_comm _ (tot Q (line u)), coneInner_comm (tot Q E), nrm_tot hQ,
      inner_totalSum_of_le hQ sub, inner_totalSum_of_le hQ inf_le_left, finrank_span_singleton u0, finrank_ker hu hφ]
    push_cast
    ring
  rw [Fil.Opp, ← h.opp.symm.box_assoc (h.keeps _).symm (h.keeps _).symm, ← coh]
  exact h.opp
theorem orth_F (hu : u ∈ E) (hv : v ∈ E) (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    ip (c.fil (Q.F u)) (c.fil (Q.F v)) = 0 ∧
      ip (c.fil (Q.F u)) (c.fil (tot Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') = 0 := by
  have h₂ := (opp_low hQ h hv h₁).ip_add_ip_nonpos (c.fil (Q.F u))
  have h₃ := inner_fil_F_totalSum_box_nonneg hQ h (B := E ⊓ LinearMap.ker ψ) inf_le_left ⟨hu, h₀⟩ u0
  have h₄ := (inner_F_F_nonneg Q u0 fun e => h₁ (by rw [e, map_zero])).trans (inner_le_inner_degen c _ (Q.F v))
  constructor <;> linarith
theorem orth_H (hu : u ∈ E) (hv : v ∈ E) (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    ip (c.fil (tot Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') (c.fil (tot Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') = 0 ∧
      (c.fil (tot Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') ⊞₂ (c.fil (tot Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') =
        c.fil (tot Q (E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ)) ⊞₂ V' := by
  have d₁ := finrank_ker hu hφ
  have d₂ := finrank_ker hv h₁
  have d₃ := finrank_ker (B := E ⊓ LinearMap.ker ψ) ⟨hu, h₀⟩ hφ
  have l₁ : E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E ⊓ LinearMap.ker φ := inf_le_inf_right _ inf_le_left
  have l₂ : E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E ⊓ LinearMap.ker ψ := inf_le_left
  have l₃ : E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E := l₂.trans inf_le_left
  have ge := le_inner_tot_box_opposite hQ h inf_le_left inf_le_left l₁ l₂
  have le := (opp_low hQ h hu hφ).ip_add_ip_nonpos (c.fil (tot Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V')
  rw [coneInner_comm, (orth_F hQ h hu hv (fun e => hφ (by rw [e, map_zero])) h₀ h₁).2, zero_add, coneInner_comm] at le
  have n₁ := nrm_low hQ h (B := E ⊓ LinearMap.ker φ) inf_le_left
  have n₂ := nrm_low hQ h (B := E ⊓ LinearMap.ker ψ) inf_le_left
  have n₃ := nrm_low hQ h l₃
  have p₁ := le_inner_tot_box_opposite hQ h l₃ inf_le_left le_rfl l₁
  have p₂ := le_inner_tot_box_opposite hQ h l₃ inf_le_left le_rfl l₂
  generalize (finrank (ZMod p) E : ℝ) = m at *
  generalize (finrank (ZMod p) ↥(E ⊓ LinearMap.ker φ) : ℝ) = m₁ at *
  generalize (finrank (ZMod p) ↥(E ⊓ LinearMap.ker ψ) : ℝ) = m₂ at *
  generalize (finrank (ZMod p) ↥(E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ) : ℝ) = m₃ at *
  obtain rfl : m₁ = m₂ := by linarith
  subst d₁ d₃
  have zero := le_antisymm le (by linarith)
  refine ⟨zero, (eq_box (le_of_sq_le_sq ?_ (nrm_nonneg _)) ?_).symm⟩ <;> rw [nrm_box_sq (_ ⊞₂ V'), zero] <;> linarith

end AbcFoundations.JetTheory.Top
