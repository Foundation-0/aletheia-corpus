/- Reading edition
Uses symplectic lattice biduality to show that proportional theta values under all
admissible translations force two points to differ by a lattice vector.
-/

import P.Periods.T.ThetaNullHeightStatements
import P.AdditionalResults.L.LevelTwoThetaNondegeneracy

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

def IsDualLatticeVector (Λ : AddSubgroup (V ν)) (b : V ν) : Prop := ∀ l ∈ Λ, ∃ n : ℤ, sym b l = n

theorem exists_int_pair_of_integral_symp {x : V ν} (h : ∀ l, ∃ n : ℤ, sym (localShiftPoint l) x = n) : ∃ l, x = localShiftPoint l := by
  choose n hn using h
  refine ⟨(fun i => -n (0, Pi.single i 1), fun i => n (Pi.single i 1, 0)), ?_⟩
  ext i
  · simpa [sym, localShiftPoint, dotProduct, Pi.single_apply, neg_eq_iff_eq_neg] using hn (0, Pi.single i 1)
  · simpa [sym, localShiftPoint, dotProduct, Pi.single_apply] using hn (Pi.single i 1, 0)

theorem mem_lattice_of_mem_symp_bidual {Λ : AddSubgroup (V ν)} (hΛ : ∀ y ∈ Λ, ∃ l, y = localShiftPoint l) {x : V ν}
    (h : ∀ b, IsDualLatticeVector Λ b → ∃ n : ℤ, sym b x = n) : x ∈ Λ := by
  obtain ⟨x, rfl⟩ := exists_int_pair_of_integral_symp fun l => h _ fun y hy => (hΛ y hy).elim fun l' e => ⟨_, e ▸ PiIExponential.sym_latticePoint l l'⟩
  let H := Λ.comap (AddMonoidHom.mk' localShiftPoint PiIExponential.latticePoint_add)
  by_contra hx
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (a := (x : _ ⧸ H)) (mt (QuotientAddGroup.eq_zero_iff x).1 hx)
  let χ : _ →+ AddCircle (1 : ℚ) := AddMonoidHom.comp c (QuotientAddGroup.mk' H)
  choose q hq using fun l => QuotientAddGroup.mk_surjective (χ l)
  have key (l : (ν → ℤ) × (ν → ℤ)) : (∃ n : ℤ, sym (fun i => q (0, Pi.single i 1), fun i => -q (Pi.single i 1, 0))
      (localShiftPoint l) = n) ↔ χ l = 0 := by
    have e : l = ∑ i, l.2 i • ((0, Pi.single i 1) : (ν → ℤ) × (ν → ℤ)) + ∑ i, l.1 i • (Pi.single i 1, 0) := by
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    have e' : χ l = (∑ i, l.2 i • q (0, Pi.single i 1) + ∑ i, l.1 i • q (Pi.single i 1, 0) : ℚ) := by
      conv_lhs => rw [e]
      simp only [map_add, map_sum, map_zsmul, hq, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sum,
        QuotientAddGroup.mk_zsmul]
    rw [e', AddCircle.coe_eq_zero_iff]
    refine exists_congr fun n => ?_
    rw [eq_comm, ← Rat.cast_inj (α := ℝ)]
    simp [sym, localShiftPoint, dotProduct, mul_comm]
  refine hc ((key x).1 (h _ fun y hy => ?_))
  obtain ⟨l, rfl⟩ := hΛ y hy
  exact (key l).2 ((congrArg c ((QuotientAddGroup.eq_zero_iff l).2 hy)).trans c.map_zero)

theorem sixteen_smul_half_point_mem_dual {Λ : AddSubgroup (V ν)} (hΛ : ∀ y ∈ Λ, ∃ l, y = localShiftPoint l) (b : LayeredIndex ν 2) :
    IsDualLatticeVector Λ ((16 : ℝ) • point2 b) := fun y hy => by
  obtain ⟨l, rfl⟩ := hΛ y hy
  rw [PiIExponential.torsionPoint_eq_inv_smul, smul_smul, PiIExponential.sym_smul_left, PiIExponential.sym_latticePoint]
  generalize (PiIExponential.up b).1 ⬝ᵥ l.2 - (PiIExponential.up b).2 ⬝ᵥ l.1 = n
  exact ⟨8 * n, by push_cast; ring⟩

omit [DecidableEq ν] in
theorem IsDualLatticeVector.add {Λ : AddSubgroup (V ν)} {b b' : V ν} (h : IsDualLatticeVector Λ b) (h' : IsDualLatticeVector Λ b') : IsDualLatticeVector Λ (b + b') :=
  fun y hy => (h y hy).elim fun n e => (h' y hy).elim fun n' e' =>
    ⟨n + n', by rw [PiIExponential.sym_add_left, e, e', Int.cast_add]⟩

theorem sub_mem_lattice_of_theta_proportional {Ω : Matrix ν ν ℂ} (h : CellAssignment Ω) {Λ : AddSubgroup (V ν)} (hΛ : ∀ y ∈ Λ, ∃ l, y = localShiftPoint l)
    {a a' : V ν} {c : ℂ} (k : ∀ t, IsDualLatticeVector Λ ((16 : ℝ) • t) →
      translateWitt 1 t (thetaChar Ω) ((16 : ℝ) • a) = c * translateWitt 1 t (thetaChar Ω) ((16 : ℝ) • a')) : a - a' ∈ Λ := by
  have e (y : V ν) : ((2 : ℕ) : ℝ) • (8 : ℝ) • y = (16 : ℝ) • y := by
    rw [smul_smul]
    norm_num
  obtain ⟨l, hl⟩ := h.exists_lattice_of_levelTwo_proportional (a := (8 : ℝ) • a) (a' := (8 : ℝ) • a') (c := c)
    (funext fun b => by simpa only [Transcendence.K.scaledTranslatedThetaChar, e, Pi.smul_apply, smul_eq_mul] using k _ (sixteen_smul_half_point_mem_dual hΛ b))
  have e' : (16 : ℝ) • a = (16 : ℝ) • a' + localShiftPoint ((2 : ℤ) • l) := by
    rw [← e, hl, smul_add, e, PiIExponential.latticePoint_zsmul]
    norm_num
  have key (t) (ht : IsDualLatticeVector Λ ((16 : ℝ) • t)) : (-1 : ℂ) ^ (((2 : ℤ) • l).1 ⬝ᵥ ((2 : ℤ) • l).2) *
      ex (-(sym (localShiftPoint ((2 : ℤ) • l)) ((16 : ℝ) • a') : ℝ)) * ex ((2 * sym t (localShiftPoint ((2 : ℤ) • l)) : ℝ) : ℂ) = c := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (h.thetaTorsion_ne_zero even_two two_ne_zero ((2 : ℝ)⁻¹ • ((16 : ℝ) • a' + t)))
    have h₁ := k (t + point2 b) (smul_add (16 : ℝ) t _ ▸ ht.add (sixteen_smul_half_point_mem_dual hΛ b))
    have h₂ : translateWitt 1 (t + point2 b) (thetaChar Ω) ((16 : ℝ) • a') ≠ 0 := mul_ne_zero (PiIExponential.ex_ne_zero _) fun z => hb (by
      simp [Transcendence.K.scaledTranslatedThetaChar, translateWitt, smul_smul, add_assoc, z])
    rw [e', translateTheta_add_lattice h, mul_left_inj' h₂] at h₁
    rw [← h₁, PiIExponential.sym_add_left, PiIExponential.torsionPoint_eq_inv_smul, PiIExponential.sym_smul_left _ _ (_⁻¹), PiIExponential.latticePoint_zsmul, PiIExponential.sym_smul_right (localShiftPoint _), PiIExponential.sym_latticePoint]
    generalize (PiIExponential.up b).1 ⬝ᵥ l.2 - (PiIExponential.up b).2 ⬝ᵥ l.1 = n
    congr 1
    refine (PiIExponential.ex_eq_of_sub_even n ?_).symm
    push_cast
    ring
  refine mem_lattice_of_mem_symp_bidual hΛ fun b hb => ?_
  have h₁ := (key ((16 : ℝ)⁻¹ • b) (by simpa [smul_smul] using hb)).trans
    (key 0 fun y _ => ⟨0, by simp [sym]⟩).symm
  rw [mul_right_inj' (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (PiIExponential.ex_ne_zero _))] at h₁
  obtain ⟨n, hn⟩ := exists_int_of_ex_two_mul (h₁.trans (by simp [sym, ex]))
  refine ⟨n, ?_⟩
  rw [← hn, ← sub_eq_iff_eq_add'.2 e', ← smul_sub, PiIExponential.sym_smul_left, PiIExponential.sym_smul_right, inv_mul_cancel_left₀ (by norm_num)]

end PeriodLatticeRealization
