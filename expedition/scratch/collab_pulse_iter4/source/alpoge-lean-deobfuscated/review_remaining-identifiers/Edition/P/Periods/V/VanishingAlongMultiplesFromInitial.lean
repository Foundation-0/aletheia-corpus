/- Reading edition
Shows that a lattice section vanishing at the first ((2k)N²)^g multiples of a point
vanishes at every multiple. Deduces the analogous vanishing for homogeneous polynomials
evaluated on level N theta coordinates.
-/

import P.Periods.D.DenseThetaOrbitsAndHeightCriteria
import P.Periods.T.ThetaConstantsAsLineBundleSections

namespace PeriodLatticeRealization

open Transcendence.K Transcendence.K.PiIExponential MvPolynomial

variable {g N k n : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {F G : V (Fin g) → ℂ}

theorem IsWeightedAutomorphic.mul_translate_add_sub (h : CellAssignment Ω) (hF : IsWeightedAutomorphic N Ω k F) (hG : IsWeightedAutomorphic N Ω k G) (a : V (Fin g)) :
    IsWeightedAutomorphic N Ω (k + k) fun x => F (x + a) * G (x - a) := by
  have e (x) : F (x + a) * G (x - a) = translateWitt k a F x * translateWitt k (-a) G x := by
    rw [translateWitt, translateWitt, mul_mul_mul_comm, ← ex_add, ← neg_one_smul ℝ a, sym_smul_left, neg_one_smul, ← sub_eq_add_neg]
    simp [ex_zero]
  refine ⟨?_, fun l => _root_.funext fun x => ?_⟩
  · obtain ⟨p, hp, hpEq⟩ := hF.holomorphic.translateWitt h a
    obtain ⟨q, hq, eq⟩ := hG.holomorphic.translateWitt h (-a)
    refine ⟨p * q, hp.mul hq, fun x => (e x).trans ?_⟩
    rw [hpEq, eq, mul_mul_mul_comm, ← ex_add]
    push_cast
    rw [add_mul, Pi.mul_apply]
  · rw [← congrFun (hF.period l) (x + a), ← congrFun (hG.period l) (x - a), translateWitt, translateWitt, translateWitt, mul_mul_mul_comm, ← ex_add,
      add_right_comm, add_sub_right_comm, sub_eq_add_neg x a, ← neg_one_smul ℝ a, sym_add_right, sym_add_right,
      sym_smul_right]
    congr 2
    push_cast
    ring

theorem IsWeightedAutomorphic.vanish_all_multiples_of_initial (h : CellAssignment Ω) (hN : Even N) (N₀ : N ≠ 0) (hF : IsWeightedAutomorphic N Ω k F) (k₀ : k ≠ 0)
    {a : V (Fin g)} (z : ∀ j < ((k + k) * N ^ 2) ^ g, F (j • a) = 0) (j : ℕ) : F (j • a) = 0 := by
  induction j using Nat.strong_induction_on with
  | _ J ih =>
  by_contra ne
  choose b hb using fun s : Fin (J + 1) =>
    Function.ne_iff.1 (trivialAbelianVariety_ne_zero h hN N₀ ((J - s.1) • a - s.1 • a))
  have := IsWeightedAutomorphic.card_le_of_linearIndependent2 h hN N₀ (k := k + k) (by omega) (α := Fin (J + 1)) (fun s =>
    hF.mul_translate_add_sub h (mul_one k ▸ (isSection_theta_const h hN (b s)).pow k) (s.1 • a))
    (Fintype.linearIndependent_iff.2 fun c hc s => by
      induction s using WellFoundedGT.induction with
      | ind s up =>
      have e := congrFun hc ((J - s.1) • a)
      rw [Finset.sum_apply, Finset.sum_eq_single s (fun u _ us => by
        rcases us.lt_or_gt with lt | gt
        · have : u.1 < s.1 := lt
          simp only [Pi.smul_apply, ← add_smul, ih (J - s + u) (by omega), zero_mul, smul_zero]
        · rw [up u gt, zero_smul, Pi.zero_apply]) (by simp)] at e
      simp only [Pi.smul_apply, ← add_smul, Nat.sub_add_cancel s.is_le] at e
      exact (mul_eq_zero.1 e).resolve_right (mul_ne_zero ne (pow_ne_zero k (hb s))))
  simp only [Fintype.card_fin] at this
  exact ne (z J this)

def thetaSectionDimBound (g N k : ℕ) : ℕ := ((k + k) * N ^ 2) ^ g + 1

theorem DenseThetaOrbit.hEvalZero7 {L : Type} [Field L] (o : DenseThetaOrbit g N L) (hN : Even N) (N₀ : N ≠ 0)
    {Q : MvPolynomial (LayeredIndex (Fin g) N) ℂ} (hQ : Q.IsHomogeneous n) (hn : n ≤ k)
    (z : ∀ j < thetaSectionDimBound g N k, eval (trivialAbelianVariety N o.Ω (j • o.a)) Q = 0) (x) : eval (trivialAbelianVariety N o.Ω x) Q = 0 := by
  rcases eq_or_ne n 0 with rfl | n₀
  · have := z 0 (Nat.succ_pos _)
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hQ.totalDegree_le), eval_C] at this ⊢
    exact this
  · exact o.dense Q n hQ ((isSection_eval_homogeneous o.siegelProof hN id hQ).vanish_all_multiples_of_initial o.siegelProof hN N₀ n₀ fun j hj =>
      z j (hj.trans_le (le_add_right (by gcongr)))) x

end PeriodLatticeRealization
