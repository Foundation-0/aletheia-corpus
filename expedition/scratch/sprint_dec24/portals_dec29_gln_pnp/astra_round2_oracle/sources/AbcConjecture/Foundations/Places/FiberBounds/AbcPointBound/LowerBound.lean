module

public import AbcConjecture.Foundations.Places.FiberBounds.AbcPointBound.UpperBound
public import AbcConjecture.Foundations.Places.FiberBounds.AbcPointBound.DegreeBound
public import AbcConjecture.Foundations.Places.FiberBounds.AbcPointBound.FinitePlace
public import AbcConjecture.Foundations.Places.FiberBounds.AbcPointBound.Tower

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations
namespace AbcPoint
open HCone Arith Matrix PP.Sub
variable {A : Arith}

def nodes : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![1, !![-1, 1; -1, 0], !![0, 1; -1, 0]]

theorem det_nodes (v : Fin 3) : (nodes v).det = 1 := by fin_cases v <;> simp [nodes]

theorem det_nodes_ne (v : Fin 3) : (intCastMatrix₂ ℚ (nodes v)).det ≠ 0 := by
  rw [intCastMatrix₂, ← Int.cast_det, det_nodes]
  simp

theorem supNorm_nodes (v : Fin 3) : supNorm (nodes v) ≤ 1 :=
  Finset.sup_le fun ⟨i, j⟩ _ => by fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [nodes]

namespace Four
variable {a b c : ℕ} {E : HarderNarasimhan.Data A.M 4} {R₀ R₁ : ℕ} {ν : Twist A} (h : Four a b c E R₀ R₁ ν)
include h

theorem nodes_row (v : Fin 3) : intCastMatrix₂ ℚ (nodes v) 0 = E.g v.castSucc 0 := by
  rw [congrFun h.rows v.castSucc]
  ext i
  fin_cases v <;> fin_cases i <;> simp [nodes]

theorem apart : Pairwise fun v w : Fin 3 => intCastMatrix₂ ℚ (nodes v) 0 0 * intCastMatrix₂ ℚ (nodes w) 0 1 ≠
    intCastMatrix₂ ℚ (nodes v) 0 1 * intCastMatrix₂ ℚ (nodes w) 0 0 := fun v w hvw => by
  simpa only [h.nodes_row] using E.apart ((Fin.castSucc_injective 3).ne hvw)

def three : IntegerNodeData A 3 :=
  ⟨⟨fun v => intCastMatrix₂ ℚ (nodes v), det_nodes_ne, h.apart, fun v => E.z v.castSucc, fun _ => R₀, h.int⟩, nodes,
    fun _ => rfl, det_nodes, fun _ => h.fin _, 1, supNorm_nodes⟩

theorem three_totalRange_eq : h.three.RR = 3 * R₀ := by simp [three, HarderNarasimhan.Data.RR]

theorem Gam_le (e : ℕ) (v : Fin 3) : h.three.Gam e ≤ node (intCastMatrix₂ ℚ (nodes v)) (E.z v.castSucc) R₀ e := iInf_le _ v

theorem Gam_eq_inf {e : ℕ} (he : 2 * R₁ ≤ e) :
    E.Gam e = h.three.Gam e ⊓ (HarderNarasimhan.filtrationLattice (E.z 3) R₁).comap (intCastMatrix₂ ℚ (taylor (a : ℤ) c (2 * R₁) e)) := by
  rw [Gam_succ E h.three.toData h.nodes_row (fun _ => rfl) (fun v => by rw [h.range]; fin_cases v <;> rfl),
    intCastMatrix_taylor he, ← node_eq_comap (Nat.cast_ne_zero.2 h.c_ne) (E.det 3) (congrFun h.rows 3) h.int₃ he, h.range]
  rfl

theorem two_le : 2 * R₁ ≤ 2 * E.RR := by rw [h.RR]; omega

theorem onto : img (fromCols (taylor (a : ℤ) c (2 * R₁) (2 * E.RR)) (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
    (subDirectSum (h.three.Gam (2 * E.RR)) (HarderNarasimhan.filtrationLattice (E.z 3) R₁)) = ⊤ := by
  refine img_eq_top _ ?_
  rw [← h.Gam_eq_inf h.two_le, length_Gamma_eq E le_rfl, length_Gamma_eq h.three.toData (by rw [h.three_totalRange_eq, h.RR]; omega),
    length_lattice_eq_mean_add h.int₃, h.three_totalRange_eq, A.mass, h.RR]
  simp [three, Fin.sum_univ_four, Fin.sum_univ_three, h.range]
  ring

variable (d : Degree A)

include d in
theorem local_part :
    A.gain a (E.z 3) (E.z 0) + A.gain b (E.z 3) (E.z 1) + A.gain c (E.z 3) (E.z 2) +
      (Real.log a * ((R₀ - (E.z 0).mean) * (R₁ - (E.z 3).mean) - colengthMoment (E.z 3) R₁) +
        Real.log b * ((R₀ - (E.z 1).mean) * (R₁ - (E.z 3).mean) - colengthMoment (E.z 3) R₁) +
        Real.log c * ((R₀ - (E.z 2).mean) * (R₁ - (E.z 3).mean) - colengthMoment (E.z 3) R₁)) ≤
    ∑ ℓ ∈ primes a ∪ primes b ∪ primes c, Real.log ℓ * A.tauAt ℓ
      (fromCols (taylor (a : ℤ) c (2 * R₁) (2 * E.RR)) (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
      (subDirectSum (h.three.Gam (2 * E.RR)) (HarderNarasimhan.filtrationLattice (E.z 3) R₁)) := by
  have one := fun (v : Fin 3) {u : ℕ} (hu : u ≠ 0) (e : nodes v 0 0 * a + nodes v 0 1 * c = u) =>
    le_sum_tauAt d (word_Gam h.three.toData h.three.fin _) (h.fin v.castSucc) (h.fin 3) h.int₃ (det_nodes v)
      (h.Gam_le _ v) h.onto hu fun j i => e ▸ pow_dvd_taylor_mul h.two_le _ _ j i
  have h₀ := one 0 h.a_ne (by simp [nodes])
  have h₁ := one 1 h.b_ne (by simp [nodes, ← h.add])
  have h₂ := one 2 h.c_ne (by simp [nodes])
  rw [sum_colg_mul_affine h.int₃ (R₀ - Fil.mean _) 1 fun _ => by rw [one_mul, sub_right_comm]] at h₀ h₁ h₂
  rw [Finset.sum_union (Finset.disjoint_union_left.2 ⟨disjoint_primes h.a_ne h.c_ne h.cop_ac,
    disjoint_primes h.b_ne h.c_ne h.coprime_b_c⟩), Finset.sum_union (disjoint_primes h.a_ne h.b_ne h.cop)]
  simp only [Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc] at h₀ h₁ h₂
  linarith

theorem below {m : ℝ} (inf4 : d.ratVolume (towerSub (E.z 0) R₀) (towerRow (c / a) R₀) ≤
      (E.z 0).mean * Real.log (c / a) + m) :
    d.degTw ν (h.three.Gam (2 * E.RR)) - d.Dnu ν (E.z 3) + A.gain a (E.z 3) (E.z 0) + A.gain b (E.z 3) (E.z 1) +
        A.gain c (E.z 3) (E.z 2) + d.bInf (E.z 3) (E.z 0) R₁ R₀ (c / a) -
        Real.log c * ((E.RR + ∑ v, (E.z v).mean) * (R₁ - (E.z 3).mean) + 8 * R₁ ^ 2) -
        (Real.log 2 * (4 * R₁ * (E.RR + R₀)) + mg (2 * E.RR + 2 * R₁) + 2 * R₁ * (m + 3 * mg (4 * R₀ + 3)) +
          3 * mg ((2 * R₀ + 2) * (2 * R₁) + (2 * E.RR + 2 * R₁))) ≤
      d.degTw ν (E.Gam (2 * E.RR)) := by
  have hΓ := word_Gam h.three.toData h.three.fin (2 * E.RR)
  have hS : ∀ j : Fin (2 * R₁), A.Word ((E.z 3).step (R₁ - j)) := fun _ => (h.fin 3).2 _
  have onto := h.onto
  rw [img, intCastMatrix_fromCols_one, map_fromCols, PP.Sub.map_one, intCastMatrix_taylor h.two_le] at onto
  have first : h.three.Gam (2 * E.RR) ≤ coef (E.z 0) R₀ (2 * E.RR) := by
    simpa [nodes, node_one] using h.Gam_le (2 * E.RR) 0
  obtain ⟨q, hq, real⟩ := at_infty d h.a_pos (h.add ▸ Nat.le_add_right a b) h.two_le hΓ (h.fin 0) (h.int 0)
    (h.fin 3) first onto inf4
  have disp := display d _ ν hΓ (word_tensorDirectSum hS) h.onto (primes a ∪ primes b ∪ primes c)
    (by
      simp only [Finset.disjoint_union_left]
      exact ⟨⟨h.disjoint ⟨b * c * (a + c), by ring⟩ h.a_ne, h.disjoint ⟨a * c * (a + c), by ring⟩ h.b_ne⟩,
        h.disjoint ⟨a * b * (a + c), by ring⟩ h.c_ne⟩) hq
  have star : d.degTw ν (HarderNarasimhan.filtrationLattice (E.z 3) R₁) = -d.Dnu ν (E.z 3) := by
    rw [d.Dnu_eq_sum ν (h.fin 3) h.int₃, neg_neg, sum_levels R₁ fun i => d.degTw ν ((E.z 3).step i)]
    exact d.degTw_familyDirectSum ν hS
  have loc := h.local_part d
  rw [← HarderNarasimhan.filtrationLattice, ← h.Gam_eq_inf h.two_le, star, intCastMatrix_taylor h.two_le, Fintype.card_fin, Fintype.card_fin] at disp
  have ha : (0 : ℝ) < a := Nat.cast_pos.2 h.a_pos
  have hb : (0 : ℝ) < b := Nat.cast_pos.2 (Nat.pos_of_ne_zero h.b_ne)
  have hc : (0 : ℝ) < c := Nat.cast_pos.2 (Nat.pos_of_ne_zero h.c_ne)
  have low : Real.log b ≤ Real.log c := Real.log_le_log hb (by exact_mod_cast h.add ▸ Nat.le_add_left b a)
  have high : Real.log c ≤ Real.log 2 + Real.log b := by
    rw [← Real.log_mul two_ne_zero hb.ne']
    exact Real.log_le_log hc (by exact_mod_cast (by have := h.add; have := h.le; omega : c ≤ 2 * b))
  rw [Real.log_div hc.ne' ha.ne', sum_colg_mul_affine h.int₃ (((2 * E.RR : ℕ) : ℝ) * Real.log 2 +
    (((2 * E.RR : ℕ) : ℝ) - 1) * Real.log c - (R₀ - (E.z 0).mean) * (Real.log c - Real.log a)) (Real.log a)
    fun _ => by ring] at real
  obtain ⟨m₃, m₃'⟩ := abs_le.1 (abs_mean_le h.int₃)
  obtain ⟨m₁, m₁'⟩ := abs_le.1 (abs_mean_le (h.int 1))
  simp only [Fin.castSucc_one] at m₁ m₁'
  have Υ : 0 ≤ Real.log c := Real.log_natCast_nonneg c
  have two : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have W : (R₀ - (E.z 1).mean) * (R₁ - (E.z 3).mean) - colengthMoment (E.z 3) R₁ ≤ 2 * R₀ * (2 * R₁) := by
    have := mul_le_mul (show R₀ - (E.z 1).mean ≤ 2 * R₀ by linarith) (show R₁ - (E.z 3).mean ≤ 2 * R₁ by linarith)
      (by linarith) (by positivity)
    linarith [zero_le_mom (z := E.z 3) (R := R₁)]
  have e₁ := mul_le_mul_of_nonneg_left W (sub_nonneg.2 low)
  have e₂ := mul_le_mul_of_nonneg_right (show Real.log c - Real.log b ≤ Real.log 2 by linarith)
    (show (0 : ℝ) ≤ 2 * R₀ * (2 * R₁) by positivity)
  have e₃ := mul_le_mul_of_nonneg_left (show R₁ - (E.z 3).mean ≤ 2 * R₁ by linarith)
    (show (0 : ℝ) ≤ 2 * E.RR * Real.log 2 by positivity)
  have e₄ := mul_le_mul_of_nonneg_left (colengthMoment_le (z := E.z 3) (R := R₁)) Υ
  have e₅ := mul_le_mul_of_nonneg_left
    (show (R₁ - (E.z 3).mean) * (R₁ - 1 - (E.z 3).mean) ≤ 4 * R₁ ^ 2 by nlinarith) Υ
  have RR : (E.RR : ℝ) = 3 * R₀ + R₁ := by exact_mod_cast h.RR
  rw [Fin.sum_univ_four]
  push_cast at real
  rw [RR] at real e₃ ⊢
  linarith

end Four
end AbcPoint
end AbcFoundations
