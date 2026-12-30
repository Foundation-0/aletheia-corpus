import PCurvature.Frobenius.PoleBounds.LocalExpansions
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Qify

noncomputable section
namespace PCurvatureTheory.Frob.Local
open Polynomial Matrix Finset
open scoped PowerSeries LaurentSeries Nat
variable {O ι κ : Type} [CommRing O] [Fintype ι] [DecidableEq ι] [Fintype κ] {m b p : ℕ}

theorem newton {Q : ℤ[X] → Prop} {d : ℤ} (add : ∀ f g, Q f → Q g → Q (f + g)) (zero : Q 0) (n j : ℕ) (r : ℤ[X])
    (h : ∀ i c, j ≤ i → i < j + n → d ∣ c * i ! → Q (c • descPochhammer ℤ i)) (hr : (descPochhammer ℤ j * r).natDegree < j + n)
    (hd : ∀ x : ℕ, d ∣ (descPochhammer ℤ j * r).eval ↑x) : Q (descPochhammer ℤ j * r) := by
  induction n generalizing j r with
  | zero =>
    obtain rfl | ne := eq_or_ne r 0
    · simpa
    · simp [(monic_descPochhammer ℤ j).natDegree_mul' ne] at hr
  | succ n ih =>
    obtain ⟨s, e⟩ := X_sub_C_dvd_sub_C_eval (a := (j : ℤ)) (p := r)
    have e : descPochhammer ℤ (j + 1) * s = descPochhammer ℤ j * r - r.eval ↑j • descPochhammer ℤ j := by
      rw [descPochhammer_succ_right, smul_eq_C_mul, ← C_eq_natCast, mul_assoc, ← e]; ring
    have c : d ∣ r.eval ↑j * j ! := by simpa [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_self, mul_comm] using hd j
    rw [← eq_sub_iff_add_eq.1 e]
    refine add _ _ (ih _ _ (fun i c _ _ => h i c (by omega) (by omega)) ?_ fun x => ?_) (h _ _ le_rfl (by omega) c)
    · rw [e]
      exact (natDegree_sub_le _ _).trans_lt (max_lt (by omega) ((natDegree_smul_le _ _).trans_lt (by rw [descPochhammer_natDegree]; omega)))
    · rw [e, eval_sub, eval_smul, descPochhammer_eval_eq_descFactorial]
      exact (hd x).sub (c.trans (mul_dvd_mul_left _ (Nat.cast_dvd_cast (Nat.factorial_dvd_descFactorial _ _))))

variable (p) (T T' : Framed O ι κ m b) (a : Option κ)

def residue : Matrix ι ι O⸨X⸩ := diagonal (fun i => (T.e a i : O⸨X⸩)) + T.B a

def cov : Matrix ι ι O⸨X⸩ →+ Matrix ι ι O⸨X⸩ :=
  nabla theta (theta (germ T a X) • mat T a) (p • (stretch p).mapMatrix (theta (germ T' a X) • mat T' a))

def inFrames (g : Matrix ι ι O⸨X⸩) : Matrix ι ι O⸨X⸩ := T.Hinv a * (g * (stretch p).mapMatrix (T'.H a))

def WeightsGe (n : ℤ) (g : Matrix ι ι O⸨X⸩) : Prop := ∀ i k, Ord ((n + T.e a i - p * T'.e a k) / m) (inFrames p T T' a g i k)

def Respects (g : Matrix ι ι O⸨X⸩) : Prop := ∀ i k, Ord (-b - p * T'.e a k / m) ((g * (T'.H a).map (stretch p)) i k)

theorem frame_eq : m • (T.H a).map theta = m • (theta (germ T a X) • mat T a * T.H a) - T.H a * residue T a := by
  rw [eq_sub_iff_add_eq, ← (isUnit_germ T a).smul_left_cancel, ← Nat.cast_smul_eq_nsmul O⸨X⸩]
  refine (T.eq a).trans ?_
  rw [← smul_mat, ← Nat.cast_smul_eq_nsmul O⸨X⸩]; simp only [Matrix.smul_mul, smul_smul]; rw [mul_comm]

theorem mul_inFrames (g) : T.H a * inFrames p T T' a g = g * (stretch p).mapMatrix (T'.H a) := by rw [inFrames, ← mul_assoc, T.mul_inverse_at, one_mul]

variable {p T T' a} {g : Matrix ι ι O⸨X⸩}

theorem inFrames_cov (hp : p ≠ 0) (n : ℤ) : inFrames p T T' a (m • cov p T T' a g - n • g) = m • (inFrames p T T' a g).map theta -
    residue T a * inFrames p T T' a g + p • (inFrames p T T' a g * (stretch p).mapMatrix (residue T' a)) - n • inFrames p T T' a g := by
  have x := congr(m • Matrix.map $(mul_inFrames p T T' a g) theta)
  have y : m • ((stretch p).mapMatrix (T'.H a)).map theta = p • (stretch p).mapMatrix (m • (T'.H a).map theta) := by
    rw [map_nsmul, smul_comm]; congr 1; ext1; exact (theta_stretch hp _).trans (nsmul_eq_mul _ _).symm
  rw [Fund.leibniz_mul _ theta_mul, Fund.leibniz_mul _ theta_mul, smul_add, smul_add, ← Matrix.smul_mul, ← Matrix.mul_smul g, y, frame_eq, frame_eq] at x
  refine (IsUnit.of_mul_eq_one _ (T.mul_inverse_at a)).mul_left_cancel ?_
  rw [mul_inFrames, cov, nabla_apply]
  generalize theta (germ T a X) • mat T a = M, theta (germ T' a X) • mat T' a = M' at x
  have z (V) : T.H a * (inFrames p T T' a g * V) = g * ((stretch p).mapMatrix (T'.H a) * V) := by rw [← mul_assoc, mul_inFrames, mul_assoc]
  simp only [mul_add, mul_sub, add_mul, sub_mul, map_sub, map_mul, map_nsmul, Matrix.mul_smul, Matrix.smul_mul, mul_assoc, mul_inFrames, z] at x ⊢
  linear_combination (norm := module) -x

theorem WeightsGe.step {n : ℤ} (h : WeightsGe p T T' a n g) (hp : p ≠ 0) : WeightsGe p T T' a (n + 1) (m • cov p T T' a g - n • g) := by
  intro i k
  rw [inFrames_cov hp]
  unfold WeightsGe at h
  generalize inFrames p T T' a g = c at h
  have pos : (0 : ℚ) < m := mod_cast T.m_pos
  have : (m • c.map theta - residue T a * c + p • (c * (stretch p).mapMatrix (residue T' a)) - n • c) i k =
      (m • theta (c i k) - (n + T.e a i - p * T'.e a k) • c i k) - (T.B a * c) i k + p * (c * (stretch p).mapMatrix (T'.B a)) i k := by
    simp only [residue, add_mul, map_add, mul_add, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]
    simp; ring
  rw [this]
  refine .add (.sub (fun ν l => ?_) (.sum fun j _ => ((T.ord_B a i j).mul (h j k)).mono ?_))
    (((Ord.natCast p).mul (.sum fun j _ => ((h i j).mul ((T'.ord_B a j k).stretch hp)).mono ?_)).mono (zero_add _).ge)
  · rw [lt_div_iff₀ pos] at l
    have l : ν * m < n + 1 + T.e a i - p * T'.e a k := mod_cast l
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, HahnSeries.coeff_smul, coeff_theta]
    obtain l | e := (show ν * m ≤ n + T.e a i - p * T'.e a k by omega).lt_or_eq
    · simp [h i k ν ((lt_div_iff₀ pos).2 (mod_cast l))]
    · rw [← e]; simp; ring
  · have : (T.e a i + 1 : ℚ) ≤ m + T.e a j := mod_cast le_add_right (T.e_lt a i)
    field_simp; push_cast; linarith
  · have : (p * T'.e a j + 1 : ℚ) ≤ p * m + p * T'.e a k := mod_cast le_add_right (Nat.mul_lt_mul_of_pos_left (T'.e_lt a j) (Nat.pos_of_ne_zero hp))
    field_simp; push_cast; linarith

theorem WeightsGe.respects (h : WeightsGe p T T' a 0 g) : Respects p T' a g := fun i k => by
  rw [← RingHom.mapMatrix_apply, ← mul_inFrames p T]
  refine .sum fun j _ => ((T.ord_H a i j).mul (h j k)).mono ?_
  have : (0 : ℚ) ≤ T.e a j / m := by positivity
  rw [sub_div, Int.cast_zero, zero_add]; linarith

theorem IdelesOfOrders.heavy {P : ℕ} (h : IdelesOfOrders (-P) g) (hp : p ≠ 0) {L : ℕ} (hL : m * (P + (2 * b + 1) * p) ≤ L) : WeightsGe p T T' a (-L) g := fun i k => by
  refine (IdelesOfOrders.mul (T.order_inverse_entry a) (h.mul fun i k => (T'.ord_H a i k).stretch hp) i k).mono ?_
  have : T.e a i + m * (P + b + p * b) ≤ L + p * T'.e a k := le_add_right (by
    linarith [T.e_lt a i, Nat.le_mul_of_pos_right (m * (b + 1)) (Nat.pos_of_ne_zero hp)])
  qify at this
  rw [div_le_iff₀ (mod_cast T.m_pos)]; push_cast; linarith

theorem Respects.order_bound_of_respects (h : Respects p T' a g) (hp : p ≠ 0) : IdelesOfOrders (-((2 * b + 1) * p)) g := by
  have o : IdelesOfOrders (-b - p) (g * (stretch p).mapMatrix (T'.H a)) := fun i k => (h i k).mono (sub_le_sub_left
    ((div_le_iff₀ (mod_cast T'.m_pos)).2 (mod_cast Nat.mul_le_mul_left p (T'.e_lt a k).le)) _)
  have := o.mul (g := (stretch p).mapMatrix (T'.Hinv a)) fun i k => (T'.order_inverse_entry a i k).stretch hp
  rw [mul_assoc, ← map_mul, T'.mul_inverse_at, map_one, mul_one] at this
  have l : (b : ℚ) ≤ b * p := mod_cast Nat.le_mul_of_pos_right b (Nat.pos_of_ne_zero hp)
  exact this.mono (by linarith)

def killer (m : ℕ) (ε : ℤ) (L : ℕ) : ℤ[X] := ∏ i ∈ range L, (m • ε • X + ((i + 1 : ℕ) : ℤ[X]))

theorem WeightsGe.killer {L : ℕ} (h : WeightsGe p T T' a (-L) g) (hp : p ≠ 0) {Θ : Module.End ℤ (Matrix ι ι O⸨X⸩)} {ε : ℤ}
    (e : ∀ g, ε • Θ g = cov p T T' a g) : WeightsGe p T T' a 0 (aeval Θ (killer m ε L) g) := by
  induction L generalizing g with
  | zero => simpa [Local.killer] using h
  | succ L ih =>
    rw [Local.killer, prod_range_succ, map_mul, Module.End.mul_apply]
    apply ih
    have := h.step hp
    rw [show -(L + 1 : ℕ) + 1 = -(L : ℤ) by simp, neg_smul, sub_neg_eq_add, ← e, natCast_zsmul] at this
    rw [map_add, map_nsmul, map_zsmul, aeval_X, map_natCast, LinearMap.add_apply, Module.End.natCast_apply, LinearMap.smul_apply, LinearMap.smul_apply]
    with_reducible exact this

theorem exists_respects [IsDomain O] [CharZero O] (hp : p ≠ 0) {B : Matrix ι ι O⸨X⸩}
    (hB : theta (germ T a X) • B = p • (stretch p).mapMatrix (theta (germ T' a X) • mat T' a)) {L : ℕ} (hg : WeightsGe p T T' a (-L) g) {c : O⸨X⸩}
    (h : ∀ j, 0 < j → j ≤ L → Divides (j ! * c) ((nabla (dx a) (mat T a) B)^[j] g)) : ∃ r, Respects p T' a (g + c • r) := by
  set N := nabla (dx a) (mat T a) B
  obtain ⟨z, dz, hz⟩ : ∃ z : O⸨X⸩, dx a z = 1 ∧ sgn a • z = theta (germ T a X) :=
    ⟨.single (sgn a) 1, by rw [theta_germ_X]; cases a <;> simp [localDerivative_apply, sgn]⟩
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : Module.End ℤ (Matrix ι ι O⸨X⸩), ∀ g, Θ g = z • N g := ⟨(z • N).toIntLinearMap, fun _ => rfl⟩
  have eq (g) : sgn a • Θ g = cov p T T' a g := by
    rw [hΘ, ← smul_assoc, hz, cov, ← hB]
    simp only [N, nabla_apply, smul_add, smul_sub, Matrix.smul_mul, Matrix.mul_smul]
    congr 2; ext1; exact theta_germ_mul_localDerivative T a _
  have falling (j) : aeval Θ (descPochhammer ℤ j) g = z ^ j • N^[j] g := by
    induction j with
    | zero => simp
    | succ j ih =>
      have : N (z ^ j • N^[j] g) = z ^ j • N (N^[j] g) + dx a (z ^ j) • N^[j] g := (diff T a).nabla_smul _ _
      rw [descPochhammer_succ_right, mul_comm, map_mul, Module.End.mul_apply, ih, map_sub, aeval_X, map_natCast, LinearMap.sub_apply, hΘ, this,
        Module.End.natCast_apply, Function.iterate_succ_apply', smul_add, smul_smul z (dx a _), Fund.leibniz_pow _ (localDerivative_mul a), dz]
      ext1; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have ev (x : ℤ) : (killer m (sgn a) L).eval x = ∏ i ∈ range L, (m * sgn a * x + 1 + i) := by
    rw [killer, eval_prod]; refine prod_congr rfl fun i _ => ?_; simp; ring
  have heavy := hg.killer hp eq
  have deg : (killer m (sgn a) L).natDegree ≤ L := (natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun i _ => by compute_degree).trans (by simp))
  generalize killer m (sgn a) = β at ev heavy deg
  have ev0 : (β L).eval 0 = L ! := by simp [ev, ← prod_range_add_one_eq_factorial, add_comm]
  obtain ⟨s, e⟩ : descPochhammer ℤ 1 ∣ β L - (L ! : ℤ[X]) := by simpa [ev0] using X_sub_C_dvd_sub_C_eval (a := 0) (p := β L)
  have : Divides (L ! * c) (aeval Θ (β L - (L ! : ℤ[X])) g) := by
    rw [e]
    refine newton (Q := fun f => Divides (L ! * c) (aeval Θ f g)) (d := L !) (fun _ _ x y => by simpa using x.add y) (by simp [Divides]) L 1 s
      (fun j y l l' d i k => ?_) ?_ fun x => ?_
    · rw [map_zsmul, LinearMap.smul_apply, falling, Matrix.smul_apply, zsmul_eq_mul]
      refine .trans ?_ (mul_dvd_mul_left _ ((h j l (by omega)).smul _ i k))
      rw [← mul_assoc]
      exact mul_dvd_mul_right (by simpa using Int.cast_dvd_cast (α := O⸨X⸩) _ _ d) _
    · rw [← e, ← C_eq_natCast, natDegree_sub_C]; omega
    · rw [← e, eval_sub, eval_natCast, ev]; exact (Nat.factorial_coe_dvd_prod _ _).sub dvd_rfl
  choose r hr using this
  have : aeval Θ (β L) g = (L ! : O⸨X⸩) • (g + c • .of r) := by
    ext1 i k
    have := hr i k
    rw [map_sub, map_natCast, LinearMap.sub_apply, Module.End.natCast_apply, Matrix.sub_apply, Matrix.smul_apply, nsmul_eq_mul] at this
    simp only [Matrix.smul_apply, Matrix.add_apply, of_apply, smul_eq_mul]; linear_combination this
  refine ⟨.of r, fun i k ν l => ?_⟩
  have o := heavy.respects i k ν l
  rw [this, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, coeff_natCast_mul] at o
  exact (mul_eq_zero.1 o).resolve_left (Nat.cast_ne_zero.2 L.factorial_ne_zero)

end PCurvatureTheory.Frob.Local
