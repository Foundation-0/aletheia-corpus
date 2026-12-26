/- Reading edition
Proves combinatorial maximum arguments for lattice-periodic functions on rational points
via three-torsion translates, characterizing shifts of level-nine characteristics and
deriving a theta nonvanishing criterion.
-/

import P.Periods.F.FrobeniusReductionOfThetaCoordinates
import P.Periods.B.BalancedThetaCertificatesAndEnumeration

namespace PeriodLatticeRealization

open Matrix Transcendence.K Torsion5 Jacobian2 AbelianVarietyArithmetic diagonalEqualizer diagonalEqualizer.K

variable {L : ComplexSubfield} [NumberField L] {e : AlgNumbers →+* ℂ} {E : ℚ → AlgNumbers} {g p : ℕ} {X : Ab L e E (Fin g)} [Fact p.Prime]
  {ι : AlgNumbers →+* PadicAlgCl p} {a₀ : RatCharSpace (Fin g)}

private theorem six_factor_product_le {α : Type} {f : α → ℝ} (hfNe : ∀ x, 0 ≤ f x) {a b c d u v : α} {A B C D U V : ℝ}
    (h : f a ≤ A ∧ f b ≤ B ∧ f c ≤ C ∧ f d ≤ D ∧ f u ≤ U ∧ f v ≤ V) :
    f a * f b * f c * f d * f u * f v ≤ A * B * C * D * U * V := by
  simpa only [Fin.prod_univ_six, cons_val] using Finset.prod_le_prod₀ (s := .univ) (f := fun i => f (![a, b, c, d, u, v] i))
    (g := ![A, B, C, D, U, V]) (fun _ _ => hfNe _) fun i _ => by fin_cases i <;> simp [h]

private theorem mem_of_eq_of_mem3 {A : Type} [AddCommGroup A] {S : AddSubgroup A} {x y : A} (h : x ∈ S) (e : y = x) : y ∈ S :=
  e ▸ h

section Size

variable {n : Type} [Fintype n] {f : RatCharSpace n → ℝ} {m : ℝ} {t : RatCharSpace n} (hfNe : ∀ a, 0 ≤ f a) (even : ∀ a, f (-a) = f a)
  (exists_torsion_shift_prod_norm_le : ∀ a b c d u v s, 3 • s = a + b + c + d + u + v → ∃ β ∈ UltrametricTheta.T n 3, f a * f b * f c * f d * f u * f v ≤
    f (a - s + β) * f (b - s + β) * f (c - s + β) * f (d - s + β) * f (u - s + β) * f (v - s + β))
  (m0 : 0 < m)
include hfNe even exists_torsion_shift_prod_norm_le m0

private theorem le_max_of_periodic (remaining_condition : ∀ a, ∀ l ∈ intLattice n, f (a + l) = f a) (nine : ∀ b ∈ UltrametricTheta.T n 9, f b ≤ m)
    (t₁ : t ∈ UltrametricTheta.T n 9) (hMaxAtTriple : f (3 • t) = m) (a' : RatCharSpace n) : f a' ≤ m := by
  have up : ∀ {x}, x ∈ UltrametricTheta.T n 3 → x ∈ UltrametricTheta.T n 9 := fun h => UltrametricTheta.torsion_le_of_dvd (by decide) h
  classical
  obtain ⟨N, hNNeZero7, o⟩ := exists_nsmul_mem_int_lattice a'
  obtain ⟨a, a₁, a₂⟩ := UltrametricTheta.exists_max_on_torsion (mul_ne_zero hNNeZero7 (by decide : 9 ≠ 0)) remaining_condition
  refine (a₂ a' (UltrametricTheta.torsion_le_of_dvd (dvd_mul_right _ _) o)).trans ?_
  obtain ⟨β, b₁, b₂⟩ := exists_torsion_shift_prod_norm_le a (-a) a a a (3 • t) (a + t) (by module)
  have w : ∀ {x}, x ∈ UltrametricTheta.T n 9 → x ∈ UltrametricTheta.T n (N * 9) := fun h => UltrametricTheta.torsion_le_of_dvd (dvd_mul_left _ _) h
  have e₁ : f (a - (a + t) + β) ≤ m := nine _ (by simpa using add_mem (neg_mem t₁) (up b₁))
  have e₂ := a₂ _ (add_mem (sub_mem (neg_mem a₁) (add_mem a₁ (w t₁))) (w (up b₁)))
  have e₃ := a₂ _ (add_mem (sub_mem (w (nsmul_mem t₁ 3)) (add_mem a₁ (w t₁))) (w (up b₁)))
  have p : 0 < f a := m0.trans_le (hMaxAtTriple ▸ a₂ _ (w (nsmul_mem t₁ 3)))
  rw [even, hMaxAtTriple] at b₂
  have : f a * f a * f a * f a * f a * m ≤ m * f a * m * m * m * f a :=
    b₂.trans (six_factor_product_le hfNe ⟨e₁, e₂, e₁, e₁, e₁, e₃⟩)
  refine le_of_pow_le_pow_left₀ three_ne_zero m0.le (le_of_mul_le_mul_right (a := f a ^ 2 * m) ?_ (by positivity))
  linarith

omit [Fintype n] in
private theorem sq_le_mul_max_of_shift (le : ∀ a, f a ≤ m) (hMaxAtTriple : f (3 • t) = m) (a b : RatCharSpace n) (o : f b = m) :
    ∃ β ∈ UltrametricTheta.T n 3, f a ^ 2 ≤ f (a - (b + t) + β) * m := by
  obtain ⟨β, b₁, b₂⟩ := exists_torsion_shift_prod_norm_le a (-a) b b b (3 • t) (b + t) (by module)
  rw [even, o, hMaxAtTriple] at b₂
  have : f a * f a * m * m * m * m ≤ f (a - (b + t) + β) * m * m * m * m * m :=
    b₂.trans (six_factor_product_le hfNe ⟨le_rfl, le _, le _, le _, le _, le _⟩)
  refine ⟨β, b₁, le_of_mul_le_mul_right (a := m ^ 4) ?_ (by positivity)⟩
  linarith

omit [Fintype n] in
private theorem shifted_value_mul_pow_le_pow (le : ∀ a, f a ≤ m) (top : ∀ b ∈ UltrametricTheta.T n 9, ∃ c, c - b ∈ UltrametricTheta.T n 3 ∧ f c = m) {a x : RatCharSpace n}
    {N : ℝ} (hFBound14 : ∀ y, y - a ∈ UltrametricTheta.T n 9 → f y ≤ N) (hx : x ∈ UltrametricTheta.T n 9) : f (3 • a + x) * m ^ 4 ≤ N ^ 5 := by
  have up : ∀ {x}, x ∈ UltrametricTheta.T n 3 → x ∈ UltrametricTheta.T n 9 := fun h => UltrametricTheta.torsion_le_of_dvd (by decide) h
  obtain ⟨c, c₁, c₂⟩ := top _ hx
  obtain ⟨y, y₁, y₂⟩ : ∃ y ∈ UltrametricTheta.T n 9, 3 • y = c - x := ⟨_, (UltrametricTheta.inv_smul_mem_torsion_mul three_ne_zero c₁ :), by module⟩
  obtain ⟨β, b₁, b₂⟩ := exists_torsion_shift_prod_norm_le (-(3 • a + x)) c c c (-c) (-c) (y - a) (by rw [smul_sub, y₂]; abel)
  have c₃ : c ∈ UltrametricTheta.T n 9 := by simpa using add_mem (up c₁) hx
  have k : ∀ x ∈ UltrametricTheta.T n 9, f (x - (y - a) + β) ≤ N := fun x h => hFBound14 _
    (mem_of_eq_of_mem3 (add_mem (sub_mem h y₁) (up b₁)) (by abel))
  have k₁ := k c c₃
  have k₂ := k _ (neg_mem c₃)
  rw [even, even, c₂] at b₂
  have : f (3 • a + x) * m * m * m * m * m ≤ m * N * N * N * N * N :=
    b₂.trans (six_factor_product_le hfNe ⟨le _, k₁, k₁, k₁, k₂, k₂⟩)
  refine le_of_mul_le_mul_right (a := m) ?_ m0
  linarith

private theorem le_max_and_exists_attains_near {j : ℕ} (remaining_condition : ∀ a, ∀ l ∈ intLattice n, f (a + l) = f a)
    (low : ∀ a, ∃ x, 3 ^ j • x ∈ intLattice n ∧ f (a + x) ≠ 0) (nine : ∀ b ∈ UltrametricTheta.T n 9, f b ≤ m)
    (top : ∀ b ∈ UltrametricTheta.T n 9, ∃ c, c - b ∈ UltrametricTheta.T n 3 ∧ f c = m) (a : RatCharSpace n) :
    f a ≤ m ∧ ∃ b ∈ UltrametricTheta.T n 3, f (a + b) = m := by
  obtain ⟨u, u₁, hMaxAtTriple⟩ := top 0 (zero_mem _)
  obtain ⟨t, t₁, rfl⟩ : ∃ t ∈ UltrametricTheta.T n 9, 3 • t = u :=
    ⟨_, (UltrametricTheta.inv_smul_mem_torsion_mul three_ne_zero (sub_zero u ▸ u₁ : u ∈ UltrametricTheta.T n 3) :), by module⟩
  have le := le_max_of_periodic hfNe even exists_torsion_shift_prod_norm_le m0 remaining_condition nine t₁ hMaxAtTriple
  have step := sq_le_mul_max_of_shift hfNe even exists_torsion_shift_prod_norm_le m0 le hMaxAtTriple
  choose B B₁ B₂ using fun a => UltrametricTheta.exists_max_on_torsion (n := n) (by decide : 9 ≠ 0) (g := fun b => f (a + b))
    fun b l hl => by rw [← add_assoc, remaining_condition _ l hl]
  have hFBound14 : ∀ a x, x - a ∈ UltrametricTheta.T n 9 → f x ≤ f (a + B a) := fun a x h => by simpa using B₂ a _ h
  have triple := fun a => shifted_value_mul_pow_le_pow hfNe even exists_torsion_shift_prod_norm_le m0 le top (hFBound14 a) (B₁ (3 • a))
  have deep : ∀ i a, 3 ^ i • a ∈ intLattice n → m ≤ f (a + B a) := fun i => by
    induction i with
    | zero => exact fun a h => hMaxAtTriple ▸ hFBound14 a _ (sub_mem (nsmul_mem t₁ 3) (UltrametricTheta.torsion_le_of_dvd (one_dvd _) h))
    | succ i ih =>
      refine fun a h => le_of_pow_le_pow_left₀ (n := 5) (by decide) (hfNe _) (le_trans ?_ (triple a))
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (ih _ (by rwa [← mul_smul, ← pow_succ])) (by positivity)
  have pos : ∀ a, 0 < f (a + B a) := fun a => by
    obtain ⟨x, x₁, x₂⟩ := low a
    obtain ⟨β, b₁, b₂⟩ := step (a + x) _ ((le _).antisymm (deep j x x₁))
    refine (pos_of_mul_pos_left ((pow_pos ((hfNe _).lt_of_ne' x₂) 2).trans_le b₂) m0.le).trans_le (hFBound14 a _ ?_)
    exact mem_of_eq_of_mem3 (sub_mem (UltrametricTheta.torsion_le_of_dvd (by decide) b₁) (add_mem (B₁ x) t₁)) (by abel)
  have all : m ≤ f (a + B a) := by
    classical
    obtain ⟨N, hNNeZero7, o⟩ := exists_nsmul_mem_int_lattice a
    obtain ⟨c, c₁, c₂⟩ := UltrametricTheta.exists_max_on_torsion hNNeZero7 (g := fun a => -f (a + B a)) fun a l hl => by
      have : l ∈ UltrametricTheta.T n 9 := nsmul_mem hl 9
      exact congrArg _ ((hFBound14 a _ (mem_of_eq_of_mem3 (add_mem this (B₁ (a + l))) (by abel))).antisymm
        (hFBound14 _ _ (mem_of_eq_of_mem3 (sub_mem (B₁ a) this) (by abel))))
    simp only [neg_le_neg_iff] at c₂
    refine le_trans (le_of_pow_le_pow_left₀ four_ne_zero (hfNe _) (le_of_mul_le_mul_left ?_ (pos c))) (c₂ a o)
    rw [← pow_succ']
    exact (mul_le_mul_of_nonneg_right (c₂ _ (nsmul_mem c₁ 3)) (by positivity)).trans (triple c)
  obtain ⟨c, c₁, c₂⟩ := top _ (sub_mem (B₁ a) t₁)
  obtain ⟨β, b₁, b₂⟩ := step (a + B a) c c₂
  rw [(le _).antisymm all, sq] at b₂
  refine ⟨le a, _, sub_mem b₁ c₁, (le _).antisymm ((le_of_mul_le_mul_right b₂ m0).trans_eq (congrArg f ?_))⟩
  abel

end Size

private theorem up_shift_iff_mem_lattice {b b' : LayeredIndex (Fin g) 9} :
    (∃ t, PiIExponential.up b' = PiIExponential.up b + 3 • t) ↔ 3 • (hpq2 b' - hpq2 b) ∈ intLattice (Fin g) := by
  have k : ∀ {x y : ℕ} {z : ℤ}, (x : ℤ) = y + 3 • z ↔ 3 • ((x : ℚ) / 9 - y / 9) = z := fun {x y z} => by
    rw [← Int.cast_inj (α := ℚ), nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    constructor <;> intro <;> linarith
  simp only [TwistedTheta.mem_int_lattice_iff, Prod.ext_iff, funext_iff, PiIExponential.up, hpq2, TwistedTheta.hApprox13, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Nat.cast_ofNat, k]

omit [NumberField L] in
theorem exists_isBalancedMap_iff_balancedAtLevelNine (t : p ≠ 3) : (∃ a₀, IsThreeDominant ι X.θ a₀) ↔ IsBalancedAtLevelNine ι fun c => X.θ (hpq2 c) := by
  have h := abstract_theta_map (X.mollify.thetaRel 3 (by decide)) ι
  have remaining_condition : ∀ a, ∀ l ∈ intLattice (Fin g), ‖ι (X.θ (a + l))‖ = ‖ι (X.θ a)‖ := fun a l hl => by
    rw [h.remaining_condition a l hl, norm_mul, UltrametricTheta.norm_char_eq_one h, one_mul]
  have red : ∀ x, 9 • x ∈ intLattice (Fin g) → ∃ d : LayeredIndex (Fin g) 9, x - hpq2 d ∈ intLattice (Fin g) ∧ ‖ι (X.θ x)‖ = ‖ι (X.θ (hpq2 d))‖ :=
    fun x o => (LatticeResidues.exists_residue_mod_lattice (by decide) o).imp fun d l => ⟨l, by rw [← remaining_condition (hpq2 d) _ l, add_sub_cancel]⟩
  constructor
  · rintro ⟨a₀, z, m⟩ a b
    obtain ⟨β, b₁, b₂⟩ := (m (hpq2 b)).2
    obtain ⟨d, d₁, d₂⟩ := red (hpq2 b + β) (smul_add 9 _ β ▸ add_mem (LatticeResidues.nsmul_torsion_rep_mem (by decide) b) (nsmul_mem_lattice_of_dvd2 (by decide) b₁))
    rw [d₂] at b₂
    refine ⟨d, ?_⟩
    obtain ⟨s, hs⟩ := (up_shift_iff_mem_lattice (b := b) (b' := d)).2 (by
      convert sub_mem b₁ (nsmul_mem d₁ 3) using 1
      module)
    exact ⟨s, hs, fun o => z (by simpa [o] using b₂.symm), b₂ ▸ (m _).1⟩
  intro u
  obtain ⟨c, hc⟩ := Finite.exists_max fun c : LayeredIndex (Fin g) 9 => ‖ι (X.θ (hpq2 c))‖
  obtain ⟨d, -, -, d₀, -⟩ := u c c
  have m0 : 0 < ‖ι (X.θ (hpq2 c))‖ := (norm_pos_iff.2 ((_root_.map_ne_zero ι).2 d₀)).trans_le (hc d)
  obtain ⟨j, C, hj⟩ := theta_norm_ratio_bounded X.hFinMod.sg (r := 3) (by decide) e X.hFinMod.exceptionRateNNReal ι
  refine ⟨hpq2 c, fun z => by simp [z] at m0, le_max_and_exists_attains_near (f := fun a => ‖ι (X.θ a)‖) (j := j)
    (fun _ => norm_nonneg _) (fun a => congrArg _ (h.even a)) (fun a b c d u v s o => ?_) m0 remaining_condition
    (fun a => (hj a 0 (by simp)).imp fun _ o => ⟨o.1, norm_ne_zero_iff.2 o.2.1⟩)
    (fun b o => (red b o).elim fun d l => l.2.trans_le (hc d)) fun b o => ?_⟩
  · have := UltrametricTheta.exists_torsion_shift_prod_norm_le h three_ne_zero (padic_norm_nat_eq_one_of_not_dvd fun d => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 d))
      (Fintype.card_fin 6) ![a, b, c, d, u, v]
    simp only [Fin.prod_univ_six, Fin.sum_univ_six, cons_val, ← o] at this
    rwa [show ((3 : ℕ) : ℚ)⁻¹ • 3 • s = s by module] at this
  · obtain ⟨d, d₁, -⟩ := red b o
    obtain ⟨d', s, hs, -, l⟩ := u c d
    refine ⟨hpq2 d', ?_, (hc d').antisymm l⟩
    change 3 • _ ∈ intLattice _
    convert sub_mem (up_shift_iff_mem_lattice.1 ⟨s, hs⟩) (nsmul_mem d₁ 3) using 1
    module

end PeriodLatticeRealization
