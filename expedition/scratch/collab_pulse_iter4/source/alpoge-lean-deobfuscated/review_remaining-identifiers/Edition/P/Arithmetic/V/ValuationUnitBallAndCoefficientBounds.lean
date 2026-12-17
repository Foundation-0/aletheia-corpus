/- Reading edition
Develops size estimates and growth bounds in the valuation unit ball, then uses
independence after reduction to bound coefficients and obtain optimal approximations.
-/

import P.Arithmetic.R.ResidueFrameConstantDescent

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [HasAttainedConstantBound K t]
local notation "ι" => algebraMap K F
local notation "A" => nuUnitBall K t
local notation "T" => tInUnitBall K t

def unitBallNu (g : A) : ℝ := nu2 K t g
def HasLevel (k : ℕ) (g : A) : Prop := (g : F) ∈ degreeBounded K t k
def constOfNormLeOne (c : K) (h : ‖c‖ ≤ 1) : A := ⟨ι c, (nu_algebra_map c).le.trans h⟩
variable {f g c : nuUnitBall K t} {r s : ℝ} {j k : ℕ}
theorem bounded_scalar_is_constant (c : K) (h : ‖c‖ ≤ 1) : IsConstant (constOfNormLeOne c h : A) := ⟨c, rfl⟩
theorem size_bounded_scalar (c : K) (h : ‖c‖ ≤ 1) : unitBallNu (constOfNormLeOne c h : A) = ‖c‖ := nu_algebra_map c
theorem val_nonneg2 (g : A) : 0 ≤ unitBallNu g := nu_nonneg _
theorem size_le_one (g : A) : unitBallNu g ≤ 1 := g.2
theorem size_one4 : unitBallNu (1 : A) = 1 := nu_one2
theorem val_zero12 : unitBallNu (0 : A) = 0 := nu_zero
theorem val_neg4 (g : A) : unitBallNu (-g) = unitBallNu g := nu_neg _
theorem size_pow (g : A) (n : ℕ) : unitBallNu (g ^ n) = unitBallNu g ^ n := nu_pow _ n
theorem size_pos_of_ne_zero (h : g ≠ 0) : 0 < unitBallNu g := lt_of_not_ge fun a => h (Subtype.ext (eq_zero_of_nu_le_zero a))
theorem ne_zero_of_size_pos (h : 0 < unitBallNu g) : g ≠ 0 := by rintro rfl; exact h.ne' val_zero12
theorem size_mul3 (f g : A) : unitBallNu (f * g) ≤ unitBallNu f * unitBallNu g := nu_mul_le _ _
theorem size_mul_le_left (f g : A) : unitBallNu (f * g) ≤ unitBallNu f := (size_mul3 f g).trans (mul_le_of_le_one_right (val_nonneg2 f) (size_le_one g))
theorem size_mul_le_right (f g : A) : unitBallNu (f * g) ≤ unitBallNu g := mul_comm g f ▸ size_mul_le_left g f
theorem val_add_le2 (a : unitBallNu f ≤ r) (b : unitBallNu g ≤ r) : unitBallNu (f + g) ≤ r := ad a b
theorem size_add_lt (a : unitBallNu f < r) (b : unitBallNu g < r) : unitBallNu (f + g) < r := nu_add_lt_of_lt a b
theorem size_sub_le2 (a : unitBallNu f ≤ r) (b : unitBallNu g ≤ r) : unitBallNu (f - g) ≤ r := nu_sub_le_of_le a b
theorem size_sub_lt (a : unitBallNu f < r) (b : unitBallNu g < r) : unitBallNu (f - g) < r := nu_sub_lt a b
theorem val_eq_of_sub_lt (a : unitBallNu (f - g) < unitBallNu g) : unitBallNu f = unitBallNu g := by
  refine le_antisymm (by simpa using val_add_le2 a.le (le_refl (unitBallNu g))) (le_of_not_gt fun b => ?_)
  simpa using size_sub_lt b a
theorem IsConstant.size_mul3 (h : IsConstant c) (g : A) : unitBallNu (c * g) = unitBallNu c * unitBallNu g := by
  obtain ⟨k, e⟩ := h
  show nu2 K t (c * g) = nu2 K t c * nu2 K t g
  rw [e, nu_algebra_map_mul, nu_algebra_map]
theorem IsConstant.val_mul_lt_of_lt_one (h : IsConstant c) (h0 : c ≠ 0) (a : unitBallNu g < 1) : unitBallNu (c * g) < unitBallNu c := by
  rw [h.size_mul3]; exact mul_lt_of_lt_one_right (size_pos_of_ne_zero h0) a
theorem IsConstant.hSteps (h : IsConstant c) (a : unitBallNu (c * g) < unitBallNu c) : unitBallNu g < 1 := by
  rw [h.size_mul3] at a; exact lt_of_not_ge fun b => a.not_ge (le_mul_of_one_le_right (val_nonneg2 c) b)
theorem IsConstant.neg_mem2 (a : IsConstant f) : IsConstant (-f) := by obtain ⟨c, a⟩ := a; exact ⟨-c, by simp [a]⟩
theorem IsConstant.zero18 : IsConstant (0 : A) := ⟨0, by simp⟩
theorem IsConstant.ofNat_mem2 (n : ℕ) [n.AtLeastTwo] : IsConstant (OfNat.ofNat n : A) :=
  ⟨OfNat.ofNat n, by rw [map_ofNat]; exact map_ofNat (nuUnitBall K t).subtype n⟩
theorem size_two_eq_norm : unitBallNu (2 : A) = ‖(2 : K)‖ := by
  rw [← nu_two (t := t)]; exact congrArg _ (map_ofNat (nuUnitBall K t).subtype 2)
theorem exists_constant_same_size (g : A) : ∃ c : A, IsConstant c ∧ unitBallNu c = unitBallNu g := by
  obtain ⟨c, e⟩ := nu_eq_norm_const (K := K) (t := t) g
  exact ⟨constOfNormLeOne c (e ▸ g.2), bounded_scalar_is_constant _ _, (size_bounded_scalar _ _).trans e.symm⟩
theorem exists_constant_max_size (f g : A) : ∃ c : A, IsConstant c ∧ unitBallNu c = max (unitBallNu f) (unitBallNu g) := by
  rcases max_choice (unitBallNu f) (unitBallNu g) with a | a <;> rw [a] <;> exact exists_constant_same_size _
theorem IsConstant.exists_factor_of_le (h : IsConstant c) (a : unitBallNu g ≤ unitBallNu c) : ∃ r, g = c * r ∧ (IsConstant g → IsConstant r) ∧ ∀ k, HasLevel k g → HasLevel k r := by
  rcases eq_or_ne c 0 with rfl | h0
  · have : g = 0 := Subtype.ext (eq_zero_of_nu_le_zero (a.trans val_zero12.le))
    exact ⟨g, by rw [this, mul_zero], id, fun _ => id⟩
  have p := size_pos_of_ne_zero h0
  obtain ⟨k, e⟩ := h
  have e' : unitBallNu c = ‖k‖ := by rw [unitBallNu, e, nu_algebra_map]
  have hIotaNe : ι k ≠ 0 := e ▸ fun z => h0 (Subtype.ext z)
  refine ⟨⟨g / ι k, ?_⟩, Subtype.ext ?_, fun ⟨b, hb⟩ => ⟨b / k, ?_⟩, fun _ h => degreeBounded.div_const2 h k⟩
  · show nu2 K t _ ≤ 1
    rw [nu_div_const, ← e', div_le_one p]; exact a
  · show (g : F) = c * (g / ι k)
    rw [e, mul_div_cancel₀ _ hIotaNe]
  · show (g : F) / ι k = _
    rw [hb, map_div₀]
theorem IsConstant.root4 [IsAlgClosed K] (h : IsConstant c) {n : ℕ} (hn : 0 < n) : ∃ r : A, IsConstant r ∧ r ^ n = c := by
  obtain ⟨k, e⟩ := h
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq k hn
  have : ‖b‖ ^ n ≤ 1 := by rw [← norm_pow, hb, ← nu_algebra_map (t := t), ← e]; exact c.2
  refine ⟨constOfNormLeOne b ((pow_le_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 this), bounded_scalar_is_constant _ _, Subtype.ext ?_⟩
  show (ι b) ^ n = c
  rw [← map_pow, hb, e]
theorem HasLevel.of_constant (h : IsConstant c) : HasLevel 0 c := by obtain ⟨k, e⟩ := h; rw [HasLevel, e]; exact degreeBounded.c k
theorem HasLevel.encoding_of_combined_input : HasLevel 1 T := degreeBounded.encoding_of_combined_input
theorem HasLevel.mono (a : HasLevel j g) (e : j ≤ k) : HasLevel k g := degreeBounded.mono a e
theorem HasLevel.add (a : HasLevel j f) (b : HasLevel k g) : HasLevel (max j k) (f + g) := degreeBounded.add a b
theorem HasLevel.sub2 (a : HasLevel j f) (b : HasLevel k g) : HasLevel (max j k) (f - g) := degreeBounded.sub2 a b
theorem HasLevel.neg_mem2 (a : HasLevel j f) : HasLevel j (-f) := degreeBounded.neg_mem2 a
theorem HasLevel.mul (a : HasLevel j f) (b : HasLevel k g) : HasLevel (j + k) (f * g) := degreeBounded.mul a b
theorem HasLevel.pow (a : HasLevel j f) (n : ℕ) : HasLevel (j * n) (f ^ n) := degreeBounded.pow a n
macro "cn" : tactic => `(tactic| (repeat' with_reducible first | assumption | exact IsConstant.one2 | exact IsConstant.zero18 | apply IsConstant.add | apply IsConstant.sub2 | apply IsConstant.neg_mem2 | apply IsConstant.mul | apply IsConstant.pow | exact IsConstant.ofNat_mem2 _))
macro "gg" : tactic => `(tactic| ((with_reducible apply HasLevel.mono); (focus (repeat' with_reducible first | exact HasLevel.of_constant (by assumption) | assumption | exact HasLevel.encoding_of_combined_input | exact HasLevel.of_constant IsConstant.one2 | apply HasLevel.add | apply HasLevel.sub2 | apply HasLevel.neg_mem2 | apply HasLevel.mul | apply HasLevel.pow | exact HasLevel.of_constant (IsConstant.ofNat_mem2 _))); decide))

theorem ReductionSystem.z (R : ReductionSystem K t) (a : unitBallNu g < 1) (x : R.V) : R.ρ x g = 0 := (R.ker g).1 a x
theorem ReductionSystem.nz (R : ReductionSystem K t) (h : IsConstant c) (a : unitBallNu c = 1) (x : R.V) : R.ρ x c ≠ 0 := fun z => (R.size_lt_one c h x z).ne a
theorem exists_quotient_ker_lt (hr : 0 < r) : ∃ (B : Type) (_ : CommRing B) (φ : A →+* B), ∀ g, φ g = 0 ↔ unitBallNu g < r :=
  ⟨A ⧸ nuOpenBallIdeal K t r hr, inferInstance, Ideal.Quotient.mk _, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩

theorem norm_coeff_le_of_independent (R : ReductionSystem K t) {n : ℕ} (f : Fin n → A) (x : R.V)
    (h : ∀ a : Fin n → R.κ x, (∀ i, a i ∈ (R.G x).C) → ∑ i, a i * R.ρ x (f i) = 0 → ∀ i, a i = 0)
    (c : Fin n → K) (i : Fin n) : ‖c i‖ ≤ nu2 K t (∑ i, ι (c i) * f i) := by
  haveI : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨m, hm⟩ := Finite.exists_max fun i => ‖c i‖
  refine (hm i).trans (le_of_not_gt fun b => ?_)
  have p : 0 < ‖c m‖ := (nu_nonneg _).trans_lt b
  have q : ∀ i, ‖c i / c m‖ ≤ 1 := fun i => by rw [norm_div, div_le_one p]; exact hm i
  have e : unitBallNu (∑ i, constOfNormLeOne _ (q i) * f i) < 1 := by
    have : ((∑ i, constOfNormLeOne _ (q i) * f i : A) : F) = (∑ i, ι (c i) * f i) / ι (c m) := by
      rw [AddSubmonoidClass.coe_finset_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by
        show ι (c i / c m) * f i = _
        rw [map_div₀]; ring
    rw [unitBallNu, this, nu_div_const, div_lt_one p]; exact b
  have := R.z e x
  rw [map_sum] at this
  refine R.nz (bounded_scalar_is_constant _ (q m)) ?_ x (h _ (fun i => ReductionSystem.constant_mem (bounded_scalar_is_constant _ (q i)) x) (by simpa only [map_mul] using this) m)
  rw [size_bounded_scalar, div_self (norm_pos_iff.1 p), norm_one]
theorem constant_size_le_sum_of_independent (R : ReductionSystem K t) {n : ℕ} (f : Fin n → A) (x : R.V)
    (h : ∀ a : Fin n → R.κ x, (∀ i, a i ∈ (R.G x).C) → ∑ i, a i * R.ρ x (f i) = 0 → ∀ i, a i = 0)
    (c : Fin n → A) (hc : ∀ i, IsConstant (c i)) (i : Fin n) : unitBallNu (c i) ≤ unitBallNu (∑ i, c i * f i) := by
  choose k hk using hc
  have := norm_coeff_le_of_independent R f x h k i
  rw [unitBallNu, unitBallNu, hk, nu_algebra_map, AddSubmonoidClass.coe_finset_sum]
  simpa only [MulMemClass.coe_mul, hk] using this
theorem opt [IsAlgClosed K] (h2 : ‖(2 : K)‖ = 1 / 2) (hS : Spec K t) (R : ReductionSystem K t) {n : ℕ} (f : Fin n → A)
    (hf : ∀ i, HasLevel k (f i)) (x : R.V)
    (h : ∀ a : Fin n → R.κ x, (∀ i, a i ∈ (R.G x).C) → ∑ i, a i * R.ρ x (f i) = 0 → ∀ i, a i = 0) (hg : HasLevel k g) :
    ∃ c : Fin n → A, (∀ i, IsConstant (c i) ∧ unitBallNu (c i) ≤ unitBallNu g) ∧ ∀ (π s : A) (c' : Fin n → A), IsConstant π → π ≠ 0 →
      g - ∑ i, c i * f i = π * s → (∀ i, IsConstant (c' i)) → unitBallNu (s - ∑ i, c' i * f i) < 1 → unitBallNu s < 1 := by
  obtain ⟨c, hc⟩ := hS.opt k n (fun i => f i) g hg (fun i => ⟨hf i, le_of_nu_le (f i).2⟩)
    fun c a i => (norm_coeff_le_of_independent R f x h c i).trans_lt (a.nu2 h2 one_pos)
  have b : ∀ i, ‖c i‖ ≤ unitBallNu g := fun i => le_of_not_gt fun a => by
    have p : 0 < ‖c i‖ := (val_nonneg2 g).trans_lt a
    have := hc (c i) (fun j => -c j / c i) (strict_le_of_nu_lt (by
      have : ((g : F) - ∑ j, ι (c j) * f j) / ι (c i) - ∑ j, ι (-c j / c i) * f j = g / ι (c i) := by
        simp only [map_div₀, map_neg, sub_div, Finset.sum_div, neg_div, neg_mul, Finset.sum_neg_distrib,
          div_mul_eq_mul_div]
        ring
      rw [this, nu_div_const, div_lt_one p]; exact a)) i
    rw [norm_div, norm_neg, div_self p.ne'] at this; exact this.false
  refine ⟨fun i => constOfNormLeOne (c i) ((b i).trans (size_le_one g)), fun i => ⟨bounded_scalar_is_constant _ _, (size_bounded_scalar _ _).le.trans (b i)⟩, ?_⟩
  rintro π s c' ⟨p, hp⟩ h0 e hc' a
  choose k hk using hc'
  have p0 : ι p ≠ 0 := hp ▸ fun z => h0 (Subtype.ext z)
  have e' : (g : F) - ∑ j, ι (c j) * f j = ι p * s := by
    have := congrArg Subtype.val e
    rw [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, hp] at this
    exact this
  have := hc p k (strict_le_of_nu_lt (by
    rw [e', mul_div_cancel_left₀ _ p0]
    rw [unitBallNu, AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finset_sum] at a
    simpa only [MulMemClass.coe_mul, hk] using a))
  have z : unitBallNu (∑ i, c' i * f i) < 1 := (R.ker _).2 fun x => by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [map_mul, R.z (g := c' i) (by rw [unitBallNu, hk, nu_algebra_map]; exact this i), zero_mul]
  simpa using size_add_lt a z

end ArithmeticCore.GaussNorm
