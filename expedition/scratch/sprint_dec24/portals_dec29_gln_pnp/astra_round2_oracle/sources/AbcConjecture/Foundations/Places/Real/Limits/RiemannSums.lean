module

public import AbcConjecture.Foundations.Places.Places
public import AbcConjecture.Foundations.Places.Real.Place.ConvexClosure
public import AbcConjecture.Foundations.Preliminaries.Filtrations.RiemannSums

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard

namespace Closed
variable {T : Closed} {A B n : T.Sub Unit}

theorem rel_ne_top_of_mem_L (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : T.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(T.fin A hA).1, (T.fin B hB).2⟩) (T.rel_triangle A _ B)

theorem eq_of_le_of_vol_le (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) (h : A ≤ B)
    (hv : T.toNormSys.vol B ≤ T.toNormSys.vol A) : A = B := by
  have le : (⟨A, hA⟩ : T.L Unit) ≤ ⟨B, hB⟩ := h
  exact congrArg Subtype.val (le.eq_or_lt.resolve_right fun lt => (T.vol_strictMono Unit lt).not_ge hv)

theorem le_of_forall_rel_le (hfin : T.rel A B ≠ ∞) (h : ∀ ε > 0, (T.rel A B).toReal ≤ ε) : A ≤ B := by
  refine T.strict ((ENNReal.toReal_eq_zero_iff _).1 ?_ |>.resolve_right hfin)
  exact le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using h ε hε) ENNReal.toReal_nonneg

theorem toReal_rel_piPow (hn : n ∈ T.L Unit) {ε : ℝ} (hε : 0 ≤ ε) : (T.rel (T.pw (-ε) n) n).toReal = ε := by
  have hC := T.L_le _ hn
  have le : n ≤ T.pw (-ε) n := (uniformizerPow_zero hC).ge.trans (uniformizerPow_anti (by linarith) hC)
  have := idx_eq_vol (uniformizerPow_mem_L (-ε) hn) hn
  rw [idx, T.rel_of_le le, vol_uniformizerPow _ hn] at this
  simpa using this

theorem le_of_forall_le_piPow (hn : n ∈ T.L Unit) (h : ∀ ε > 0, A ≤ T.pw (-ε) n) : A ≤ n := by
  have key : ∀ ε > 0, T.rel A n ≤ T.rel (T.pw (-ε) n) n := fun ε hε =>
    (T.rel_triangle A _ n).trans (by rw [T.rel_of_le (h ε hε), zero_add])
  have fin := fun ε => rel_ne_top_of_mem_L (uniformizerPow_mem_L (-ε) hn) hn
  exact le_of_forall_rel_le (ne_top_of_le_ne_top (fin 1) (key 1 one_pos)) fun ε hε =>
    (ENNReal.toReal_mono (fin ε) (key ε hε)).trans (toReal_rel_piPow hn hε.le).le

theorem Bounded.pw {φ : ℝ} (h : T.Bounded n φ) (hn : n ∈ T.C Unit) (t : ℝ) : T.Bounded (T.pw t n) (φ + |t|) := by
  have ho := fun s => T.power_mem_aux s _ (o_mem_C_unit (T := T))
  constructor
  · refine (uniformizerPow_anti (show t + φ ≤ _ by linarith [le_abs_self t]) o_mem_C_unit).trans ?_
    rw [uniformizerPow_add _ _ o_mem_C_unit]
    exact (uniformizerPow_le_uniformizerPow_iff t (ho _) hn).2 h.1
  · refine le_trans ?_ (uniformizerPow_anti (show _ ≤ t + -φ by linarith [neg_abs_le t]) o_mem_C_unit)
    rw [uniformizerPow_add _ _ o_mem_C_unit]
    exact (uniformizerPow_le_uniformizerPow_iff t hn (ho _)).2 h.2
end Closed

namespace Place
variable {𝔏 : Type} [RkLat 𝔏] (v : Place 𝔏) {y : Fil 𝔏} {R φ δ : ℝ}

theorem nuTilde_le (hy : y.Within R) {n : v.T.Sub Unit} (hn : n ∈ v.T.L Unit)
    (h : ∀ β, v.T.pw (-β) (v.bar (y.step β)) ≤ n) : (v.joinMap y).pt.1 ≤ n := by
  refine Closed.le_of_forall_rel_le (Closed.rel_ne_top_of_mem_L (v.joinMap y).pt.2 hn) fun δ hδ => ?_
  have le : (v.joinMap (y.round δ 0 hδ)).pt.1 ≤ n := by
    refine (v.nuTilde_isLUB _ (hy.finite_round hδ)).2 ?_
    rintro _ ⟨β, rfl⟩
    exact ((Closed.uniformizerPow_le_uniformizerPow_iff _ (v.pure _).1 (v.pure _).1).2 (v.bar.mono (Fil.round_step_le y hδ β))).trans (h β)
  have h₁ : v.T.rel (v.joinMap y).pt.1 n ≤ v.T.rel (v.joinMap y).pt.1 (v.joinMap (y.round δ 0 hδ)).pt.1 :=
    (v.T.rel_triangle _ _ n).trans (by rw [v.T.rel_of_le le, add_zero])
  have h₂ := v.lipschitz_nuTilde.dist_le_mul y (y.round δ 0 hδ)
  have h₃ := Fil.dist_round (θ := 0) hδ y
  rw [v.mass_one, Real.sqrt_one, mul_one] at h₃
  rw [NNReal.coe_one, one_mul] at h₂
  exact (ENNReal.toReal_mono (Closed.rel_ne_top_of_mem_L (v.joinMap y).pt.2 (v.joinMap _).pt.2) h₁).trans
    ((Closed.rel_le_dist _ _).trans (h₂.trans h₃))

theorem abs_b_sub_left_le (y y' : Fil 𝔏) {n} (h0 : v.vol n = 0) :
    |v.b y n - v.b y' n| ≤ 2 * dist y y' * dist n Chain.o := by
  have h := (v.nu_ray_laws y y').2.2.2.2 n Chain.o h0 v.vol_o
  rw [v.b_o, v.b_o, sub_self, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Fil.dist_centered_le_two_mul v.mass_one y y') dist_nonneg)

theorem abs_b_sub_right_le (y : Fil 𝔏) {n n'} (h0 : v.vol n = 0) (h0' : v.vol n' = 0) :
    |v.b y n - v.b y n'| ≤ 2 * nrm y * dist n n' := by
  have zero : ∀ n, v.b 0 n = 0 := fun n => by simpa using v.b_smul 0 0 0 n
  have h := (v.nu_ray_laws y 0).2.2.2.2 n n' h0 h0'
  rw [zero, zero, sub_zero, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Fil.dist_centered_le_two_mul v.mass_one y 0) dist_nonneg)

theorem bSub_bar_bot (n : v.T.toNormSys.X) : v.T.bSub (v.bar ⊥) n.pt.1 = 0 := by
  rw [v.bar_bot, Closed.bSub_bot n.pt.2]

theorem bSub_bar_top {n : v.T.toNormSys.X} (h0 : v.vol n = 0) : v.T.bSub (v.bar ⊤) n.pt.1 = 0 := by
  have := Closed.bSub_top (ι := Unit) n.pt.2
  rw [Closed.pow_unit] at this
  rw [v.bar_top, this]
  exact mul_eq_zero_of_right _ h0

theorem abs_bSub_bar_sub_le {n : v.T.toNormSys.X} (hb : v.T.Bounded n.pt.1 φ) {S S' : 𝔏} (h : S ≤ S') :
    |v.T.bSub (v.bar S') n.pt.1 - v.T.bSub (v.bar S) n.pt.1| ≤ φ * (val S' - val S) := by
  rw [← v.rk_bar, ← v.rk_bar]
  exact Closed.abs_bSub_sub_le (v.pure S) (v.pure S') (v.bar.mono h) n.pt.2 hb

theorem abs_b_sub_sum_le (hy : y.Within R) (hδ : 0 < δ) (hφ : 0 ≤ φ) {n : v.T.toNormSys.X} (h0 : v.vol n = 0)
    (hb : v.T.Bounded n.pt.1 φ) {C : ℤ → 𝔏} (low : ∀ i : ℤ, y.step ((i + 1 : ℤ) * δ) ≤ C i)
    (high : ∀ i : ℤ, C i ≤ y.step (i * δ)) {K : ℕ} (hK : R + δ ≤ K * δ) :
    |v.b y n - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.bSub (v.bar (C i)) n.pt.1| ≤
      δ * (2 * dist n Chain.o + φ) := by
  have h₁ := v.abs_b_sub_left_le y (y.round δ 0 hδ) h0
  have h₂ := Fil.dist_round (θ := 0) hδ y
  rw [v.mass_one, Real.sqrt_one, mul_one] at h₂
  rw [v.b_eq_integral _ (hy.finite_round hδ) n h0, hy.integral_round hδ (fun S => v.T.bSub (v.bar S) n.pt.1)
    (v.bSub_bar_bot n) (v.bSub_bar_top h0) hK] at h₁
  have h₃ : |∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.bSub (v.bar (y.step (i * δ))) n.pt.1 -
      ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.bSub (v.bar (C i)) n.pt.1| ≤ φ := by
    have tel := sum_Ioc_int_sub (fun i => val (y.step (i * δ))) (-K) (2 * K)
    rw [show -(K : ℤ) + (2 * K : ℕ) = K by push_cast; ring] at tel
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, φ * (val (y.step (i * δ)) - val (y.step ((i + 1 : ℤ) * δ))) :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ =>
            (v.abs_bSub_bar_sub_le hb (high i)).trans <|
              mul_le_mul_of_nonneg_left (sub_le_sub_left (ValLat.val_mono (low i)) _) hφ
      _ ≤ φ := by
          rw [← Finset.mul_sum, tel]
          refine mul_le_of_le_one_right hφ ?_
          linarith [RkLat.val_le_mass (y.step ((-K + 1 : ℤ) * δ)), RkLat.val_nonneg (y.step ((K + 1 : ℤ) * δ)),
            v.mass_one]
  have h₄ := mul_le_mul_of_nonneg_left h₃ hδ.le
  rw [← abs_of_pos hδ, ← abs_mul, abs_of_pos hδ, mul_sub] at h₄
  have h₅ := mul_le_mul_of_nonneg_right h₂ (dist_nonneg (x := n) (y := Chain.o))
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₄).trans ?_)
  linarith
end Place

end AbcFoundations
