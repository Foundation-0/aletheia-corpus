module

public import AbcConjecture.Foundations.Places.FiberBounds.SectionHeight
public import AbcConjecture.Foundations.Places.FiberBounds.Contact.SingleDegreeLattices
import AbcConjecture.Foundations.Places.PureIndexFunction.Index
import AbcConjecture.Foundations.Preliminaries.Filtrations.LayerCake
import AbcConjecture.Foundations.Preliminaries.Filtrations.AntitoneFamilies
import AbcConjecture.Foundations.Preliminaries.Filtrations.StepIntegrals

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Contact
open PP PP.Sub Closed HarderNarasimhan Arith HCone

section Place
variable {𝔏 : Type} [RkLat 𝔏] (v : Place 𝔏) {z : Fil 𝔏}

theorem step_le_smul_step (z : Fil 𝔏) (q : ℝ≥0) (a : ℝ) : z.step a ≤ (q • z).step (q * a) := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [HCone.zero_smul', NNReal.coe_zero, zero_mul, Fil.zero_step, ite_eq_left le_rfl]
    exact le_top
  · rw [Fil.smul_step hq, mul_div_cancel_left₀ a (NNReal.coe_ne_zero.2 hq)]

theorem piPow_bar_step_le (hz : (Set.range z.step).Finite) (q : ℝ≥0) (R i : ℝ) :
    v.T.pw (i * q) (v.bar (z.step (R - i))) ≤ v.T.pw (R * q) (v.joinMap (q • z)).pt.1 := by
  have mem : ∀ S, v.bar S ∈ v.T.C Unit := fun S => (v.pure S).1
  have h := (v.nuTilde_isLUB _ (Fil.finite_smul hz q)).1 ⟨q * (R - i), rfl⟩
  rw [show i * q = R * q + -(q * (R - i)) by ring, uniformizerPow_add _ _ (mem _),
    uniformizerPow_le_uniformizerPow_iff _ (v.T.power_mem_aux _ _ (mem _)) (v.T.L_le _ (v.joinMap (q • z)).pt.2)]
  exact ((uniformizerPow_le_uniformizerPow_iff _ (mem _) (mem _)).2 (v.bar.mono (step_le_smul_step z q _))).trans h

theorem le_bSub_nu {S : v.T.Sub Unit} (hS : v.T.Pure S) (z : Fil 𝔏) (q : ℝ≥0) (R : ℝ) :
    (R - z.mean) * q * v.T.rk S - (v.T.rel S (v.T.pw (R * q) (v.joinMap (q • z)).pt.1)).toReal ≤
      v.T.bSub S (v.nu (q • z)).pt.1 := by
  have hL := (v.joinMap (q • z)).pt.2
  have h𝔫 := uniformizerPow_mem_L (R * q) hL
  have h := idx_le_bSub hS h𝔫 (φ := 0) (X := S ⊓ v.T.pw (R * q) (v.joinMap (q • z)).pt.1)
    (inf_le_right.trans_eq (Closed.pow_unit _).symm) (by rw [neg_zero, uniformizerPow_zero hS.1]; exact inf_le_left)
    (by rw [v.T.rel_inf]; exact BSub.rel_ne_top hS.1 h𝔫)
  rw [BSub.idx_of_le inf_le_left, v.T.rel_inf] at h
  rw [v.nu_pt, Fil.mean_smul, show q * z.mean = -((R - z.mean) * q) + R * q by ring, uniformizerPow_add _ _ (v.T.L_le _ hL),
    bSub_uniformizerPow hS h𝔫]
  linarith
end Place

variable {A : Arith} (d : Degree A) {k : ℕ} (E : IntegerNodeData A k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}

theorem trunc_Gam_le (e n : ℕ) : img (trunc ℤ n e) (E.Gam e) ≤ (E.labelWordSubbundle e).jet 1 n := by
  refine le_iSup_of_le e ?_
  rw [formMat_one, comap_one, img, cast_trunc]
  exact map_mono _ (E.Gam_le_hFam le_rfl)

theorem length_ev_Gamma (h : E.Off (u, 1)) (e : ℕ) : FiniteLengthSystem.lg (img (ev u e) (E.Gam e)) = E.rho e := by
  rw [img, cast_ev]
  exact E.length_eval_sections h e

include d in
theorem le_bAt_ev (h₀ : E.Off (0, 1)) (hu : u ≠ 0) (hoff : E.Off (u, 1)) (fin : A.Fin' z) (hz : IsIntegerLabel z R)
    (e : ℕ) : padicValInt ℓ u * ((E.labelWordSubbundle e).conInt 1 z R - z.mean * E.rho e) -
      2 * R * A.tauAt ℓ (ev 0 e) (E.Gam e) ≤
      A.bAt ℓ (img (ev u e) (E.Gam e)) ((A.pl ℓ).nu ((padicValInt ℓ u : ℝ≥0) • z)) := by
  have det : (1 : Matrix (Fin 2) (Fin 2) ℚ).det ≠ 0 := by simp
  have key := rel_fibre_le ℓ hu (n := 2 * R) (U := fun i => z.step (R - i))
    (fun i j h => z.anti (sub_le_sub_left (Nat.cast_le.2 h) _))
    (by rw [← hz.2.1]; congr 1; push_cast; ring)
    (𝔫 := (A.pl ℓ).T.pw (R * (padicValInt ℓ u : ℝ≥0)) ((A.pl ℓ).joinMap ((padicValInt ℓ u : ℝ≥0) • z)).pt.1)
    (fun i => by rw [A.bar_unit]; exact piPow_bar_step_le (A.pl ℓ) fin.1 (padicValInt ℓ u) R i)
    (Γ := E.Gam e) (by rw [length_ev_Gamma E hoff, length_ev_Gamma E (by exact_mod_cast h₀)]) (trunc_Gam_le E e _)
    (by rw [img, cast_shift]; exact (E.labelWordSubbundle e).jet_mul det _ _)
  have finτ := tauAtE_ne_top ℓ (d.summable (ev 0 e) _ (word_Gam E.toData E.fin e))
  have pos : ∀ {n : ℕ} (S : A.M.Sub (Fin n)), 0 ≤ padicValInt ℓ u * FiniteLengthSystem.lg S := fun S =>
    mul_nonneg (Nat.cast_nonneg _) (FiniteLengthSystem.length_nonneg₃ S)
  have finR := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2 * R)) finτ,
    ENNReal.ofReal_ne_top (r := padicValInt ℓ u * FiniteLengthSystem.lg ((E.labelWordSubbundle e).jet 1 (2 * R)))⟩
  have key' := ENNReal.toReal_mono finR key
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top finR (le_self_add.trans key)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.add_ne_top.1 finR).1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (pos _),
    ENNReal.toReal_ofReal (pos _), ENNReal.toReal_mul, ENNReal.toReal_natCast, ← tauAt_eq, Subbundle₂.length_jet _ det,
    E.labelWordSubbundle_rk] at key'
  have low := le_bSub_nu (A.pl ℓ) (A.bar_pure ℓ (img (ev u e) (E.Gam e))).1 z (padicValInt ℓ u) R
  rw [(A.bar_pure ℓ _).2, length_ev_Gamma E hoff] at low
  rw [Subbundle₂.conInt, filtrationLattice, E.labelWordSubbundle_rk, bAt]
  push_cast at key' low
  linarith

theorem sum_idx (f : ℕ → ℝ) : ∑ i ∈ Finset.Ioc (-(E.RR : ℤ)) E.RR, f (E.idx i) =
    ∑ e ∈ Finset.range (2 * E.RR), f (e + 1) := by
  refine Finset.sum_nbij' (fun i => (E.RR - i).toNat) (fun e => E.RR - e) ?_ ?_ ?_ ?_ fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range, Data.idx, Int.ceil_intCast] at *
  all_goals first | (intros; omega) | (congr 1; omega)

theorem sum_rho : ∑ e ∈ Finset.range (2 * E.RR), E.rho (e + 1) = E.RR + ∑ v, (E.z v).mean := by
  have large := E.length_Gamma_large 0
  have zero : FiniteLengthSystem.lg (E.Gam 0) = 0 := by rw [eq_of_isEmpty (E.Gam 0) ⊥, FiniteLengthSystem.length_bot₂]
  rw [zero_add (2 * E.RR)] at large
  refine (Finset.sum_range_sub (fun e => FiniteLengthSystem.lg (E.Gam e)) _).trans ?_
  rw [zero, large, A.mass, Finset.sum_add_distrib]
  simp [Data.RR, add_comm]

theorem conInt_labelWordSubbundle_zero (z : A.M.F) (R : ℕ) : (E.labelWordSubbundle 0).conInt 1 z R = 0 := by
  have e : E.labelWordSubbundle 0 = Subbundle₂.const ⊥ := Subbundle₂.ext (funext fun e' => (E.hFam_zero e').trans (Subbundle₂.const_bot e').symm)
  rw [e, Subbundle₂.conInt, Subbundle₂.const_jet _ (by simp), Subbundle₂.const_rk, directSumSub_bot, bot_inf_eq, FiniteLengthSystem.length_bot₂, FiniteLengthSystem.length_bot₂,
    mul_zero, sub_zero]

theorem conInt_labelWordSubbundle_top (hz : IsIntegerLabel z R) {e : ℕ} (he : 2 * E.RR < e) : (E.labelWordSubbundle e).conInt 1 z R = z.mean := by
  have top : E.labelWordSubbundle e = Subbundle₂.const ⊤ := Subbundle₂.ext (funext fun e' => (E.hFam_top he e').trans (Subbundle₂.const_top e').symm)
  rw [top, Subbundle₂.conInt, Subbundle₂.const_jet _ (by simp), Subbundle₂.const_rk, directSumSub_top, top_inf_eq, filtrationLattice, length_directSumSub,
    Fin.sum_univ_eq_sum_range fun i => FiniteLengthSystem.lg (z.step (R - i)), ← hz.mean_eq, FiniteLengthSystem.mass, add_sub_cancel_right]

theorem conInt_eq_sum (hz : IsIntegerLabel z R) : (E.h A.mass).conInt 1 z R =
    ∑ e ∈ Finset.range (2 * E.RR), (E.labelWordSubbundle (e + 1)).conInt 1 z R - E.RR * z.mean := by
  have ae : (fun a : ℝ => (E.labelWordSubbundle (E.idx a)).conInt 1 z R - if a < 0 then z.mean else 0) =ᵐ[volume]
      fun a => (E.labelWordSubbundle (E.idx a)).conInt 1 z R - if a ≤ 0 then z.mean else 0 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a (ha : a ≠ 0)
    simp only [le_iff_lt_or_eq, ha, or_false]
  have count : ∑ i ∈ Finset.Ioc (-(E.RR : ℤ)) E.RR, (if (i : ℝ) ≤ 0 then z.mean else 0) = E.RR * z.mean := by
    have : (Finset.Ioc (-(E.RR : ℤ)) E.RR).filter (fun i : ℤ => (i : ℝ) ≤ 0) = Finset.Ioc (-(E.RR : ℤ)) 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]
      omega
    rw [← Finset.sum_filter, this]
    simp
  refine (integral_congr_ae ae).trans ?_
  rw [integral_of_mesh one_pos (r := E.RR) (fun a => ?_) (fun a ha => ?_) fun a ha => ?_]
  · simp only [mul_one, one_mul]
    rw [Finset.sum_sub_distrib, count, sum_idx E fun e => (E.labelWordSubbundle e).conInt 1 z R]
  · simp only [div_one, one_mul, Data.idx, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_nonpos]
  · have : ⌈a⌉ ≤ -(E.RR : ℤ) := Int.ceil_le.2 (by simpa using ha)
    rw [conInt_labelWordSubbundle_top E hz (by rw [Data.idx]; omega), ite_eq_left (ha.trans (by simp)), sub_self]
  · have : (E.RR : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [show E.idx a = 0 by rw [Data.idx]; omega, conInt_labelWordSubbundle_zero,
      ite_eq_right (not_le.2 (lt_of_le_of_lt (by positivity) ha)), sub_self]

include d in
theorem le_b_fib (h₀ : E.Off (0, 1)) (hu : u ≠ 0) (hoff : E.Off (u, 1)) (fin : A.Fin' z) (hz : IsIntegerLabel z R) :
    padicValInt ℓ u * ((E.h A.mass).conInt 1 z R - z.mean * ∑ v, (E.z v).mean) -
      2 * R * ∑ e ∈ Finset.range (2 * E.RR), A.tauAt ℓ (ev 0 (e + 1)) (E.Gam (e + 1)) ≤
      (A.pl ℓ).b (E.fib (u, 1)) ((A.pl ℓ).nu ((padicValInt ℓ u : ℝ≥0) • z)) := by
  have lab := E.intLab_fib hoff.1
  rw [E.hnCurve_fiber_of_off hoff] at lab
  have steps := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * E.RR)) =>
    le_bAt_ev d E ℓ h₀ hu hoff fin hz (e + 1)
  rw [b_eq_sum ℓ lab _ ((A.pl ℓ).nu_ray_laws _ 0).2.1]
  simp only [E.fib_step hoff, ← cast_ev]
  rw [sum_idx E fun e => A.bAt ℓ (img (ev u e) (E.Gam e)) _, conInt_eq_sum E hz]
  refine le_trans (le_of_eq ?_) steps
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_rho]
  ring

end AbcFoundations.Contact
