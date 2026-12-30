module

public import AbcConjecture.Foundations.HarderNarasimhan.SectionLaws
import AbcConjecture.Foundations.HarderNarasimhan.SaturatedFamilies.LagrangeBound
public import AbcConjecture.Foundations.Preliminaries.HarderNarasimhan.OperatorMatrices
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.InjectiveImageLength

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
namespace LevelIncrements
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {k : ℕ} (D : Data M k)

theorem idx_sub (j : ℕ) : D.idx (D.RR - j) = j + 1 := by
  rw [Data.idx, Int.ceil_sub_natCast, Int.ceil_natCast]
  omega

theorem row_ne_zero (v : Fin k) : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h => D.det v (by
  rw [Prod.mk_eq_zero] at h
  rw [Matrix.det_fin_two, h.1, h.2, zero_mul, zero_mul, sub_zero])

theorem monomial_mem_Gam (j : Fin k → ℕ) {w : M.W} (hw : ∀ v, (fun _ => w) ∈ ((D.z v).step (D.R v - j v)).1) :
    FrobeniusContact.vec (1 + ∑ v, j v) (∏ v, rowLinearForm (D.g v) 0 ^ j v) w ∈ (D.Gam (1 + ∑ v, j v)).1 := by
  refine FiniteLengthSystem.mem_iInf_of_finite.2 fun v => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
  refine FrobeniusContact.vec_mem_flag (D.det v) (fun r => (D.z v).step (D.R v - r))
    (fun r hr => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 hr) _) (hw v)) (FrobeniusContact.low_of_lt ?_)
  have h₁ := (natDegree_prod_le _ _).trans
    (Finset.sum_le_sum fun u (_ : u ∈ Finset.univ.erase v) => FrobeniusContact.natDegree_linearPoly_pow_le (D.g u) 0 (j u))
  have h₂ := Finset.add_sum_erase _ j (Finset.mem_univ v)
  omega

variable [Infinite K]

theorem exists_off : ∃ p, D.Off p := by
  obtain ⟨s, hs⟩ := (eventually_all.2 fun v => SaturatedFamilies.eventually_lin_ne_zero (row_ne_zero D v)).exists
  exact ⟨pt s, pt_ne_zero s, hs⟩

theorem labelWordSubbundle_zero : D.labelWordSubbundle 0 = Subbundle₂.const ⊥ := Subbundle₂.ext (funext fun e => (D.hFam_zero e).trans (Subbundle₂.const_bot e).symm)
theorem labelWordSubbundle_top {e : ℕ} (he : 2 * D.RR < e) : D.labelWordSubbundle e = Subbundle₂.const ⊤ :=
  Subbundle₂.ext (funext fun e' => (D.hFam_top he e').trans (Subbundle₂.const_top e').symm)
theorem labelWordSubbundle_mono {e e' : ℕ} (h : e ≤ e') : D.labelWordSubbundle e ≤ D.labelWordSubbundle e' := D.hFam_mono h

theorem length_inf_Gamma_succ (𝔟 : Subbundle₂ M) (e : ℕ) : FiniteLengthSystem.lg (M := M) (𝔟.b (e + 1) ⊓ D.Gam (e + 1)) ≤
    FiniteLengthSystem.lg (M := M) (𝔟.b e ⊓ D.Gam e) + (𝔟.inf (D.labelWordSubbundle (e + 1))).rk := by
  obtain ⟨s, hs⟩ := exists_off D
  have hs' : D.Off (-s.1, -s.2) := ⟨fun h => hs.1 (neg_eq_zero.1 h), fun v h => hs.2 v (by
    simp only [Data.lin] at h ⊢
    linear_combination -h)⟩
  rw [SaturatedFamilies.length_eq_eval_add hs.1, PP.Sub.comap_inf, 𝔟.sat _ _ e (SaturatedFamilies.lin_ne_zero hs.1), D.Gam_comap hs', add_comm,
    ← Subbundle₂.length_fiber_eq_rank _ hs.1]
  refine add_le_add le_rfl (FiniteLengthSystem.length_strictMono.monotone
    (le_iSup_of_le (α := M.Sub Unit) (e + 1) (PP.Sub.map_mono _ ?_)))
  exact inf_le_inf_left _ (D.Gam_le_hFam le_rfl)

theorem length_inf_Gamma_le (𝔟 : Subbundle₂ M) {p : K × K} (hp : p ≠ 0) (e : ℕ) : FiniteLengthSystem.lg (M := M) (𝔟.b e ⊓ D.Gam e) ≤
    ∑ j ∈ Finset.range e, FiniteLengthSystem.lg (M := M) (𝔟.fib p ⊓ (D.labelWordSubbundle (j + 1)).fib p) := by
  induction e with
  | zero => simp [SaturatedFamilies.length_fin_zero]
  | succ e ih =>
    rw [Finset.sum_range_succ]
    exact (length_inf_Gamma_succ D 𝔟 e).trans (add_le_add ih (Subbundle₂.rk_inf_le _ _ hp))

theorem iInf_step_le_fib (j : Fin k → ℕ) (p : K × K) :
    ⨅ v, (D.z v).step (D.R v - j v) ≤ (D.labelWordSubbundle (1 + ∑ v, j v)).fib p := by
  intro x hx
  have sat := BundleJets.SatBy.prod (a := D.hFam (1 + ∑ v, j v)) Finset.univ fun v =>
    (BundleJets.SatBy.lin (D.hFam_sat _) (row_ne_zero D v)).pow (j v)
  have mem : (fun _ => x ()) ∈ (D.hFam (1 + ∑ v, j v) 1).1 := by
    rw [← sat.comap_eq 1 _ rfl, PP.Sub.mem_comap]
    convert D.Gam_le_hFam le_rfl (monomial_mem_Gam D j (w := x ()) (FiniteLengthSystem.mem_iInf_of_finite.1 hx)) using 1
    funext r
    simp [act_apply, mulBy, FrobeniusContact.vec, rowLinearForm]
  refine le_iSup (α := M.Sub Unit) (fun e => ((D.labelWordSubbundle (1 + ∑ v, j v)).b e).map (evRow p e)) 1 ⟨_, mem, ?_⟩
  funext u
  simp [act_apply, evRow]

theorem iInf_step_le (a : Fin k → ℝ) (p : K × K) : ⨅ v, (D.z v).step (a v) ≤ (D.hn.fib p).step (∑ v, a v) := by
  by_cases h : ∀ v, ⌈a v⌉ ≤ D.R v
  · choose j hj using fun v => Int.le.dest (h v)
    have lev : ∀ v, (D.R v - j v : ℝ) = ⌈a v⌉ := fun v => by exact_mod_cast sub_eq_of_eq_add (hj v).symm
    have le : ∑ v, a v ≤ D.RR - (∑ v, j v : ℕ) := by
      rw [Data.RR, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun v _ => lev v ▸ Int.le_ceil _
    refine le_trans ?_ ((D.hn.fib p).anti le)
    change _ ≤ (D.labelWordSubbundle (D.idx _)).fib p
    rw [idx_sub, add_comm]
    exact (iInf_mono fun v => by rw [lev, ← (D.int v).1]).trans (iInf_step_le_fib D j p)
  · obtain ⟨v, hv⟩ := not_forall.1 h
    have le : (D.R v + 1 : ℝ) ≤ ⌈a v⌉ := by exact_mod_cast Int.add_one_le_iff.2 (not_le.1 hv)
    refine (iInf_le _ v).trans (le_trans ?_ bot_le)
    rw [(D.int v).1]
    exact ((D.z v).anti le).trans (D.int v).2.2.le

end LevelIncrements
end HarderNarasimhan
end AbcFoundations
