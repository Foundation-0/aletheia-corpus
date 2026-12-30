module

public import AbcConjecture.Foundations.JetTheory.Bands.Plane
import AbcConjecture.Foundations.JetTheory.Bands.FlatFamily.SmallFrames

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.OnObject
open HCone Hadamard

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {a₂ : Act (FinitaryGL p) N}
open Member FlatFamily

theorem eStar_two_plane {n : ℕ} (hn : n ≠ 1) (s : OnePoint (ZMod p)) :
    eStar p 2 ((reidx p shE (finitarySwap p 0 n)).1 (vecAt s)) = 0 := by
  have h₀ : (reidx p shE (finitarySwap p 0 n)).1 (e p 0) = e p 0 := reidx_e shE _ zero_notMem_range_sh
  have h₁ : (reidx p shE (finitarySwap p 0 n)).1 (e p 1) = e p (n + 1) := by
    have := reidx_up shE (finitarySwap p 0 n) (e p 0)
    simpa using this
  have h₂ : eStar p 2 (e p (n + 1)) = 0 := by
    rw [eStar_e, ite_eq_right (by omega)]
  induction s using OnePoint.rec with
  | infty => exact (congrArg _ h₁).trans h₂
  | coe s => simp [vecAt, h₀, h₁, h₂]

theorem exists_e_toForm {v : Vec p} (hv : v ≠ 0) (h : eStar p 2 v = 0) :
    ∃ j, eStar p 2 (e p j) = 0 ∧ toForm v (e p j) ≠ 0 := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hv
  refine ⟨j, ?_, ?_⟩
  · rw [eStar_e, ite_eq_right]
    rintro rfl
    exact hj h
  · rwa [toForm_comm, toForm_e]

theorem inner_indicator_F_H_eq_zero (X : Member a) {A : M.Sub Unit}
    (hA : ∀ v ψ, eStar p 2 v = 0 → FinForm p ψ → ψ v ≠ 0 → Fil.KeepsSub (X.F v) (X.H ψ) A) {v : Vec p}
    (hv : v ≠ 0) (h : eStar p 2 v = 0) : ip (Fil.ind A) (X.F v) = 0 ∧ ip (Fil.ind A) (X.H (toForm v)) = 0 := by
  obtain ⟨ψ, hψ, h₁⟩ := exists_form hv
  obtain ⟨j, hj, h₂⟩ := exists_e_toForm hv h
  exact ⟨(X.inner_indicator_eq_zero (.inr (finForm_eStar 2)) hA h hψ (h₁ ▸ one_ne_zero)).1,
    (X.inner_indicator_eq_zero (.inr (finForm_eStar 2)) hA hj (finForm_toForm hv) h₂).2⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : Member a₂} (Φ : Fib X 0)
variable {i : EquivariantHom a a₂} (hΦ : Φ.Good i) {z : M.F} (h₀ : ip (i.fil z) (X.h 0) = 0)
  (hz : ∀ v ≠ 0, eStar p 2 v = 0 → ip (i.fil z) (X.F v) = 0)
include hΦ h₀ hz
theorem pos_H {n : ℕ} (hn : n ≠ 1) : 0 ≤ ip (i.fil z) (Φ.H (e p n)) := by
  set g := reidx p shE (finitarySwap p 0 n) with hg
  have back : a₂.fil g (i.fil (a.fil g⁻¹ z)) = i.fil z := by
    rw [← i.fil_act, ← Act.fil_mul, mul_inv_cancel, Act.fil_one]
  have move : ∀ x, ip x (i.fil (a.fil g⁻¹ z)) = ip (i.fil z) (a₂.fil g x) := fun x => by
    rw [← inner_act_act a₂ g, back, coneInner_comm]
  have h := hΦ.1 (a.fil g⁻¹ z) (((opp_at X 0).keeps_iff _).2 ?_)
  · rw [move, Φ.H_g _ _ (e_ne_zero 0), finitarySwap_basis, Equiv.swap_apply_left, Finset.sum_eq_zero] at h
    · simpa using h
    · intro s _
      rw [move, X.F_g _ _ (vecAt_ne_zero s)]
      exact hz _ (by simpa using vecAt_ne_zero s) (eStar_two_plane hn s)
  · rw [coneInner_comm, move, coneInner_comm _ (X.h 0), move, sh_f_zero, sh_h_zero, h₀, hz _ (e_ne_zero 0) (by simp), add_zero]
theorem inner_planeBarycenter_nonneg : 0 ≤ ip (i.fil z) Φ.bl := by
  have hb : 0 ≤ ip Φ.b (i.fil z) := Φ.exch.le_inner_tailBarycenter <| by
    filter_upwards [eventually_ne_atTop 1] with n hn
    exact (pos_H Φ hΦ h₀ hz hn).trans_eq (coneInner_comm _ _)
  refine le_trans ?_ (coneInner_box_superadditive _ _ _)
  rwa [coneInner_smul_right, h₀, mul_zero, add_zero, coneInner_comm]

end AbcFoundations.JetTheory.OnObject
