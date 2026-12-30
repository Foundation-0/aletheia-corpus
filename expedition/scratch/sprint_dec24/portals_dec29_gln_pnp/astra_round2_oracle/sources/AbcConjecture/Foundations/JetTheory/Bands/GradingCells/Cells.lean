module

public import AbcConjecture.Foundations.JetTheory.Bands.GradingCells.Pieces
public import AbcConjecture.Foundations.Preliminaries.Filtrations.RiemannSums

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
open HarderNarasimhan
variable {K : Type} [Field K] {M N : FiniteLengthSystem.{0} K}

structure IsCellular (n n' : M.F) (κ : ℝ≥0) (θ : ℝ) (R : ℕ) (c : HarderNarasimhan.Cells M) : Prop where
  opp : Fil.Opp n n'
  range : c.R = R
  z : c.z = intPart R ((κ • n).addConst θ)
  keepsSub : ∀ S, Fil.KeepsSub n n' S → Fil.KeepsSub c.z c.z' S

theorem exists_isCellular {n n' : M.F} (h : Fil.Opp n n') {κ : ℝ≥0} (hκ : κ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c, IsCellular n n' κ θ R c := by
  obtain ⟨c, h₁, h₂, h₃⟩ := exists_cells h (inv_ne_zero hκ) θ R
  exact ⟨c, h, h₁, by rwa [inv_inv] at h₂, h₃⟩

theorem isCellular_cells (p : ℕ) [Fact p.Prime] {n n' : M.F} (h : Fil.Opp n n') (j : ℕ) (θ : ℝ) (ϱ : ℕ) :
    IsCellular n n' ((p : ℝ≥0) ^ j) θ (ϱ * p ^ j) (cell₃ p h j θ ϱ) := by
  obtain ⟨h₁, h₂, h₃⟩ := (exists_cells h (mesh_ne p j) θ (ϱ * p ^ j)).choose_spec
  exact ⟨h, h₁, h₂.trans (by rw [inv_inv]), h₃⟩

theorem mapVal_intPart (f : M.Sub Unit →o N.Sub Unit) (hv ht) (R : ℕ) (κ : ℝ≥0) (θ : ℝ) (n : M.F) :
    Fil.mapVal f hv ht (intPart R ((κ • n).addConst θ)) = intPart R ((κ • Fil.mapVal f hv ht n).addConst θ) := by
  rw [← Fil.mapVal_smul]
  exact congrArg (Fil.round 1 0 one_pos) (Fil.mapVal_clip_comm f hv ht R ((κ • n).addConst θ))

namespace IsCellular
variable {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : HarderNarasimhan.Cells M} (h : IsCellular n n' κ θ R c)
include h
theorem keeps {x} (hx : Fil.Keeps n n' x) : Fil.Keeps c.z c.z' x := fun a => h.keepsSub _ (hx a)

theorem kept : Fil.Keeps n n' c.z ∧ Fil.Keeps n n' c.z' :=
  h.opp.keeps_swap c.opp (h.keeps h.opp.keeps_left) (h.keeps h.opp.keeps_right)

theorem kept_of_keeps {u u'} (hu : Fil.Opp u u') (h₁ : Fil.Keeps u u' n) (h₂ : Fil.Keeps u u' n') :
    Fil.Keeps u u' c.z ∧ Fil.Keeps u u' c.z' :=
  have := h.opp.keeps_swap hu h₁ h₂
  hu.keeps_swap c.opp (h.keeps this.1) (h.keeps this.2)

theorem eq_z' {y} (hy : Fil.Opp c.z y) (hk : Fil.Keeps n n' y) : c.z' = y := (c.opp.eq_of_keeps hy (h.keeps hk)).symm

theorem step_cases (hκ : κ ≠ 0) (a : ℝ) : c.z.step a = ⊤ ∨ c.z.step a = ⊥ ∨ ∃ b, c.z.step a = n.step b := by
  rw [h.z, intPart, Fil.round_step, Fil.step_clip_eq_ite]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, Fil.smul_step hκ _ _⟩), .inr (.inl rfl)]

theorem dist_le (hM : M.mass = 1) (hκ : κ ≠ 0) (hθ : |θ| ≤ 1) {ϱ : ℝ≥0} (hR : (R : ℝ≥0) = κ * ϱ) :
    dist (κ⁻¹ • c.z) n ≤ dist n (n.clip ϱ) + 2 / κ ∧ dist (κ⁻¹ • c.z') n' ≤ dist n (n.clip ϱ) + 2 / κ := by
  have hM' : mass (M.Sub Unit) = 1 := hM
  have e : dist (κ⁻¹ • c.z') n' = dist (κ⁻¹ • c.z) n := by
    refine Fil.Opp.dist_eq (opp_smul c.opp _) h.opp ((h.opp.keeps_iff _).2 ?_) fun a => ?_
    · exact Par.smul ((h.opp.keeps_iff _).1 h.kept.2) _
    · exact (h.keeps h.opp.keeps_left a).smul _
  rw [e, and_self]
  have h₁ : dist c.z (((κ • n).addConst θ).clip R) ≤ 1 := by
    simpa only [h.z, intPart, hM', Real.sqrt_one, mul_one, dist_comm] using
      Fil.dist_round (θ := 0) one_pos (((κ • n).addConst θ).clip R)
  have h₂ : dist (((κ • n).addConst θ).clip R) ((κ • n).clip R) ≤ 1 := by
    refine ((Fil.lipschitzWith_one_clip _).dist_le_mul _ _).trans ?_
    rwa [Fil.dist_addConst_self hM', NNReal.coe_one, one_mul]
  have h₃ : dist ((κ • n).clip R) (κ • n) = κ * dist n (n.clip ϱ) := by
    rw [hR, Fil.smul_clip hκ, HCone.dist_smul, dist_comm]
  have h₄ := dist_triangle4 c.z (((κ • n).addConst θ).clip R) ((κ • n).clip R) (κ • n)
  have hκ' : (0 : ℝ) < κ := by positivity
  calc dist (κ⁻¹ • c.z) n = dist (κ⁻¹ • c.z) (κ⁻¹ • κ • n) := by rw [← mul_smul, inv_mul_cancel₀ hκ, one_smul]
    _ = dist c.z (κ • n) / κ := by rw [HCone.dist_smul, NNReal.coe_inv, inv_mul_eq_div]
    _ ≤ (κ * dist n (n.clip ϱ) + 2) / κ := by gcongr; linarith
    _ = _ := by field_simp
end IsCellular

section Mix
variable (e : HarderNarasimhan.Cells M) {x : ℤ → M.F} {R : ℕ}

private theorem exists_glue (hx : ∀ m, IsIntegerLabel (x m) R) : ∃ y : M.F, IsIntegerLabel y R ∧ Fil.Keeps e.z e.z' y ∧
    ∀ m t, y.step t ⊓ piece e m = (x m).step t ⊓ piece e m := by
  have int : ∀ a : ℝ, ((rng e).sup fun m => (x m).step a ⊓ piece e m) =
      (rng e).sup fun m => (x m).step (⌈a⌉ : ℤ) ⊓ piece e m := fun a => by simp only [← (hx _).1 a]
  have low : ((rng e).sup fun m => (x m).step (-R) ⊓ piece e m) = ⊤ := by
    simp only [(hx _).2.1, top_inf_eq]
    exact sup_piece e
  have high : ((rng e).sup fun m => (x m).step (R + 1) ⊓ piece e m) = ⊥ := by simp [(hx _).2.2]
  have fil : IsFil fun a : ℝ => (rng e).sup fun m => (x m).step a ⊓ piece e m := by
    refine .of_bounded (fun a b h => Finset.sup_mono_fun fun m _ => inf_le_inf_right _ ((x m).anti h))
      (fun a => ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => ?_⟩) ⟨-R, low⟩ ⟨R + 1, high⟩
    have : ⌈s⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by linarith [hs.1], hs.2.trans (Int.le_ceil a)⟩
    rw [int s, int a, this]
  refine ⟨fil.fil, ⟨int, low, high⟩, fun a => ?_, fun m t => ?_⟩
  · rw [IsFil.fil_step]
    exact keepsSub_sup _ fun m => inf_le_right
  rw [IsFil.fil_step, sup_inf_piece _ fun m => inf_le_right]
  split_ifs with hm
  · rfl
  · rw [piece_eq_bot hm, inf_bot_eq]

theorem exists_isMix (cs : ℤ → HarderNarasimhan.Cells M) (hR : ∀ m, (cs m).R ≤ R)
    (hk : ∀ m, Fil.Keeps e.z e.z' (cs m).z ∧ Fil.Keeps e.z e.z' (cs m).z') : ∃ c, IsMix e c cs := by
  obtain ⟨y, int, ky, hy⟩ := exists_glue e fun m => (cs m).int.mono (hR m)
  obtain ⟨y', -, ky', hy'⟩ := exists_glue e fun m => (cs m).int'.mono (hR m)
  refine ⟨⟨y, y', R, Fil.opp_of_inf_step (fun a b hab => ?_) ?_, int⟩, ⟨ky, ky'⟩, fun m t => ⟨hy m t, hy' m t⟩⟩
  · refine eq_of_inf_piece (e.opp.keepsSub_sup_inf (ky a) (ky' b)).2 (Fil.keepsSub_bot _ _) fun m _ => ?_
    rw [inf_inf_distrib_right, hy, hy', ← inf_inf_distrib_right, (cs m).opp.inf_step hab]
  · have mean : ∀ {u : M.F}, Fil.Keeps e.z e.z' u → u.mean = ∑ m ∈ rng e, ip (Fil.ind (piece e m)) u := fun hu => by
      simpa [Fil.ind_top, Fil.inner_const_left] using inner_indicator_eq_sum_piece e.opp.keepsSub_top hu
    rw [mean ky, mean ky', ← Finset.sum_add_distrib]
    refine (Finset.sum_eq_zero fun m _ => ?_).ge
    have swap := (cs m).opp.keeps_swap e.opp (hk m).1 (hk m).2
    rw [inner_indicator_congr (hy m), inner_indicator_congr (hy' m)]
    exact keepsSub_piece (cs m).opp swap.1 swap.2 m
end Mix

def shiftCells (c : HarderNarasimhan.Cells M) (k : ℤ) : HarderNarasimhan.Cells M :=
  ⟨c.z.addConst k, c.z'.addConst (-k), c.R + k.natAbs, c.opp.addConst k, c.int.addConst k⟩

theorem keeps_shiftCells {c : HarderNarasimhan.Cells M} {n n' : M.F} (h : Fil.Keeps n n' c.z ∧ Fil.Keeps n n' c.z') (k : ℤ) :
    Fil.Keeps n n' (shiftCells c k).z ∧ Fil.Keeps n n' (shiftCells c k).z' :=
  ⟨fun _ => h.1 _, fun _ => h.2 _⟩

end AbcFoundations.JetTheory
