module

public import AbcConjecture.Foundations.Places.ModelNorms.Norms
import AbcConjecture.Foundations.Places.NormalRay.NormalLaw
import AbcConjecture.Foundations.Places.NormalRay.TruncationLimits

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open Hadamard

variable {N : Type} [Alphabet N] [DecidableEq N] {Q : LeveledPartitionParty N → Prop} {f : SysFun N}

theorem Closed.chain_ell (T : Closed) (F G : T.X) (r : ℝ) :
    Chain.ell F G r = (T.rel F.pt.1 (T.pw (-r) G.pt.1)).toReal := by
  rw [Closed.toReal_rel F.pt.2 (Closed.uniformizerPow_mem_L _ G.pt.2), Chain.ell, ValLat.rel_eq_sup, T.power_eq_shift, neg_neg]
  rfl

namespace VolumeRealization
variable (R : VolumeRealization Q f) (hQ : IsLeveledPartitionClass Q) (hf : Laws Q f) (hp : PairLaw Q f) {x x' : LeveledPartitionParty N} {I : Finset N}
include hf hp

theorem rel_U_chain (hx : Q x) (hx' : Q x') (h : LeveledPartitionParty.OneChain I x x') (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.pw (-ϑ) (R.U x'))).toReal = normalExcess (LeveledPartitionParty.entropyDist I x x') ϑ := by
  rw [R.rel_U hx hx' hf]
  exact sub_eq_iff_eq_add'.2 (hp I x x' ϑ hx hx' h)

private theorem dist_eq (hx : Q x) (hx' : Q x') (h : LeveledPartitionParty.OneChain I x x') {n n' : R.T.X} (e : n.pt.1 = R.U x)
    (e' : n'.pt.1 = R.U x') :
    dist n n' = LeveledPartitionParty.entropyDist I x x' * √(4 * ∫ r in Set.Ioi (0 : ℝ), normalExcess 1 r) := by
  have comm : LeveledPartitionParty.entropyDist I x' x = LeveledPartitionParty.entropyDist I x x' := by simp only [LeveledPartitionParty.entropyDist, sub_sq_comm]
  have hd : 0 ≤ LeveledPartitionParty.entropyDist I x x' := Real.sqrt_nonneg _
  simp only [Chain.dist_def, Closed.chain_ell, e, e', R.rel_U_chain hf hp hx hx' h, R.rel_U_chain hf hp hx' hx h.symm,
    comm, ← two_mul, integral_const_mul, integral_normalExcess hd]
  rw [← Real.sqrt_sq hd, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd]
  congr 1
  ring

include hQ
theorem toReal_rel_piPow_eq_normalExcess (hx : Q x) (c φ : ℝ) :
    (R.T.rel (R.T.pw c (R.U x)) (R.T.pw φ R.T.o)).toReal = normalExcess x.norm (c - φ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have ho := R.mem _ hQ.zero
  rw [← hI.entropyDist_zero, ← R.rel_U_chain hf hp hx hQ.zero hI.oneChain_zero,
    ← Closed.rel_uniformizerPow_eq_rel c (R.mem x hx) (R.T.power_mem_aux _ _ ho), ← Closed.uniformizerPow_add _ _ ho, R.U_zero, neg_sub, add_sub_cancel]

private theorem eq_geo (hx : Q x) {ξ ξ' : ℝ} (h₀ : 0 < ξ') (le : ξ' ≤ ξ) {n n' : R.T.X}
    (e : n.pt.1 = R.U (x.scale ξ)) (e' : n'.pt.1 = R.U (x.scale ξ')) : n' = geo Chain.o n (ξ' / ξ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have hξ := h₀.trans_le le
  have eo : (Chain.o : R.T.X).pt.1 = R.U LeveledPartitionParty.zero := (PP.Sub.pow_unit _).trans R.U_zero.symm
  have base : ∀ {η : ℝ} (_ : 0 < η) {m : R.T.X} (_ : m.pt.1 = R.U (x.scale η)),
      dist Chain.o m = η * x.norm * √(4 * ∫ r in Set.Ioi (0 : ℝ), normalExcess 1 r) := fun hη _ em => by
    rw [dist_comm, R.dist_eq hf hp (hQ.scale hx hη) hQ.zero (hI.scale hη).oneChain_zero em eo,
      (hI.scale hη).entropyDist_zero, (hQ.plus hx).norm_scale hη]
  refine geo_unique ⟨by positivity, (div_le_one hξ).2 le⟩ (le_of_eq ?_) (le_of_eq ?_)
  · rw [base h₀ e', base hξ e]
    field_simp
  · rw [R.dist_eq hf hp (hQ.scale hx h₀) (hQ.scale hx hξ) (hI.oneChain_scale h₀ hξ) e' e, hI.entropyDist_scale h₀ hξ,
      base hξ e, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 le)]
    field_simp

theorem o_inf_piPow_scale_le (hx : Q x) {ξ ξ' : ℝ} (h₀ : 0 < ξ') (le : ξ' ≤ ξ) (β : ℝ) :
    R.T.o ⊓ R.T.pw (ξ * β) (R.U (x.scale ξ)) ≤ R.T.pw (ξ' * β) (R.U (x.scale ξ')) := by
  have hξ := h₀.trans_le le
  have pt := fun {η} (hη : 0 < η) => R.exists_pt' hQ hf (fun I x x' ϑ a b c => (hp I x x' ϑ a b c).le) (hQ.scale hx hη)
  obtain ⟨n, e, -⟩ := pt hξ
  obtain ⟨n', e', -⟩ := pt h₀
  have term := (Chain.isLUB_geo Chain.o n (τ := ξ' / ξ) ⟨by positivity, (div_le_one hξ).2 le⟩).1 ⟨ξ * β, rfl⟩
  rw [← R.eq_geo hQ hf hp hx h₀ le e e'] at term
  have shifted := (ShiftLat.shift (-(ξ' * β))).monotone term
  rw [OrderIso.map_inf, ← ShiftLat.shift_add, ← ShiftLat.shift_add,
    show -(ξ' * β) + ξ' / ξ * (ξ * β) = 0 by field_simp; ring,
    show -(ξ' * β) + -(1 - ξ' / ξ) * (ξ * β) = -(ξ * β) by field_simp; ring, ShiftLat.shift_zero] at shifted
  rw [← e, ← e', R.T.power_eq_shift, R.T.power_eq_shift, ← PP.Sub.pow_unit R.T.o]
  exact shifted

theorem ell_o_inf_piPow (hx : Q x) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.ell (R.T.o ⊓ R.T.pw c (R.U x)) φ = normalExcess x.norm (c - φ) - normalExcess x.norm c := by
  have e := Closed.ell_o_inf (R.T.power_mem_aux c _ (R.mem x hx)) hφ
  have e₀ := R.toReal_rel_piPow_eq_normalExcess hQ hf hp hx c 0
  rw [Closed.uniformizerPow_zero (R.U_zero ▸ R.mem _ hQ.zero), sub_zero] at e₀
  rwa [PP.Sub.pow_unit, R.toReal_rel_piPow_eq_normalExcess hQ hf hp hx, e₀] at e
end VolumeRealization

end AbcFoundations
