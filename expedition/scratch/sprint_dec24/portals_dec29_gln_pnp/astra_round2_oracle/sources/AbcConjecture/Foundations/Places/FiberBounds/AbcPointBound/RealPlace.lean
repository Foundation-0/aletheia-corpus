module

public import AbcConjecture.Foundations.Places.VolumeMonotonicity
public import AbcConjecture.Foundations.Places.FiberBounds.AbcPointBound.Nodes
public import AbcConjecture.Foundations.Places.FiberBounds.AbcPointBound.Sums
import AbcConjecture.Foundations.Places.VolumeMonotonicity.Basic
import AbcConjecture.Foundations.Places.DegreeExistence.Preparation.Elements
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthSum

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations
namespace AbcPoint
open Arith PP.Sub Matrix
variable {A : Arith} (d : Degree A) {ι ι' κ J : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype J]
  [DecidableEq J]

omit [Fintype ι] [Fintype κ] [Fintype J] in
theorem intCastMatrix_blockDiagonal (t : J → Matrix κ ι ℤ) :
    intCastMatrix₂ ℚ (blockDiagonal t) = blockDiagonal fun j => intCastMatrix₂ ℚ (t j) := blockDiagonal_map t _ Int.cast_zero

theorem vol_pi {S : J → A.M.Sub ι} (hS : ∀ j, A.Word (S j)) (t : J → Matrix κ ι ℤ) :
    d.vol (PP.Sub.pi S) (blockDiagonal t) = ∑ j, d.vol (S j) (t j) := by
  have himg : img (blockDiagonal t) (PP.Sub.pi S) = PP.Sub.pi fun j => img (t j) (S j) := by
    rw [img, intCastMatrix_blockDiagonal, map_blockDiagonal]
  have hker : ker (blockDiagonal t) (PP.Sub.pi S) = PP.Sub.pi fun j => ker (t j) (S j) := by
    rw [ker, intCastMatrix_blockDiagonal, ← pi_bot, comap_blockDiagonal, ← pi_inf]
  have tauAt : ∀ ℓ, A.tauAt ℓ (blockDiagonal t) (PP.Sub.pi S) = ∑ j, A.tauAt ℓ (t j) (S j) := fun ℓ => by
    rw [Arith.tauAt, show PP.Sub.map _ _ = _ from himg, bar_pi, bar_pi, map_blockDiagonal, PreLen.rel_pi]
    exact ENNReal.toReal_sum fun j _ => tauAtE_ne_top ℓ (d.summable _ _ (hS j))
  have tau : A.tau (blockDiagonal t) (PP.Sub.pi S) = ∑ j, A.tau (t j) (S j) := by
    simp only [Arith.tau, tauAt, Finset.mul_sum]
    exact Summable.tsum_finsetSum fun j _ => summable_tau (d.summable _ _ (hS j))
  rw [Degree.vol, himg, hker, tau, d.deg_pi hS, d.deg_pi fun j => word_ker _ (hS j),
    d.deg_pi fun j => word_map _ (hS j)]
  simp only [Degree.vol, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem ratVolume_pi {S : J → A.M.Sub ι} (hS : ∀ j, A.Word (S j)) (t : J → Matrix κ ι ℚ) :
    d.ratVolume (PP.Sub.pi S) (blockDiagonal t) = ∑ j, d.ratVolume (S j) (t j) := by
  let N : ℤ := matrixDenom (blockDiagonal t)
  have hN₀ : N ≠ 0 := Int.natCast_ne_zero.2 (matrixDenom_pos _).ne'
  let t' : J → Matrix κ ι ℤ := fun j => of fun k i => matrixNumer (blockDiagonal t) (k, j) (i, j)
  have cast : ∀ j, intCastMatrix₂ ℚ (t' j) = (N : ℚ) • t j := fun j => by
    ext k i
    simpa [N, t'] using congrFun (congrFun (castMatrix_matrixNumer (blockDiagonal t)) (k, j)) (i, j)
  rw [d.ratVolume_eq (word_pi hS) hN₀ (t' := blockDiagonal t')
    (by rw [intCastMatrix_blockDiagonal, ← blockDiagonal_smul]; exact congrArg _ (funext cast)), vol_pi d hS,
    map_blockDiagonal, FiniteLengthSystem.length_pi₂, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => (d.ratVolume_eq (hS j) hN₀ (cast j)).symm

variable {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ}

theorem ratVolume_row_le (h₀ : A.Word S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {U : A.M.Sub Unit} (hU : A.Word U)
    {c q : ℚ} (hc : 0 < c) (hq : 0 < q) (hn : NormLe t (q / c : ℚ)) :
    d.ratVolume (subDirectSum S₀ U) (fromCols (c • t) (q • 1)) ≤ (1 - FiniteLengthSystem.lg U) * Real.log c + FiniteLengthSystem.lg U * Real.log q +
      d.ratVolume S₀ t - d.bFin S₀ t U + 3 * mg (2 * Fintype.card ι + 1) := by
  have e : fromCols (c • t) (q • (1 : Matrix Unit Unit ℚ)) = c • fromCols t ((q / c) • 1) := by
    ext k (i | i) <;> simp [mul_div_cancel₀ _ hc.ne']
  have top : (subDirectSum S₀ U).map (fromCols t ((q / c) • (1 : Matrix Unit Unit ℚ))) = ⊤ := by
    rw [map_fromCols, ht, top_sup_eq]
  have h := (abs_le.1 (d.bFin_approx_vol h₀ ht hU (div_pos hq hc) hn)).2
  have hc' : (0 : ℝ) < c := Rat.cast_pos.2 hc
  rw [Rat.cast_div, Real.log_div (Rat.cast_pos.2 hq).ne' hc'.ne'] at h
  rw [e, d.ratVolume_smul (word_osum_of_word h₀ hU) _ hc.ne', top, show FiniteLengthSystem.lg (⊤ : A.M.Sub Unit) = 1 from A.mass,
    abs_of_pos hc']
  linarith

theorem ratVolume_rows_le {Γ : A.M.Sub ι'} (hΓ : A.Word Γ) (h₀ : A.Word S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤)
    {U : J → A.M.Sub Unit} (hU : ∀ j, A.Word (U j)) {r : Matrix J ι' ℚ} {g : J → Matrix ι ι' ℚ} {c : J → ℚ} {q : ℚ}
    (hc : ∀ j, c j ≠ 0) (hg : ∀ j, NormLe (g j) 1) (hmap : ∀ j, (Γ.map (g j) : A.M.Sub ι) ≤ S₀)
    (hr : ∀ j i, r j i = c j * (t * g j) () i)
    (top : ((subDirectSum Γ (HarderNarasimhan.directSumSub U)).map (fromCols r (q • 1)) : A.M.Sub J) = ⊤) :
    d.ratVolume (subDirectSum Γ (HarderNarasimhan.directSumSub U)) (fromCols r (q • 1)) ≤ ∑ j, d.ratVolume (subDirectSum S₀ (U j)) (fromCols (c j • t) (q • 1)) +
      3 * mg ((Fintype.card ι + 1) * Fintype.card J + (Fintype.card ι' + Fintype.card J)) := by
  have hS := word_osum_of_word hΓ (word_tensorDirectSum hU)
  let B : J → Matrix (ι ⊕ Unit) (ι' ⊕ J) ℚ := fun j => fromBlocks (g j) 0 0 (selectionMatrix₂ ℚ fun _ => j)
  let G : Matrix ((ι ⊕ Unit) × J) (ι' ⊕ J) ℚ := of fun p => B p.2 p.1
  let T : J → Matrix Unit (ι ⊕ Unit) ℚ := fun j => fromCols (c j • t) (q • 1)
  have rows : blockDiagonal T * G = selectionMatrix₂ ℚ (Prod.snd : Unit × J → J) * fromCols r (q • 1) := by
    ext ⟨k, j⟩ i
    have : (blockDiagonal T * G) (k, j) i = (T j * B j) k i := by
      simp [mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, G]
    rw [this, selectionMatrix_mul₂, fromCols_mul_fromBlocks]
    cases i <;> simp [hr, selectionMatrix₂, one_apply, eq_comm]
  have norm : NormLe G 1 := fun p => VolMon.normLe_fromBlocks (hg p.2) VolMon.normLe_zero VolMon.normLe_zero
    (fun k i => by rw [selectionMatrix₂]; split_ifs <;> simp) p.1
  have le : (subDirectSum Γ (HarderNarasimhan.directSumSub U)).map G ≤ PP.Sub.pi fun j => subDirectSum S₀ (U j) := by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_pi.2 fun j => ?_
    change act A.M.W (B j) x ∈ _
    rw [act_fromBlocks, act_zero, act_zero, add_zero, zero_add, act_selectionMatrix]
    exact ⟨hmap j ⟨_, hx.1, rfl⟩, VolMon.mem_tensorDirectSum₂.1 hx.2 j⟩
  have top' : (PP.Sub.pi fun j => subDirectSum S₀ (U j)).map (blockDiagonal T) = ⊤ := by
    rw [map_blockDiagonal, ← pi_top]
    congr 1
    funext j
    rw [map_fromCols, map_smul_of_isUnit (hc j).isUnit, ht, top_sup_eq]
  have snd : Function.Injective (Prod.snd : Unit × J → J) := Prod.snd_injective
  have mon := d.mon (word_pi fun j => word_osum_of_word h₀ (hU j)) hS (t := blockDiagonal T) (t' := blockDiagonal T * G)
    one_pos norm le (by rw [sub_self, comap_zero]; exact le_top)
    (by rw [top', rows, ← PP.Sub.map_map, top, PP.Sub.map_top (selectionMatrix_mul_transpose snd)])
  have perm := d.ratVolume_perm (Equiv.refl _) (Equiv.uniqueProd J Unit).symm hS (fromCols r (q • 1))
  rw [SubobjectElements.perm_refl] at perm
  rw [ratVolume_pi d fun j => word_osum_of_word h₀ (hU j), rows, selectionMatrix_mul₂, Real.log_one, mul_zero, add_zero, Fintype.card_prod,
    Fintype.card_sum, Fintype.card_sum, Fintype.card_unit] at mon
  exact perm.ge.trans mon

omit [DecidableEq J] in
theorem exists_scale (t : Matrix Unit ι ℚ) {c : J → ℚ} (hc : ∀ j, 0 < c j) :
    ∃ q : ℚ, 0 < q ∧ ∀ j, NormLe t (q / c j : ℚ) := by
  obtain ⟨q, hq⟩ := Finite.exists_le fun p : J × ι => |t () p.2| * c p.1
  refine ⟨max q 1, lt_max_of_lt_right one_pos, fun j k i => ?_⟩
  rw [← Rat.cast_abs, Rat.cast_le, le_div_iff₀ (hc j)]
  exact le_max_of_le_left (hq (j, i))

end AbcPoint
end AbcFoundations
