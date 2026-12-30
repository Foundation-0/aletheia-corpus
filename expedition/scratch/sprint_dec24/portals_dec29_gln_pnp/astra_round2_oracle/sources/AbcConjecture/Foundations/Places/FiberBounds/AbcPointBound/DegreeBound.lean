module

public import AbcConjecture.Foundations.Places.FiltrationHeights
public import AbcConjecture.Foundations.Places.VolumeMonotonicity
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLength

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations
namespace AbcPoint
open Arith PP.Sub Matrix
variable {A : Arith} (d : Degree A) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {Γ : A.M.Sub ι} {S : A.M.Sub κ} (r : Matrix κ ι ℤ)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem intCastMatrix_fromCols_one : intCastMatrix₂ ℚ (fromCols r (1 : Matrix κ κ ℤ)) = fromCols (intCastMatrix₂ ℚ r) 1 := by
  ext k (i | i) <;> simp [one_apply]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem intCastMatrix_fromCols_one_zero : intCastMatrix₂ ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) = fromCols 1 0 := by
  ext k (i | i) <;> simp [one_apply]

theorem graph (Γ : A.M.Sub ι) (S : A.M.Sub κ) :
    img (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) (ker (fromCols r (1 : Matrix κ κ ℤ)) (subDirectSum Γ S)) =
        Γ ⊓ S.comap (intCastMatrix₂ ℚ r) ∧
      ker (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) (ker (fromCols r (1 : Matrix κ κ ℤ)) (subDirectSum Γ S)) = ⊥ := by
  have memK : ∀ {x}, x ∈ (ker (fromCols r (1 : Matrix κ κ ℤ)) (subDirectSum Γ S)).1 ↔
      ((fun i => x (.inl i)) ∈ Γ.1 ∧ (fun k => x (.inr k)) ∈ S.1) ∧
        act A.M.W (intCastMatrix₂ ℚ r) (fun i => x (.inl i)) = -fun k => x (.inr k) := by
    intro x
    simp only [ker, intCastMatrix_fromCols_one, mem_inf, mem_oplus, mem_comap, mem_bot, act_fromCols, act_one,
      eq_neg_iff_add_eq_zero]
  have fst : ∀ x, act A.M.W (intCastMatrix₂ ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ))) x = fun i => x (.inl i) :=
    fun x => by rw [intCastMatrix_fromCols_one_zero, act_fromCols, act_one, act_zero, add_zero]
  refine ⟨ext_mem fun y => ⟨?_, fun hy => ?_⟩, le_bot_iff.1 fun x hx => mem_bot.2 ?_⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨⟨h₁, h₂⟩, e⟩ := memK.1 hx
    rw [fst]
    exact ⟨h₁, mem_comap.2 (e ▸ S.1.neg_mem h₂)⟩
  · exact ⟨Sum.elim y (-act A.M.W (intCastMatrix₂ ℚ r) y), memK.2 ⟨⟨hy.1, S.1.neg_mem hy.2⟩, (neg_neg _).symm⟩, fst _⟩
  · have h₁ : (fun i => x (.inl i)) = 0 := fst x ▸ mem_bot.1 (mem_comap.1 hx.2)
    have h₂ := (memK.1 hx.1).2
    rw [h₁, LinearMap.map_zero, zero_eq_neg] at h₂
    funext k
    cases k
    exacts [congrFun h₁ _, congrFun h₂ _]

theorem img_eq_top (h : FiniteLengthSystem.lg Γ + FiniteLengthSystem.lg S = FiniteLengthSystem.lg (Γ ⊓ S.comap (intCastMatrix₂ ℚ r)) + Fintype.card κ) :
    img (fromCols r (1 : Matrix κ κ ℤ)) (subDirectSum Γ S) = ⊤ := by
  have h₁ := FiniteLengthSystem.length_eq_map_add_ker (intCastMatrix₂ ℚ (fromCols r (1 : Matrix κ κ ℤ))) (subDirectSum Γ S)
  have h₂ := FiniteLengthSystem.length_eq_map_add_ker (intCastMatrix₂ ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)))
    (ker (fromCols r (1 : Matrix κ κ ℤ)) (subDirectSum Γ S))
  have e₁ := congrArg FiniteLengthSystem.lg (graph r Γ S).1
  have e₂ := congrArg FiniteLengthSystem.lg (graph r Γ S).2
  rw [FiniteLengthSystem.length_bot₂] at e₂
  rw [FiniteLengthSystem.length_oplus] at h₁
  refine FiniteLengthSystem.eq_of_le_of_length_le₂ le_top ?_
  rw [FiniteLengthSystem.length_top_eq, A.mass]
  linarith

theorem display (ν : Twist A) (hΓ : A.Word Γ) (hS : A.Word S)
    (top : img (fromCols r (1 : Matrix κ κ ℤ)) (subDirectSum Γ S) = ⊤) (s : Finset Nat.Primes) (hs : Disjoint s ν.supp)
    {q : ℚ} (hq : 0 < q) :
    d.degTw ν Γ + d.degTw ν S + ∑ ℓ ∈ s, Real.log ℓ * A.tauAt ℓ (fromCols r (1 : Matrix κ κ ℤ)) (subDirectSum Γ S) +
        FiniteLengthSystem.lg S * Real.log q - d.ratVolume (subDirectSum Γ S) (fromCols (intCastMatrix₂ ℚ r) (q • 1)) -
        mg (Fintype.card ι + Fintype.card κ) ≤ d.degTw ν (Γ ⊓ S.comap (intCastMatrix₂ ℚ r)) := by
  have hsum := word_osum_of_word hΓ hS
  have hK := word_ker (fromCols r (1 : Matrix κ κ ℤ)) hsum
  have h₁ := d.degTw_le_vol ν (fromCols r (1 : Matrix κ κ ℤ)) hsum s hs
  have h₂ := d.degTw_le_vol ν (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) hK ∅ (Finset.disjoint_empty_left _)
  have scale := d.ratVolume_fromCols_smul hΓ hS (intCastMatrix₂ ℚ r) (1 : Matrix κ κ ℚ) hq.ne'
  have cut := d.ratVolume_fst_le (word_inf hsum (word_comap (fromCols (intCastMatrix₂ ℚ r) (q • (1 : Matrix κ κ ℚ))) word_bot))
  rw [top, d.degTw_top, d.degTw_directSum ν hΓ hS, ← d.ratVolume_cast hsum, intCastMatrix_fromCols_one] at h₁
  rw [(graph r Γ S).1, (graph r Γ S).2, d.degTw_bot, Finset.sum_empty, ← d.ratVolume_cast hK, intCastMatrix_fromCols_one_zero] at h₂
  rw [PP.Sub.map_one, abs_of_pos (Rat.cast_pos.2 hq), ← intCastMatrix_fromCols_one] at scale
  rw [← intCastMatrix_fromCols_one] at h₁
  linarith

end AbcPoint
end AbcFoundations
