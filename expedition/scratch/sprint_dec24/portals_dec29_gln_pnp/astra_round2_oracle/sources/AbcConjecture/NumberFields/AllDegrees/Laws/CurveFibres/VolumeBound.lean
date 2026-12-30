import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.Statement

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveA
open AbcFoundations NumberField AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer Matrix

namespace VolumeBound

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem projLeft_mul_fromRows (t : Matrix κ ι ℤ) (c : ℤ) [DecidableEq ι] :
    fstProjMatrix κ ι * fromRows t (c • (1 : Matrix ι ι ℤ)) = t := by
  ext k i
  simp [mul_apply, fstProjMatrix]

theorem fromCols_mul_fromRows_smul (t : Matrix κ ι ℤ) (c : ℤ) [DecidableEq ι] :
    fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * fromRows t (c • (1 : Matrix ι ι ℤ)) = c • 1 := by
  rw [fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, zero_add]

omit [Fintype ι] [Fintype κ] in
theorem natAbs_fromRows_le [DecidableEq ι] {t : Matrix κ ι ℤ} {q : ℕ} (ht : ∀ k i, (t k i).natAbs ≤ q) :
    ∀ k i, (fromRows t ((q : ℤ) • (1 : Matrix ι ι ℤ)) k i).natAbs ≤ q := by
  rintro (k | k) i
  · exact ht k i
  · change ((q : ℤ) * (1 : Matrix ι ι ℤ) k i).natAbs ≤ q
    rw [one_apply]
    split_ifs <;> simp

theorem ker_le_comap_sub (A : Host) [DecidableEq ι] (t : Matrix κ ι ℤ) (c : ℤ) (S : A.M.Sub ι) :
    S ⊓ PP.Sub.comap (intCastMatrix₂ A.F t) (⊥ : A.M.Sub κ) ≤
      PP.Sub.comap (intCastMatrix₂ A.F (fromRows t (c • (1 : Matrix ι ι ℤ))) - intCastMatrix₂ A.F (c • inrMatrix κ ι))
        (⊥ : A.M.Sub (κ ⊕ ι)) := by
  intro x hx
  have h0 : act A.M.W (intCastMatrix₂ A.F t) x = 0 := (Submodule.mem_bot A.F).1 (PP.Sub.mem_comap.1 hx.2)
  refine PP.Sub.mem_comap.2 ((Submodule.mem_bot A.F).2 ?_)
  rw [act_sub, sub_eq_zero]
  funext j
  rcases j with k | i
  · have := congrFun h0 k
    simp only [act_apply, Pi.zero_apply, intCastMatrix₂, Matrix.map_apply] at this
    simpa [act_apply, intCastMatrix₂, inrMatrix] using this
  · simp only [act_apply, intCastMatrix₂, Matrix.map_apply, fromRows_apply_inr, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [inrMatrix, one_apply]

end VolumeBound

open VolumeBound in
theorem volumeBound (mul : Volume.VolMul) (img : Volume.VolImg) (proj : Volume.VolProj)
    (smul : Volume.VolSmulIncl) (congr : Volume.VolCongr) : VolumeBound := by
  intro A ι κ _ _ _ _ t S q hS hq ht
  change Volume.volume A S t ≤ _
  have hq' : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hq
  set g : Matrix (κ ⊕ ι) ι ℤ := fromRows t ((q : ℤ) • 1) with hg
  have hker : A.B.toLeveledPartitionPartyModel.Word (S ⊓ PP.Sub.comap (intCastMatrix₂ A.F t) (⊥ : A.M.Sub κ)) :=
    PP.Word.inf hS (PP.Word.comap _ (PP.Word.bot κ))
  have hmul := mul A (fstProjMatrix κ ι) g S hS
  rw [projLeft_mul_fromRows, congr A g ((q : ℤ) • inrMatrix κ ι) _ (ker_le_comap_sub A t _ S), smul A _ _ hker hq',
    Int.cast_natCast, Nat.abs_cast] at hmul
  have himg := img A g (fromCols 0 1) (q : ℤ) q S hS hq' (fromCols_mul_fromRows_smul t _) (natAbs_fromRows_le ht)
  have hcut := proj A (S.map (intCastMatrix₂ A.F g)) (PP.Word.map _ hS)
  have hrows := IntegerMatrixVolume.sumLogRowSupport_le (g := g) fun _ => ⟨Finset.univ, Finset.card_univ.le, fun i _ => Finset.mem_univ i⟩
  have h₁ := IntegerMatrixVolume.mul_log_le_margin (m := Fintype.card (κ ⊕ ι)) (x := 1 + Fintype.card ι) (by positivity)
    (by simp [Fintype.card_sum])
  have h₂ := IntegerMatrixVolume.mul_log_two_le_margin (Fintype.card (κ ⊕ ι))
  rw [FiniteLengthSystem.length_eq_map_add_ker (intCastMatrix₂ A.F t) S, add_mul] at himg
  rw [add_comm (Fintype.card ι), ← Fintype.card_sum]
  linarith

end AbcNumberFields.DegreeFree.Laws.CurveA
