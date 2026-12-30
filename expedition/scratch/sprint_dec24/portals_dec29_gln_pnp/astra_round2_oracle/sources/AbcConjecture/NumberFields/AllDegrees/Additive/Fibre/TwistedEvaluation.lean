import AbcConjecture.NumberFields.RootDiscriminantBound.TwistedFibreInequality

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace TwistedEvaluationOf
variable {A : Host}

theorem evRow_le {s : A.O} {Q : ℕ} (hQ : 0 < Q) (hs : house (s : A.F) ≤ Q) (j : ℕ) (i : Fin (j + 1)) :
    lh (HarderNarasimhan.evRow (s, (Q : A.O)) (j + 1) () i) ≤ j * Real.log Q := by
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hhQ : house ((Q : A.O) : A.F) = Q := by
    rw [show ((Q : A.O) : A.F) = ((Q : ℤ) : A.F) by push_cast; rfl, house_intCast]
    simp
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have key : house ((HarderNarasimhan.evRow (s, (Q : A.O)) (j + 1) () i : A.O) : A.F) ≤ (Q : ℝ) ^ j := by
    simp only [HarderNarasimhan.evRow, map_mul, map_pow]
    calc house ((s : A.F) ^ (i : ℕ) * ((Q : A.O) : A.F) ^ (j + 1 - 1 - i))
        ≤ house (s : A.F) ^ (i : ℕ) * house ((Q : A.O) : A.F) ^ (j + 1 - 1 - i) :=
          (house_mul_le _ _).trans (mul_le_mul (house_pow _ _).le (house_pow _ _).le
            (house_nonneg _) (pow_nonneg (house_nonneg _) _))
      _ ≤ (Q : ℝ) ^ (i : ℕ) * (Q : ℝ) ^ (j - i) := by
          rw [hhQ, show j + 1 - 1 - (i : ℕ) = j - i by omega]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (house_nonneg _) hs _) (by positivity)
      _ = (Q : ℝ) ^ j := by rw [← pow_add, Nat.add_sub_cancel' hi]
  rw [lh, ← Real.log_pow]
  exact Real.log_le_log (by positivity) (max_le (one_le_pow₀ hQ1) key)

theorem toField_mul {ι κ μ : Type} [Fintype κ] (a : Matrix μ κ A.O) (b : Matrix κ ι A.O) :
    toField (a * b) = toField a * toField b :=
  Matrix.map_mul

theorem toField_intMatrixCast_integers {ι κ : Type} (t : Matrix κ ι ℤ) : toField (intCastMatrix₂ A.O t) = intCastMatrix₂ A.F t := by
  ext k i
  simp [intCastMatrix₂, toField]

theorem evRow_zero_one (e : ℕ) : HarderNarasimhan.evRow ((0 : A.O), (1 : A.O)) e = intCastMatrix₂ A.O (HarderNarasimhan.evRow ((0 : ℤ), (1 : ℤ)) e) := by
  ext k i
  simp [HarderNarasimhan.evRow, intCastMatrix₂]

theorem bAt_le_tauOver (hmove : MoveToZero) (hsharp : IsSharp A) {q : Nat.Primes} {n : A.X q}
    (hstable : A.B.IsStable q n) {s : A.O} {Q j : ℕ} (hc : IsCoprime s (Q : A.O)) (S : A.M.Sub (Fin (j + 1)))
    (hfin : A.B.tauOver q (HarderNarasimhan.evRow (s, (Q : A.O)) (j + 1)) S ≠ ∞) :
    A.B.bAt q S n ≤ A.B.bAt q (S ⊓ PP.Sub.comap (toField (HarderNarasimhan.evRow (s, (Q : A.O)) (j + 1))) (⊥ : A.M.Sub Unit)) n +
      A.B.bAt q (S.map (toField (HarderNarasimhan.evRow (s, (Q : A.O)) (j + 1))) : A.M.Sub Unit) n +
      (A.B.tauOver q (HarderNarasimhan.evRow (s, (Q : A.O)) (j + 1)) S).toReal := by
  obtain ⟨m, m', hm⟩ := hmove A.O s Q hc
  obtain ⟨hinv, hev, -⟩ := hm (j + 1)
  set e₀ : Matrix Unit (Fin (j + 1)) ℤ := HarderNarasimhan.evRow ((0 : ℤ), (1 : ℤ)) (j + 1)
  set t := HarderNarasimhan.evRow (s, (Q : A.O)) (j + 1)
  set S₁ : A.M.Sub (Fin (j + 1)) := S.map (toField (m (j + 1)))
  have ht' : t = intCastMatrix₂ A.O e₀ * m (j + 1) := by rw [hev, evRow_zero_one]
  have hfield : toField t = intCastMatrix₂ A.F e₀ * toField (m (j + 1)) := by rw [ht', toField_mul, toField_intMatrixCast_integers]
  have himage : (S.map (toField t) : A.M.Sub Unit) = S₁.map (intCastMatrix₂ A.F e₀) := by
    rw [hfield, PP.Sub.map_map]
  have hkernel : (S ⊓ PP.Sub.comap (toField t) (⊥ : A.M.Sub Unit)).map (toField (m (j + 1))) =
      S₁ ⊓ PP.Sub.comap (intCastMatrix₂ A.F e₀) (⊥ : A.M.Sub Unit) := by
    rw [hfield, ← PP.Sub.comap_comap, PP.Sub.map_inf_comap]
  have hS := hsharp.1.unimodular q (m (j + 1)) (m' (j + 1)) S n hinv hstable
  have hK := hsharp.1.unimodular q (m (j + 1)) (m' (j + 1)) (S ⊓ PP.Sub.comap (toField t) (⊥ : A.M.Sub Unit)) n
    hinv hstable
  rw [hkernel] at hK
  rw [← hS, ← hK, himage]
  have hbot : A.B.bar q (⊥ : A.M.Sub Unit) = ⊥ := by rw [A.B.bar_unit, (A.pl q).bar_bot]
  have hkbar : A.B.bar q (S₁ ⊓ PP.Sub.comap (intCastMatrix₂ A.F e₀) (⊥ : A.M.Sub Unit)) =
      A.B.bar q S₁ ⊓ PP.Sub.comap e₀ ⊥ := by
    rw [A.B.bar_comap, hbot]
  have hle : (A.B.bar q S₁).map e₀ ≤ A.B.bar q (S₁.map (intCastMatrix₂ A.F e₀)) := by
    have h := A.B.bar_op q (intCastMatrix₂ A.O e₀) S₁
    rwa [A.B.op_int, toField_intMatrixCast_integers] at h
  have hop : A.B.op q t (A.B.bar q S) ≤ (A.B.bar q S₁).map e₀ := by
    rw [ht', A.B.op_mul, A.B.op_int]
    exact PP.Sub.map_mono _ (A.B.bar_op q _ S)
  have hrel : (A.pl q).T.rel (A.B.bar q (S₁.map (intCastMatrix₂ A.F e₀))) ((A.B.bar q S₁).map e₀) ≤
      A.B.tauOver q t S := by
    rw [ArithOver.tauOver, himage]
    exact RelLength.rel_anti_right _ _ hop
  have hmain := Closed.bSub_le_map e₀ (A.B.bar_pure q S₁).1 (hkbar ▸ (A.B.bar_pure q _).1)
    (A.B.bar_pure q (S₁.map (intCastMatrix₂ A.F e₀))).1 hle (ne_top_of_le_ne_top hfin hrel) n.pt.2
  simp only [ArithOver.bAt]
  rw [hkbar]
  linarith [ENNReal.toReal_mono hfin hrel]

end TwistedEvaluationOf

open TwistedEvaluationOf in
theorem twistedEvaluationOf : TwistedEvaluationOf := by
  intro hmove A q n s Q j S 𝔓 hsharp hstable hQ hc hs hword hq t
  obtain ⟨hne, hvol⟩ := hsharp.2 t S (j * Real.log Q) (insert q 𝔓) hword
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg Q)) fun _ i => evRow_le hQ hs j i
  rw [Finset.sum_insert hq] at hvol
  have hb := bAt_le_tauOver hmove hsharp hstable hc S (hne q)
  have hlg : FiniteLengthSystem.lg (S.map (toField t) : A.M.Sub Unit) ≤ 1 := by
    have h := FiniteLengthSystem.length_strictMono.monotone (le_top : (S.map (toField t) : A.M.Sub Unit) ≤ ⊤)
    rwa [FiniteLengthSystem.length_top_eq, Fintype.card_unit, Nat.cast_one, one_mul, A.mass] at h
  have hloss : 0 ≤ sharpLoss A.F := by unfold sharpLoss; positivity
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hb hlq
  have h2 := mul_le_of_le_one_left hloss hlg
  simp only [Fintype.card_fin, Fintype.card_unit] at hvol
  simp only [twistedDegree, volumeMargin]
  push_cast at hvol ⊢
  nlinarith

end AbcNumberFields.DegreeFree.Layer.Bounded
