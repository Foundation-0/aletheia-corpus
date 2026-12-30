import AbcConjecture.NumberFields.AllDegrees.Laws.TwistedDegree.Statement

open scoped BigOperators ENNReal
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.TwistA
open AbcFoundations NumberField AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer Matrix

private theorem castMatrix_mul_of_commRing (R : Type) [CommRing R] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : intCastMatrix₂ R (s * t) = intCastMatrix₂ R s * intCastMatrix₂ R t :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem castMatrix_one_of_commRing (R : Type) [CommRing R] {ι : Type} [DecidableEq ι] :
    intCastMatrix₂ R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private theorem toField_castMatrix {F : Type} [Field F] {ι κ : Type} (t : Matrix κ ι ℤ) :
    toField (intCastMatrix₂ (𝓞 F) t) = intCastMatrix₂ F t := by
  ext k i
  simp [toField, intCastMatrix₂]

variable {A₀ : Arith} {F : Type} [Field F] [NumberField F]

private theorem tau_nonneg (B : ArithOver A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    (S : B.M.Sub ι) : 0 ≤ B.tau t S :=
  tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

private theorem map_bar_le (B : ArithOver A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)
    (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : (B.bar ℓ S).map t ≤ B.bar ℓ (S.map (intCastMatrix₂ F t)) :=
  calc (B.bar ℓ S).map t = B.op ℓ (intCastMatrix₂ (𝓞 F) t) (B.bar ℓ S) := (B.op_int ℓ t _).symm
    _ ≤ B.bar ℓ (S.map (toField (intCastMatrix₂ (𝓞 F) t))) := B.bar_op ℓ _ S
    _ = B.bar ℓ (S.map (intCastMatrix₂ F t)) := by rw [toField_castMatrix]

private theorem bar_map_le (B : ArithOver A₀ F) {ι : Type} [Fintype ι] [DecidableEq ι] (ℓ : Nat.Primes)
    {u v : Matrix ι ι ℤ} (hvu : v * u = 1) (huv : u * v = 1) (S : B.M.Sub ι) :
    B.bar ℓ (S.map (intCastMatrix₂ F u)) ≤ (B.bar ℓ S).map u := by
  have h := map_bar_le B ℓ v (S.map (intCastMatrix₂ F u))
  rw [PP.Sub.map_map, ← castMatrix_mul_of_commRing, hvu, castMatrix_one_of_commRing, PP.Sub.map_one] at h
  calc B.bar ℓ (S.map (intCastMatrix₂ F u)) = ((B.bar ℓ (S.map (intCastMatrix₂ F u))).map v).map u := by
        rw [PP.Sub.map_map, huv, PP.Sub.map_one]
    _ ≤ (B.bar ℓ S).map u := PP.Sub.map_mono u h

private def shear : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℤ := fromBlocks 1 1 0 1

private def shearInv : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℤ := fromBlocks 1 (-1) 0 1

private theorem shearInv_mul_shear : shearInv * shear = 1 := by simp [shear, shearInv, fromBlocks_multiply]

private theorem shear_mul_shearInv : shear * shearInv = 1 := by simp [shear, shearInv, fromBlocks_multiply]

private theorem projLeft_mul_shear : fstProjMatrix Unit Unit * shear = fromCols 1 1 := by
  ext k (i | i) <;> simp [shear, mul_apply, fstProjMatrix]

private theorem castMatrix_shear (R : Type) [CommRing R] : intCastMatrix₂ R shear = fromBlocks 1 1 0 1 := by
  ext (k | k) (i | i) <;> simp [shear, intCastMatrix₂]

private theorem castMatrix_fromCols_one (R : Type) [CommRing R] :
    intCastMatrix₂ R (fromCols (1 : Matrix Unit Unit ℤ) 1) = (fromCols 1 1 : Matrix Unit (Unit ⊕ Unit) R) := by
  ext i (j | j) <;> simp [intCastMatrix₂]

private theorem act_inclRight_unit {R : Type} [CommRing R] {W : Type} [AddCommGroup W] [Module R W] (x : Unit → W) :
    act W (intCastMatrix₂ R (inrMatrix Unit Unit)) x = Sum.elim (0 : Unit → W) x := by
  ext (i | k) <;> simp [act_apply, inrMatrix, intCastMatrix₂]

private theorem map_projLeft_shear_eq_sup (B : ArithOver A₀ F) (S S' : B.M.Sub Unit) :
    ((S.oplus S').map (intCastMatrix₂ F shear)).map (intCastMatrix₂ F (fstProjMatrix Unit Unit)) = S ⊔ S' := by
  rw [PP.Sub.map_map, ← castMatrix_mul_of_commRing, projLeft_mul_shear, castMatrix_fromCols_one, PP.Sub.map_fromCols, PP.Sub.map_one,
    PP.Sub.map_one]

private theorem comap_inclRight_shear_eq_inf (B : ArithOver A₀ F) (S S' : B.M.Sub Unit) :
    ((S.oplus S').map (intCastMatrix₂ F shear)).comap (intCastMatrix₂ F (inrMatrix Unit Unit)) = S ⊓ S' := PP.Sub.ext_mem fun y => by
  simp only [PP.Sub.mem_comap, PP.Sub.mem_map, PP.Sub.mem_inf, PP.Sub.mem_oplus, act_inclRight_unit, castMatrix_shear,
    act_fromBlocks, act_one, act_zero, zero_add]
  constructor
  · rintro ⟨x, ⟨h, h'⟩, e⟩
    have e₁ : ((fun i => x (.inl i)) + fun i => x (.inr i)) = 0 := funext fun i => congrFun e (.inl i)
    obtain rfl : (fun i => x (.inr i)) = y := funext fun i => congrFun e (.inr i)
    exact ⟨eq_neg_of_add_eq_zero_right e₁ ▸ S.1.neg_mem h, h'⟩
  · rintro ⟨h, h'⟩
    refine ⟨Sum.elim (-y) y, ⟨S.1.neg_mem h, h'⟩, ?_⟩
    ext (i | i) <;> simp

private theorem supDef_le (B : ArithOver A₀ F) (ℓ : Nat.Primes) (S S' : B.M.Sub Unit)
    (h : B.tauAtE ℓ (fstProjMatrix Unit Unit) ((S.oplus S').map (intCastMatrix₂ F shear)) ≠ ∞) :
    B.supDef ℓ S S' ≤ (B.tauAtE ℓ (fstProjMatrix Unit Unit) ((S.oplus S').map (intCastMatrix₂ F shear))).toReal := by
  have hle : (B.bar ℓ ((S.oplus S').map (intCastMatrix₂ F shear))).map (fstProjMatrix Unit Unit) ≤ B.bar ℓ S ⊔ B.bar ℓ S' :=
    calc (B.bar ℓ ((S.oplus S').map (intCastMatrix₂ F shear))).map (fstProjMatrix Unit Unit)
        ≤ ((B.bar ℓ (S.oplus S')).map shear).map (fstProjMatrix Unit Unit) :=
          PP.Sub.map_mono _ (bar_map_le B ℓ shearInv_mul_shear shear_mul_shearInv _)
      _ = B.bar ℓ S ⊔ B.bar ℓ S' := by
          rw [PP.Sub.map_map, projLeft_mul_shear, B.bar_oplus, PP.Sub.map_fromCols, PP.Sub.map_one, PP.Sub.map_one]
  unfold ArithOver.tauAtE at h ⊢
  rw [map_projLeft_shear_eq_sup] at h ⊢
  exact ENNReal.toReal_mono h (PreLen.rel_anti_right _ _ hle)

private theorem iota_le (B : ArithOver A₀ F) (S S' : B.M.Sub Unit)
    (h : B.extendedTorsion (fstProjMatrix Unit Unit) ((S.oplus S').map (intCastMatrix₂ F shear)) ≠ ∞) :
    B.iota S S' ≤ B.tau (fstProjMatrix Unit Unit) ((S.oplus S').map (intCastMatrix₂ F shear)) := by
  have fin : ∀ ℓ : Nat.Primes, B.tauAtE ℓ (fstProjMatrix Unit Unit) ((S.oplus S').map (intCastMatrix₂ F shear)) ≠ ∞ := by
    intro ℓ htop
    have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
    exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])
  have hsum : Summable fun ℓ : Nat.Primes =>
      Real.log ℓ * (B.tauAtE ℓ (fstProjMatrix Unit Unit) ((S.oplus S').map (intCastMatrix₂ F shear))).toReal := by
    have := ENNReal.summable_toReal h
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] using this
  have hle : ∀ ℓ : Nat.Primes, Real.log ℓ * B.supDef ℓ S S' ≤
      Real.log ℓ * (B.tauAtE ℓ (fstProjMatrix Unit Unit) ((S.oplus S').map (intCastMatrix₂ F shear))).toReal := fun ℓ =>
    mul_le_mul_of_nonneg_left (supDef_le B ℓ S S' (fin ℓ)) (Real.log_natCast_nonneg _)
  have hnonneg : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ * B.supDef ℓ S S' := fun ℓ =>
    mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  exact Summable.tsum_le_tsum hle (hsum.of_nonneg_of_le hnonneg hle) hsum

private theorem supNorm_shear_le : supNorm shear ≤ 1 :=
  Finset.sup_le fun p _ => by rcases p with ⟨k | k, i | i⟩ <;> simp [shear]

private theorem sumLogRowSupport_shear_le : sumLogRowSupport shear ≤ Real.log (1 + (2 : ℕ)) + Real.log (1 + (1 : ℕ)) := by
  have e : shear = fromRows (fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (fromCols (0 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) := rfl
  have h₁ := IntegerMatrixVolume.sumLogRowSupport_le (g := fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) (n := 2) fun k =>
    ⟨{.inl k, .inr k}, Finset.card_le_two, by rintro (i | i) <;> simp⟩
  have h₂ := IntegerMatrixVolume.sumLogRowSupport_le (g := fromCols (0 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) (n := 1) fun k =>
    ⟨{.inr k}, (Finset.card_singleton _).le, by rintro (i | i) <;> simp⟩
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h₁ h₂
  rw [e, IntegerMatrixVolume.sumLogRowSupport_fromRows]
  exact_mod_cast add_le_add h₁ h₂

theorem degreeSupLe : DegreeSupLe := by
  intro A S S' hS hS'
  have hX : A.B.Word (S.oplus S') := PP.Word.oplus hS hS'
  have hgX : A.B.Word ((S.oplus S').map (intCastMatrix₂ A.F shear)) := PP.Word.map _ hX
  have inj : Function.Injective shear.mulVec := fun x y e => by
    have := congrArg shearInv.mulVec e
    simpa [mulVec_mulVec, shearInv_mul_shear] using this
  have himg := A.dg.img shear _ hX inj
  have hcut := A.dg.cut _ hgX
  rw [map_projLeft_shear_eq_sup, comap_inclRight_shear_eq_inf] at hcut
  rw [A.dg.oplus _ _ hS hS'] at himg
  have htau := tau_nonneg A.B shear (S.oplus S')
  have hiota := iota_le A.B S S' (A.dg.summable (fstProjMatrix Unit Unit) _ hgX)
  have hnorm : Real.log (supNorm shear) ≤ 0 :=
    Real.log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast supNorm_shear_le)
  have hlg := mul_nonpos_of_nonneg_of_nonpos (FiniteLengthSystem.length_nonneg₃ (S.oplus S')) hnorm
  have hrows := sumLogRowSupport_shear_le
  have log3 : Real.log (1 + (2 : ℕ)) ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow two_pos]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have log2 : Real.log (1 + (1 : ℕ)) = Real.log 2 := by norm_num
  have log2' := Real.log_two_lt_d9
  simp only [Fintype.card_sum, Fintype.card_unit] at hcut
  simp only [Host.deg]
  push_cast at hcut
  linarith

end AbcNumberFields.DegreeFree.Laws.TwistA
