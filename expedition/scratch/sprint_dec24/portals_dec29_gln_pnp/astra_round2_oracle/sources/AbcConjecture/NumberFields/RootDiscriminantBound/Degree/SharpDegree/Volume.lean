import AbcConjecture.NumberFields.RootDiscriminantBound.Degree.SharpDegree.OverNumberField
import AbcConjecture.Foundations.Places.Torsion
import AbcConjecture.Foundations.Places.Volume.Bounds

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations NumberField Module UniformInequality

namespace SharpDegreeProof

variable {A : Arith} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : ArithOver A F} {e : Basis (Plane F) ℤ (𝓞 F × 𝓞 F)}

private theorem margin_mul_le₂ (m n : ℕ) (hn : 0 < n) :
    mg (m * (2 * n)) ≤ 2 * n * (mg m + m * (1 + Real.log n)) := by
  unfold mg
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : Real.log (2 * ((m * (2 * n) : ℕ) : ℝ)) = Real.log 2 + Real.log (2 * m) + Real.log n := by
    push_cast
    rw [show (2 : ℝ) * (m * (2 * n)) = 2 * (2 * m) * n by ring, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  rw [hlog]
  have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
  have hmn : (0 : ℝ) ≤ m * n := by positivity
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h2 hmn]

private theorem natAbs_planeMatrix_le (he : IsPlaneBasis e) {ι κ : Type}
    (t : Matrix κ ι (𝓞 F)) {c : ℝ} (ht : ∀ k i, lh (t k i) ≤ c) (k : κ × Plane F) (i : ι × Plane F) :
    (planeMatrix e t k i).natAbs ≤ ⌈Real.exp (c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2)⌉₊ := by
  have hh : house ((t k.1 i.1 : 𝓞 F) : F) ≤ Real.exp (lh (t k.1 i.1)) := by
    rw [lh, Real.exp_log (by positivity)]
    exact le_max_right _ _
  have h := (abs_planeMatrix_le e he t k i).trans
    (mul_le_mul_of_nonneg_left (hh.trans (Real.exp_le_exp.2 (ht k.1 i.1))) (Real.exp_pos _).le)
  rw [← Real.exp_add, add_comm (8 * _)] at h
  have h' : ((planeMatrix e t k i).natAbs : ℝ) ≤ ⌈Real.exp (c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2)⌉₊ := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact h.trans (Nat.le_ceil _)
  exact_mod_cast h'

private theorem log_ceil_exp_le {x : ℝ} (hx : 0 ≤ x) : Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ x + Real.log 2 := by
  have h1 : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp hx
  have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := by exact_mod_cast Nat.ceil_pos.2 (by linarith)
  have hle : (⌈Real.exp x⌉₊ : ℝ) ≤ 2 * Real.exp x := by
    have := Nat.ceil_lt_add_one (zero_le_one.trans h1)
    linarith
  calc Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ Real.log (2 * Real.exp x) := Real.log_le_log hpos hle
    _ = x + Real.log 2 := by rw [Real.log_mul two_ne_zero (Real.exp_pos x).ne', Real.log_exp, add_comm]

theorem volumeLaw_sharpDegreeOver (d : Degree A) (pw : IsBuiltOnPowers (ω := ω) B) (he : IsPlaneBasis e) :
    VolumeLaw (sharpDegreeOver pw.toIsBuiltOn e d he) := by
  intro ι κ _ _ t S c s hS hc ht
  set built := pw.toIsBuiltOn
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hD' : (finrank ℚ F : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  set Y := planePart built e S
  have hY : A.Word Y := word_planePart built e hS
  have hsum := d.summable (planeMatrix e t) Y hY
  have hidx : ∀ ℓ, A.tauAtE ℓ (planeMatrix e t) Y = 2 * ((finrank ℚ F : ℝ≥0∞) * B.tauOver ℓ t S) := fun ℓ => by
    rw [tauAtE_planePart, finrank_mul_tauOver pw]
  have hfin : ∀ ℓ, B.tauOver ℓ t S ≠ ∞ := fun ℓ htop => Arith.tauAtE_ne_top ℓ hsum (by
    rw [hidx, htop, ENNReal.mul_top hD', ENNReal.mul_top two_ne_zero])
  refine ⟨hfin, ?_⟩
  have hreal : ∀ ℓ, A.tauAt ℓ (planeMatrix e t) Y = 2 * finrank ℚ F * (B.tauOver ℓ t S).toReal := fun ℓ => by
    rw [Arith.tauAt_eq, hidx, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
      mul_assoc]
  have hs : ∑ ℓ ∈ s, Real.log ℓ * A.tauAt ℓ (planeMatrix e t) Y ≤ A.tau (planeMatrix e t) Y :=
    (Arith.summable_tau hsum).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hs' : ∑ ℓ ∈ s, Real.log ℓ * A.tauAt ℓ (planeMatrix e t) Y =
      2 * finrank ℚ F * ∑ ℓ ∈ s, Real.log ℓ * (B.tauOver ℓ t S).toReal := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [hreal]
    ring
  set x : ℝ := c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2
  have hx : 0 ≤ x := by positivity
  have hq : ⌈Real.exp x⌉₊ ≠ 0 := (Nat.ceil_pos.2 (Real.exp_pos x)).ne'
  have hvol := IntegerMatrixVolume.vol_le d hY hq (natAbs_planeMatrix_le he t ht)
  rw [Degree.vol, ← planePart_ker built e t S, ← planePart_map_toField built e t S, length_planePart] at hvol
  have hlog := log_ceil_exp_le hx
  have hl : Real.log 2 ≤ (1 + Real.log (finrank ℚ F)) ^ 2 := by
    have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
    have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_natCast_nonneg _
    nlinarith
  have hlogq : Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ c + sharpLoss F := by
    unfold sharpLoss
    linarith
  have hlg := FiniteLengthSystem.length_nonneg₃ (S.map (toField t) : B.M.Sub κ)
  have hprod := mul_le_mul_of_nonneg_left hlogq (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * finrank ℚ F) hlg)
  have hcard : Fintype.card (ι × Plane F) + Fintype.card (κ × Plane F) =
      (Fintype.card ι + Fintype.card κ) * (2 * finrank ℚ F) := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    ring
  have hmg := margin_mul_le₂ (Fintype.card ι + Fintype.card κ) (finrank ℚ F) Module.finrank_pos
  rw [← hcard] at hmg
  push_cast at hmg
  simp only [sharpDegreeOver_deg]
  set D : ℝ := (finrank ℚ F : ℝ)
  set σ := ∑ ℓ ∈ s, Real.log ℓ * (B.tauOver ℓ t S).toReal
  set R := FiniteLengthSystem.lg (S.map (toField t) : B.M.Sub κ) * (c + sharpLoss F) +
      2 * (mg (Fintype.card ι + Fintype.card κ) + (Fintype.card ι + Fintype.card κ) * (1 + Real.log D))
  have key : 2 * D * (d.deg Y / (2 * D) - d.deg (planePart built e (S ⊓ PP.Sub.comap (toField t) ⊥)) / (2 * D) -
      d.deg (planePart built e (S.map (toField t))) / (2 * D) + σ) ≤ 2 * D * R := by
    have e1 : 2 * D * (d.deg Y / (2 * D) - d.deg (planePart built e (S ⊓ PP.Sub.comap (toField t) ⊥)) / (2 * D) -
        d.deg (planePart built e (S.map (toField t))) / (2 * D) + σ) = d.deg Y -
        d.deg (planePart built e (S ⊓ PP.Sub.comap (toField t) ⊥)) -
        d.deg (planePart built e (S.map (toField t))) + 2 * D * σ := by
      field_simp
    rw [e1]
    have eR : 2 * D * R = 2 * D * FiniteLengthSystem.lg (S.map (toField t) : B.M.Sub κ) * (c + sharpLoss F) +
        2 * (2 * D * (mg (Fintype.card ι + Fintype.card κ) +
          (Fintype.card ι + Fintype.card κ) * (1 + Real.log D))) := by
      ring
    rw [eR]
    linarith
  exact le_of_mul_le_mul_left key (by positivity)

end SharpDegreeProof

end AbcNumberFields.DegreeFree
