import AbcConjecture.NumberFields.RootDiscriminantBound.Degree.SharpDegree.PlanePairs

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations NumberField Module UniformInequality

namespace SharpDegreeProof

variable {A : Arith} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : ArithOver A F} (built : IsBuiltOn (ω := ω) B) (e : Basis (Plane F) ℤ (𝓞 F × 𝓞 F)) {ι κ : Type} [Fintype ι]
  [Fintype κ]

theorem tauAtE_planePart (ℓ : Nat.Primes) (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    A.tauAtE ℓ (planeMatrix e t) (planePart built e S) = 2 * A.tauAtE ℓ (regular ω t) (built.st.e ι S) := by
  classical
  have hV : planeChangeInv ω e ι * planeChange ω e ι = 1 := planeChangeInv_mul ω e
  have hV' : planeChange ω e ι * planeChangeInv ω e ι = 1 := planeChange_mul_planeChangeInv ω e
  have hVk : planeChangeInv ω e κ * planeChange ω e κ = 1 := planeChangeInv_mul ω e
  have qV : intCastMatrix₂ ℚ (planeChangeInv ω e ι) * intCastMatrix₂ ℚ (planeChange ω e ι) = 1 := by
    rw [← IntegerMatrixVolume.cast_mul, hV, IntegerMatrixVolume.cast_one]
  have qV' : intCastMatrix₂ ℚ (planeChange ω e ι) * intCastMatrix₂ ℚ (planeChangeInv ω e ι) = 1 := by
    rw [← IntegerMatrixVolume.cast_mul, hV', IntegerMatrixVolume.cast_one]
  have qVk : intCastMatrix₂ ℚ (planeChangeInv ω e κ) * intCastMatrix₂ ℚ (planeChange ω e κ) = 1 := by
    rw [← IntegerMatrixVolume.cast_mul, hVk, IntegerMatrixVolume.cast_one]
  have hc := planeChange_mul_fromBlocks ω e t
  set Z := Arith.subDirectSum (built.st.e ι S) (built.st.e ι S)
  have ha := Arith.tauAtE_mul ℓ (planeMatrix e t) (planeChange ω e ι) Z
  have hb := Arith.tauAtE_mul ℓ (planeChange ω e κ) (Matrix.fromBlocks (regular ω t) 0 0 (regular ω t)) Z
  rw [Arith.tauAtE_split ℓ hV, add_zero] at ha
  rw [Arith.tauAtE_split ℓ hVk, zero_add] at hb
  have hkb : Arith.ker (planeChange ω e κ) (Arith.img (Matrix.fromBlocks (regular ω t) 0 0 (regular ω t)) Z) = ⊥ := by
    rw [Arith.ker, PP.Sub.ker_eq_bot qVk, inf_bot_eq]
  rw [hkb, Arith.bar_bot, (A.pl ℓ).T.rel_of_le bot_le, add_zero, hc] at hb
  have hka : Arith.ker (planeMatrix e t) (Arith.img (planeChange ω e ι) Z) =
      Arith.img (planeChange ω e ι) (Arith.ker (planeMatrix e t * planeChange ω e ι) Z) := by
    rw [Arith.img, Arith.img, PP.Sub.map_eq_comap qV' qV, PP.Sub.map_eq_comap qV' qV, Arith.ker, Arith.ker,
      PP.Sub.comap_inf, PP.Sub.comap_comap, IntegerMatrixVolume.cast_mul, Matrix.mul_assoc, qV', Matrix.mul_one]
  rw [hka, Arith.bar_img_split ℓ hV, (A.pl ℓ).T.rel_of_le le_rfl, add_zero] at ha
  show A.tauAtE ℓ (planeMatrix e t) (Arith.img (planeChange ω e ι) Z) = _
  rw [← ha, hb, Arith.tauAtE_fromBlocks_osum, two_mul]

theorem tauAtE_amplify_planePart (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    A.tauAtE ℓ (amplify (Plane F) t) (planePart built e S) = 2 * finrank ℚ F * B.tauAtE ℓ t S := by
  have h := tauAtE_planePart built e ℓ (intCastMatrix₂ (𝓞 F) t) S
  rw [planeMatrix_castMatrix_eq_amplify, regular_castMatrix_eq_amplify, ← built.tau ℓ ι κ t S] at h
  rw [h, mul_assoc]

omit built e in
theorem finrank_mul_tauOver (pw : IsBuiltOnPowers (ω := ω) B) (ℓ : Nat.Primes) (t : Matrix κ ι (𝓞 F))
    (S : B.M.Sub ι) : (finrank ℚ F : ℝ≥0∞) * B.tauOver ℓ t S = A.tauAtE ℓ (regular ω t) (pw.st.e ι S) := by
  have hp := (pw.pow ℓ).rel (B.bar ℓ (S.map (toField t))) (B.op ℓ t (B.bar ℓ S))
  rw [Fintype.card_fin, pw.e_bar, pw.e_op, pw.e_bar, pw.st.map, DegreeOverProof.regular_toField ω pw.b_eq] at hp
  exact hp

end SharpDegreeProof

end AbcNumberFields.DegreeFree
