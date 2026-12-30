import AbcConjecture.NumberFields.RootDiscriminantBound.Degree.SharpDegree.PlaneMatrix

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations NumberField Module UniformInequality

namespace SharpDegreeProof

private theorem oplus_comap {R : Type} [CommRing R] {M : PP.{0} R} {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ]
    [Fintype ι'] [Fintype κ'] (a : Matrix κ ι R) (a' : Matrix κ' ι' R) (X : M.Sub κ) (X' : M.Sub κ') :
    (X.comap a).oplus (X'.comap a') = PP.Sub.comap (Matrix.fromBlocks a 0 0 a') (X.oplus X') :=
  PP.Sub.ext fun x => by
    simp only [PP.Sub.mem_oplus, PP.Sub.mem_comap, act_fromBlocks, act_zero, add_zero, zero_add]
    rfl

variable {A : Arith} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : ArithOver A F} (built : IsBuiltOn (ω := ω) B) (e : Basis (Plane F) ℤ (𝓞 F × 𝓞 F)) {ι κ : Type} [Fintype ι]
  [Fintype κ]

def planePart (S : B.M.Sub ι) : A.M.Sub (ι × Plane F) :=
  Arith.img (planeChange ω e ι) (Arith.subDirectSum (built.st.e ι S) (built.st.e ι S))

omit [Fintype κ] in
private theorem comap_planeChange_bot :
    PP.Sub.comap (intCastMatrix₂ ℚ (planeChange ω e ι)) (⊥ : A.M.Sub (ι × Plane F)) = ⊥ := by
  classical
  exact PP.Sub.ker_eq_bot (by rw [← IntegerMatrixVolume.cast_mul, planeChangeInv_mul, IntegerMatrixVolume.cast_one])

omit [Fintype κ] in
private theorem map_planeChange (Z : A.M.Sub ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F)))) :
    PP.Sub.map (intCastMatrix₂ ℚ (planeChange ω e ι)) Z = PP.Sub.comap (intCastMatrix₂ ℚ (planeChangeInv ω e ι)) Z := by
  classical
  exact PP.Sub.map_eq_comap (by rw [← IntegerMatrixVolume.cast_mul, planeChange_mul_planeChangeInv, IntegerMatrixVolume.cast_one])
    (by rw [← IntegerMatrixVolume.cast_mul, planeChangeInv_mul, IntegerMatrixVolume.cast_one]) Z

private theorem osum_img_eq_img_fromBlocks {n : Type} [Fintype n] (t : Matrix κ (ι × n) ℤ) (X : A.M.Sub (ι × n)) :
    Arith.subDirectSum (Arith.img t X) (Arith.img t X) = Arith.img (Matrix.fromBlocks t 0 0 t) (Arith.subDirectSum X X) := by
  dsimp only [Arith.subDirectSum, Arith.img]
  rw [IntegerMatrixVolume.cast_fromBlocks, PP.Sub.map_fromBlocks]

theorem planePart_map_toField (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    planePart built e (S.map (toField t) : B.M.Sub κ) = Arith.img (planeMatrix e t) (planePart built e S) := by
  unfold planePart
  rw [built.st.map, DegreeOverProof.regular_toField ω built.b_eq, ← IntegerMatrixVolume.img_mul, ← planeChange_mul_fromBlocks,
    IntegerMatrixVolume.img_mul]
  exact congrArg _ (osum_img_eq_img_fromBlocks _ _)

theorem planePart_map_castMatrix (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    planePart built e (S.map (intCastMatrix₂ F t) : B.M.Sub κ) = Arith.img (amplify (Plane F) t) (planePart built e S) := by
  have h : (intCastMatrix₂ F t : Matrix κ ι F) = toField (intCastMatrix₂ (𝓞 F) t) := by ext; simp [toField, intCastMatrix₂]
  rw [h, planePart_map_toField, planeMatrix_castMatrix_eq_amplify]

theorem planePart_perm (f : ι ≃ κ) (S : B.M.Sub ι) :
    planePart built e (S.map (bijectionMatrix F f) : B.M.Sub κ) =
      Arith.perm (f.prodCongr (Equiv.refl (Plane F))) (planePart built e S) := by
  rw [← DegreeOverProof.castMatrix_permMatrix, planePart_map_castMatrix, DegreeOverProof.amplify_permMatrix, Arith.img,
    DegreeOverProof.castMatrix_permMatrix]

theorem planePart_comap_castMatrix (t : Matrix κ ι ℤ) (S : B.M.Sub κ) :
    planePart built e (S.comap (intCastMatrix₂ F t) : B.M.Sub ι) =
      PP.Sub.comap (intCastMatrix₂ ℚ (amplify (Plane F) t)) (planePart built e S) := by
  classical
  have hV := planeChange_mul_fromBlocks ω e (intCastMatrix₂ (𝓞 F) t)
  rw [regular_castMatrix_eq_amplify, planeMatrix_castMatrix_eq_amplify] at hV
  have hN : Matrix.fromBlocks (amplify (Fin (finrank ℚ F)) t) 0 0 (amplify (Fin (finrank ℚ F)) t) *
      planeChangeInv ω e ι = planeChangeInv ω e κ * amplify (Plane F) t := by
    calc _ = planeChangeInv ω e κ * (planeChange ω e κ * Matrix.fromBlocks (amplify (Fin (finrank ℚ F)) t) 0 0
            (amplify (Fin (finrank ℚ F)) t)) * planeChangeInv ω e ι := by
          rw [← Matrix.mul_assoc, planeChangeInv_mul, Matrix.one_mul]
      _ = planeChangeInv ω e κ * amplify (Plane F) t := by
          rw [hV, Matrix.mul_assoc, Matrix.mul_assoc, planeChange_mul_planeChangeInv, Matrix.mul_one]
  unfold planePart
  dsimp only [Arith.subDirectSum, Arith.img]
  rw [built.st.comap, DegreeOverProof.regular_castMatrix, oplus_comap, ← IntegerMatrixVolume.cast_fromBlocks, map_planeChange,
    map_planeChange, PP.Sub.comap_comap, PP.Sub.comap_comap, ← IntegerMatrixVolume.cast_mul, ← IntegerMatrixVolume.cast_mul, hN]

theorem planePart_ker (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    planePart built e (S ⊓ PP.Sub.comap (toField t) (⊥ : B.M.Sub κ)) =
      Arith.ker (planeMatrix e t) (planePart built e S) := by
  have hX : built.st.e ι (S ⊓ PP.Sub.comap (toField t) (⊥ : B.M.Sub κ)) =
      Arith.ker (regular ω t) (built.st.e ι S) := by
    rw [map_inf, built.st.comap, map_bot, DegreeOverProof.regular_toField ω built.b_eq]
    rfl
  have hZ : Arith.subDirectSum (Arith.ker (regular ω t) (built.st.e ι S)) (Arith.ker (regular ω t) (built.st.e ι S)) =
      Arith.ker (planeChange ω e κ * Matrix.fromBlocks (regular ω t) 0 0 (regular ω t))
        (Arith.subDirectSum (built.st.e ι S) (built.st.e ι S)) := by
    dsimp only [Arith.subDirectSum, Arith.ker]
    rw [IntegerMatrixVolume.cast_mul, ← PP.Sub.comap_comap, comap_planeChange_bot,
      IntegerMatrixVolume.cast_fromBlocks, IntegerMatrixVolume.ker_fromBlocks]
  unfold planePart
  rw [hX, hZ, planeChange_mul_fromBlocks, IntegerMatrixVolume.img_ker_mul]

theorem length_planePart (S : B.M.Sub ι) : FiniteLengthSystem.lg (planePart built e S) = 2 * (finrank ℚ F : ℝ) * FiniteLengthSystem.lg S := by
  have h := FiniteLengthSystem.length_eq_map_add_ker (intCastMatrix₂ ℚ (planeChange ω e ι)) (Arith.subDirectSum (built.st.e ι S) (built.st.e ι S))
  rw [comap_planeChange_bot, inf_bot_eq, FiniteLengthSystem.length_bot₂, add_zero, FiniteLengthSystem.length_oplus, built.st.lg,
    Fintype.card_fin] at h
  rw [planePart, Arith.img, ← h]
  ring

theorem word_planePart {S : B.M.Sub ι} (hS : B.Word S) : A.Word (planePart built e S) :=
  Arith.word_map _ (Arith.word_osum_of_word (built.word ι S hS) (built.word ι S hS))

end SharpDegreeProof

end AbcNumberFields.DegreeFree
