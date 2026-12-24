import ExactObstructions.Chirality.Boundary
namespace ExactObstructions.Chirality
open Lean.Grind ExactMatrix ExactMatrix.Mat
/-- Two three-cycles on the first four letters identify the diagonal and
off-diagonal entries separately. Moving the fifth letter fixes their ratio. -/
theorem invariant_form {K : Type} [Field K] (G : Mat K 4 4)
    (h : ∀ g, Even g → (stdRep K g)ᵀ * (G * stdRep K g) = G) :
    G = scale (G 0 1) (form K) := by
  have e (g : Perm 5) (i j : Fin 4) : stdRep K g i j =
      (if i.castSucc = g j.castSucc then 1 else 0) - (if i.castSucc = g 4 then 1 else 0) := by
    change (intL K * (permMat K g * intB K)) i j = _
    rw [mul_apply, sum_congr (g := fun q => if q = i.castSucc then
      (permMat K g * intB K) q j else 0) fun q => by unfold intL; split <;> split <;> grind,
      sum_pick, mul_apply]
    have hj : j.castSucc ≠ 4 := (show ∀ j : Fin 4, j.castSucc ≠ 4 by decide) j
    rw [sum_congr (g := fun q => (if q = j.castSucc then permMat K g i.castSucc q else 0) -
        (if q = 4 then permMat K g i.castSucc q else 0)) fun q => by
          unfold intB; split <;> split <;> grind, sum_sub, sum_pick, sum_pick]
    rfl
  have a := h (nbr 0 * nbr 1) (by decide)
  have b := h (nbr 1 * nbr 2) (by decide)
  have c := h (nbr 2 * nbr 3) (by decide)
  have a00 := congrFun (congrFun a 0) 0
  have a01 := congrFun (congrFun a 0) 1
  have a02 := congrFun (congrFun a 0) 2
  have a03 := congrFun (congrFun a 0) 3
  have a10 := congrFun (congrFun a 1) 0
  have a11 := congrFun (congrFun a 1) 1
  have a12 := congrFun (congrFun a 1) 2
  have a13 := congrFun (congrFun a 1) 3
  have a20 := congrFun (congrFun a 2) 0
  have a21 := congrFun (congrFun a 2) 1
  have a22 := congrFun (congrFun a 2) 2
  have a23 := congrFun (congrFun a 2) 3
  have a30 := congrFun (congrFun a 3) 0
  have a31 := congrFun (congrFun a 3) 1
  have a32 := congrFun (congrFun a 3) 2
  have b01 := congrFun (congrFun b 0) 1
  have b02 := congrFun (congrFun b 0) 2
  have b03 := congrFun (congrFun b 0) 3
  have b10 := congrFun (congrFun b 1) 0
  have b11 := congrFun (congrFun b 1) 1
  have b12 := congrFun (congrFun b 1) 2
  have b13 := congrFun (congrFun b 1) 3
  have b20 := congrFun (congrFun b 2) 0
  have b21 := congrFun (congrFun b 2) 1
  have b22 := congrFun (congrFun b 2) 2
  have b23 := congrFun (congrFun b 2) 3
  have b30 := congrFun (congrFun b 3) 0
  have b31 := congrFun (congrFun b 3) 1
  have b32 := congrFun (congrFun b 3) 2
  have b33 := congrFun (congrFun b 3) 3
  have c00 := congrFun (congrFun c 0) 0
  clear h a b c
  simp [mul_apply, tr_apply, sum, e, nbr, nbrFun] at *
  apply Mat.ext; intro i j
  match i with
  | 0 | 1 | 2 | 3 => match j with
    | 0 | 1 | 2 | 3 => simp [scale_apply, form] <;> grind
