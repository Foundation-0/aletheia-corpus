import AbcConjecture.NumberFields.CurveHeightBound.ComputableStatement

namespace AbcNumberFields.D

section
variable {α : Type} [Primcodable α]

theorem computable_kD {a N d : α → ℕ} (ha : Computable a) (hN : Computable N) (hd : Computable d) :
    Computable fun x => kD (a x) (N x) (d x) := by
  have hN1 : Computable fun x => N x - 1 := Primrec.nat_sub.to_comp.comp hN (computable_const₂ 1)
  have hT : Computable fun x => TT (a x) (N x) := by
    unfold TT
    exact computable_mul₃ (computable_mul₃ (computable_const₂ 8) ha) (cpow hN (computable_const₂ 2))
  have hn0 : Computable fun x => n0 (a x) (N x) := by
    unfold n0
    exact computable_add₂ (computable_mul₃ hT (computable_add₂ (computable_mul₃ ha hN) (computable_const₂ 2))) (computable_mul₃ (computable_mul₃ (computable_const₂ 2) ha) hN1)
  have hP : Computable fun x => kP (a x) (N x) := by
    unfold kP
    exact computable_add₂ (computable_add₂ hn0 (computable_mul₃ (computable_mul₃ (computable_const₂ 100) (cpow ha (computable_const₂ 2))) (cpow hN (computable_const₂ 4)))) (computable_const₂ 5)
  unfold kD
  exact computable_mul₃ (computable_mul₃ (computable_const₂ 2) (computable_add₂ hd (computable_const₂ 1))) hP

theorem c_AD {B integralCoordDegreeBound : ℕ → ℕ} {cD : ℕ → ℕ → ℕ → ℕ} (hB : Computable B) (hO : Computable integralCoordDegreeBound)
    (hcD : Computable (fun q : ℕ × ℕ × ℕ => cD q.1 q.2.1 q.2.2))
    {a N d : α → ℕ} (ha : Computable a) (hN : Computable N) (hd : Computable d) :
    Computable fun x => CurveBoundConstant B integralCoordDegreeBound cD (a x) (N x) (d x) := by
  have hs : Computable fun x => integralCoordDegreeBound (kD (a x) (N x) (d x)) := hO.comp (computable_kD ha hN hd)
  have hb : Computable fun x => B (integralCoordDegreeBound (kD (a x) (N x) (d x))) := hB.comp hs
  have hc : Computable fun x => cD (a x) (N x) (d x) := hcD.comp (ha.pair (hN.pair hd))
  unfold CurveBoundConstant
  exact computable_mul₃ hc (computable_add₂ (computable_add₂ hb (computable_mul₃ (computable_add₂ hb (computable_const₂ 1)) hs)) (computable_const₂ 1))

end

theorem curveHeightConstComputable_holds : CurveHeightConstComputable := fun _ _ _ hB hO hcD =>
  c_AD hB hO hcD Computable.fst (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)

end AbcNumberFields.D
