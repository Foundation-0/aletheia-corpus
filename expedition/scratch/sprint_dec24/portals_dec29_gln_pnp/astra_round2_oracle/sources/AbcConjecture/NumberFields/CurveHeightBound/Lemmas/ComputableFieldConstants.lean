import AbcConjecture.NumberFields.CurveHeightBound.FromIntegralPoint
import AbcConjecture.NumberFields.UniformInequality.ComputableConstants

namespace AbcNumberFields.D

section
variable {α : Type} [Primcodable α] {f g : α → ℕ}

private theorem computable_sub (hf : Computable f) (hg : Computable g) : Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem primrec_factorial : Primrec Nat.factorial :=
  (Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.factorial_succ, ← ih]

private theorem computable_factorial_comp (hf : Computable f) : Computable fun a => (f a).factorial :=
  primrec_factorial.to_comp.comp hf
end

private theorem ha : Computable fun q : ℕ × ℕ × ℕ => q.1 := Computable.fst
private theorem hN : Computable fun q : ℕ × ℕ × ℕ => q.2.1 := Computable.fst.comp Computable.snd
private theorem hd : Computable fun q : ℕ × ℕ × ℕ => q.2.2 := Computable.snd.comp Computable.snd

private theorem c_n0 : Computable fun q : ℕ × ℕ × ℕ => n0 q.1 q.2.1 := by
  unfold n0 TT
  exact computable_add₂ (computable_mul₃ (computable_mul₃ (computable_mul₃ (computable_const₂ 8) ha) (cpow hN (computable_const₂ 2))) (computable_add₂ (computable_mul₃ ha hN) (computable_const₂ 2)))
    (computable_mul₃ (computable_mul₃ (computable_const₂ 2) ha) (computable_sub hN (computable_const₂ 1)))

private theorem c_resultantSizeConst : Computable fun q : ℕ × ℕ × ℕ => resultantSizeConst q.1 q.2.1 q.2.2 := by
  unfold resultantSizeConst
  exact computable_add₂ (computable_mul₃ (computable_factorial_comp hN) (cpow (computable_mul₃ (computable_mul₃ (computable_add₂ hN (computable_const₂ 1)) (computable_add₂ hN (computable_const₂ 2)))
    (cpow (computable_add₂ (computable_mul₃ ha hN) (computable_const₂ 1)) (computable_const₂ 2))) (computable_mul₃ hN (computable_add₂ hN (computable_const₂ 1))))) (computable_mul₃ hN (computable_add₂ hN (computable_const₂ 1)))

private theorem c_modelShift : Computable fun q : ℕ × ℕ × ℕ => modelShift q.1 q.2.1 q.2.2 := by
  unfold modelShift
  exact computable_add₂ hd (computable_mul₃ hN (computable_mul₃ ha (computable_sub hN (computable_const₂ 1))))

private theorem c_modelSize : Computable fun q : ℕ × ℕ × ℕ => modelSize q.1 q.2.1 q.2.2 := by
  unfold modelSize
  exact computable_mul₃ (computable_add₂ (computable_mul₃ ha hN) (computable_const₂ 2)) (computable_add₂ (computable_add₂ c_modelShift hd) (computable_const₂ 2))

private theorem c_sylvesterSize : Computable fun q : ℕ × ℕ × ℕ => sylvesterSize q.1 q.2.1 := by
  unfold sylvesterSize
  exact computable_add₂ (computable_mul₃ hN (computable_sub (computable_mul₃ ha hN) (computable_const₂ 1))) (computable_mul₃ hN (computable_mul₃ ha (computable_sub hN (computable_const₂ 1))))

private theorem c_irrSizeConst : Computable fun q : ℕ × ℕ × ℕ => irrSizeConst q.1 q.2.1 := by
  unfold irrSizeConst
  exact computable_mul₃ (computable_mul₃ (computable_const₂ 64) (cpow (computable_add₂ hN (computable_const₂ 1)) (computable_const₂ 6))) (cpow (computable_add₂ (computable_mul₃ ha hN) (computable_const₂ 1)) (computable_const₂ 4))

private theorem c_ruppertCols : Computable fun q : ℕ × ℕ × ℕ => ruppertCols q.1 q.2.1 := by
  unfold ruppertCols
  exact computable_add₂ (computable_mul₃ (computable_add₂ (computable_sub hN (computable_const₂ 1)) (computable_const₂ 1)) (computable_add₂ (computable_mul₃ ha hN) (computable_const₂ 1)))
    (computable_mul₃ (computable_add₂ (computable_mul₃ (computable_const₂ 2) hN) (computable_const₂ 1)) (computable_add₂ (computable_mul₃ (computable_mul₃ (computable_const₂ 2) ha) hN) (computable_const₂ 1)))

private theorem c_sylvesterCols : Computable fun q : ℕ × ℕ × ℕ => sylvesterCols q.1 q.2.1 := by
  unfold sylvesterCols
  exact computable_add₂ (computable_mul₃ (computable_add₂ (computable_sub hN (computable_const₂ 1)) (computable_const₂ 1)) (computable_add₂ (computable_mul₃ ha hN) (computable_const₂ 1)))
    (computable_mul₃ (computable_add₂ (computable_sub hN (computable_const₂ 1)) (computable_const₂ 1)) (computable_add₂ (computable_mul₃ ha hN) (computable_const₂ 1)))

private theorem c_irrConst : Computable fun q : ℕ × ℕ × ℕ => irrConst q.1 q.2.1 q.2.2 := by
  unfold irrConst
  have h3 : Computable fun q : ℕ × ℕ × ℕ => (3 * q.2.1 + 1) * (3 * q.1 * q.2.1 + 1) :=
    computable_mul₃ (computable_add₂ (computable_mul₃ (computable_const₂ 3) hN) (computable_const₂ 1)) (computable_add₂ (computable_mul₃ (computable_mul₃ (computable_const₂ 3) ha) hN) (computable_const₂ 1))
  have h2 : Computable fun q : ℕ × ℕ × ℕ => (2 * q.2.1 + 1) * (2 * q.1 * q.2.1 + 1) :=
    computable_mul₃ (computable_add₂ (computable_mul₃ (computable_const₂ 2) hN) (computable_const₂ 1)) (computable_add₂ (computable_mul₃ (computable_mul₃ (computable_const₂ 2) ha) hN) (computable_const₂ 1))
  exact computable_add₂ (computable_mul₃ (computable_mul₃ hd (computable_add₂ h3 c_ruppertCols)) (computable_add₂ (computable_add₂ (computable_add₂ c_irrSizeConst h3) c_ruppertCols) (computable_const₂ 3)))
    (computable_mul₃ (computable_mul₃ hd (computable_add₂ h2 c_sylvesterCols)) (computable_add₂ (computable_add₂ (computable_add₂ c_irrSizeConst h2) c_sylvesterCols) (computable_const₂ 3)))

theorem computable_fieldConst : CompFieldConst := by
  intro cq hcq
  have hr := c_resultantSizeConst
  have hm : Computable fun q : ℕ × ℕ × ℕ => modelConst resultantSizeConst q.1 q.2.1 q.2.2 := by
    unfold modelConst
    exact computable_add₂ (computable_add₂ (computable_add₂ (computable_mul₃ hr (computable_add₂ (computable_add₂ (computable_const₂ 1) hN) c_modelSize)) (computable_const₂ 1)) c_modelShift) c_modelSize
  have h1 : Computable fun q : ℕ × ℕ × ℕ =>
      integralModelConst (modelConst resultantSizeConst) cq q.1 q.2.1 q.2.2 := by
    unfold integralModelConst
    exact computable_add₂ hm (computable_mul₃ hcq (computable_add₂ hm (computable_const₂ 1)))
  have hg : Computable fun q : ℕ × ℕ × ℕ => gcdConst resultantSizeConst q.1 q.2.1 q.2.2 := by
    unfold gcdConst
    exact computable_mul₃ (computable_mul₃ hd (computable_add₂ (computable_mul₃ (computable_const₂ 2) c_sylvesterSize) (computable_const₂ 2)))
      (computable_add₂ (computable_add₂ (computable_mul₃ hr (computable_add₂ (computable_add₂ (computable_add₂ (computable_mul₃ ha hN) hN) ha) (computable_const₂ 6))) (computable_mul₃ (computable_const₂ 2) c_sylvesterSize)) (computable_const₂ 3))
  have h3 : Computable fun q : ℕ × ℕ × ℕ => dataConst (gcdConst resultantSizeConst) irrConst q.1 q.2.1 q.2.2 := by
    unfold dataConst
    exact computable_add₂ hg c_irrConst
  have h5 : Computable fun q : ℕ × ℕ × ℕ => pointConst resultantSizeConst q.1 q.2.1 q.2.2 := by
    unfold pointConst
    exact computable_mul₃ hd (computable_add₂ (computable_add₂ (computable_const₂ 1) (computable_mul₃ (computable_const₂ 4) (computable_mul₃ hN (computable_mul₃ ha (computable_sub hN (computable_const₂ 1))))))
      (computable_mul₃ (computable_const₂ 2) (computable_mul₃ hr (computable_add₂ hN (computable_const₂ 1)))))
  unfold fieldConstOfPointConst fieldConst
  exact computable_mul₃ (computable_mul₃ (computable_add₂ h1 (computable_const₂ 1)) (computable_add₂ (computable_add₂ h3 h5) (computable_const₂ 1))) (computable_add₂ (computable_mul₃ (computable_const₂ 4) c_n0) (computable_const₂ 4))

end AbcNumberFields.D
