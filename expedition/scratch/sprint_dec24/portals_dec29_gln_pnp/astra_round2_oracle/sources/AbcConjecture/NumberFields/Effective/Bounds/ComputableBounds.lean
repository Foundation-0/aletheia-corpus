import AbcConjecture.NumberFields.Effective.Bounds.StatementComputable
import AbcConjecture.NumberFields.UniformInequality.ComputableConstants

namespace AbcNumberFields.E.Bounds
open AbcNumberFields AbcNumberFields.UniformInequality

theorem computableCertificateBound_holds : ComputableCertificateBound := fun _ _ s _ _ hm hk =>
  have cl := computable_lN s (Computable.fst (α := ℕ) (β := ℕ)) Computable.snd
  computable_kA s Computable.fst (c_rN Computable.fst Computable.snd) cl (hm.comp cl) (hk.comp cl)

theorem computableAbcBound_holds : ComputableAbcBound := fun _ _ _ _ _ hc hJ hQ => computable_aN hc Computable.fst Computable.snd hJ hQ

theorem compSzO : CompSzO := fun _ _ =>
  computable_mul₃ (computable_mul₃ (computable_const₂ 32) (cpow (computable_add₂ Computable.id (computable_const₂ 1)) (computable_const₂ 2)))
    (computable_add₂ (computable_add₂ (computable_mul₃ (computable_mul₃ (computable_const₂ 128) (cpow (computable_add₂ Computable.id (computable_const₂ 2)) (computable_const₂ 2)))
      (cpow (computable_add₂ Computable.id (computable_const₂ 2)) (computable_const₂ 5))) (computable_mul₃ (computable_const₂ 16) (cpow (computable_add₂ Computable.id (computable_const₂ 2)) (computable_const₂ 5))))
      (computable_mul₃ (computable_const₂ 16) (cpow (computable_add₂ Computable.id (computable_const₂ 1)) (computable_const₂ 3))))

theorem compSzC : CompSzC := fun _ _ =>
  cpow (computable_const₂ 2) (cpow (computable_const₂ 2) (cpow (computable_const₂ 2) (computable_add₂ Computable.id (computable_const₂ 4))))

theorem computableFieldConstant_holds : ComputableFieldConstant := fun _ _ =>
  computable_mul₃ (computable_const₂ 100) (computable_add₂ (computable_mul₃ (computable_const₂ 100) (cpow (computable_add₂ Computable.fst (computable_const₂ 1)) (computable_const₂ 3)))
    (computable_mul₃ (computable_add₂ Computable.fst (computable_const₂ 1)) (cpow Computable.snd (computable_const₂ 4))))

end AbcNumberFields.E.Bounds
