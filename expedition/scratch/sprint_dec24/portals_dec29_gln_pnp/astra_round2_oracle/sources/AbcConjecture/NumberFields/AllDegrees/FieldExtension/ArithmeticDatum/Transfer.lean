import AbcConjecture.NumberFields.AllDegrees.FieldExtension.ArithmeticDatum.RegularRepresentation

open scoped BigOperators ENNReal
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations NumberField Module UniformInequality

section Selections
variable {n ι κ : Type} [Fintype n] [DecidableEq n]

private theorem regular_selection_eq {𝔽 : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (f : κ → ι) :
    regular b (sel 𝔽 f) = sel ℚ (Prod.map f (id : n → n)) := by
  ext k i
  by_cases h1 : i.1 = f k.1 <;> by_cases h2 : k.2 = i.2 <;>
    simp [regular, sel, Matrix.one_apply, Prod.ext_iff, h1, h2, eq_comm]

end Selections

namespace IsPower
variable {T T' : Closed} {n : Type} [Fintype n] [DecidableEq n] (h : IsPower T T' n) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem pure_iff (S : T'.Sub ι) : T'.Pure S ↔ T.Pure (h.e ι S) := by
  unfold Closed.Pure
  rw [← h.mem, ← h.o ι, (h.e ι).le_iff_le]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun t => imp_congr_right fun _ => ?_))
  rw [← h.pw, ← h.pw, ← (h.e ι).map_inf, (h.e ι).injective.eq_iff]

theorem rk_e (S : T'.Sub ι) : T.rk (h.e ι S) = Fintype.card n * T'.rk S := by
  unfold Closed.rk
  rw [← h.o ι, ← h.pw, ← h.rel, ENNReal.toReal_mul, ENNReal.toReal_natCast]

include h in
theorem atPrime {ℓ : ℕ} (hT : T.AtPrime ℓ) : T'.AtPrime ℓ := by
  intro ι _ _ S hS q hq
  apply (h.e ι).injective
  rw [h.map, amplify_smul_one, h.pw]
  exact hT _ ((h.mem S).1 hS) q hq

theorem e_oplus (S : T'.Sub ι) (S' : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.oplus S') = (h.e ι S).comap (sel ℤ (Prod.map Sum.inl (id : n → n))) ⊓
      (h.e κ S').comap (sel ℤ (Prod.map Sum.inr (id : n → n))) := by
  rw [PP.Sub.oplus_eq, (h.e _).map_inf, h.comap, h.comap, amplify_sel, amplify_sel]

theorem e_o : h.e Unit T'.o = T.o.pow (Unit × n) := by
  simpa only [PP.Sub.pow_unit] using h.o Unit

end IsPower

namespace IsStablePart
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽} {M : FiniteLengthSystem.{0} ℚ}
  {N : FiniteLengthSystem.{0} 𝔽} (st : IsStablePart b M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem e_oplus (S : N.Sub ι) (S' : N.Sub κ) :
    st.e (ι ⊕ κ) (S.oplus S') = (st.e ι S).comap (sel ℚ (Prod.map Sum.inl (id : n → n))) ⊓
      (st.e κ S').comap (sel ℚ (Prod.map Sum.inr (id : n → n))) := by
  rw [PP.Sub.oplus_eq, map_inf, st.comap, st.comap, regular_selection_eq, regular_selection_eq]

theorem stableEmbed_map_castMatrix (t : Matrix κ ι ℤ) (S : N.Sub ι) :
    st.e κ (S.map (intCastMatrix₂ 𝔽 t)) = (st.e ι S).map (intCastMatrix₂ ℚ (amplify n t)) := by
  rw [st.map, regular_castM]

theorem stableEmbed_comap_castMatrix (t : Matrix κ ι ℤ) (S : N.Sub κ) :
    st.e ι (S.comap (intCastMatrix₂ 𝔽 t)) = (st.e κ S).comap (intCastMatrix₂ ℚ (amplify n t)) := by
  rw [st.comap, regular_castM]

end IsStablePart

theorem map_smul_one_eq {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {ι : Type} [Fintype ι] [DecidableEq ι] {a : K}
    (ha : a ≠ 0) (S : M.Sub ι) : S.map (a • (1 : Matrix ι ι K)) = S := by
  apply Subtype.ext
  rw [PP.Sub.coe_map, act_smul_eq, act_one_eq, Submodule.map_smul _ _ _ ha, Submodule.map_id]

end AbcNumberFields.DegreeFree
