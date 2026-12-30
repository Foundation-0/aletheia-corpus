import AbcConjecture.NumberFields.AllDegrees.FieldExtension.ArithmeticDatum.Bars

open scoped BigOperators ENNReal
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations NumberField Module UniformInequality

namespace IsPower
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {T T' : Closed} (h : IsPower T T' (Fin (finrank ℚ 𝔽)))
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def opOver (t : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) : T'.Sub κ := (h.e κ).symm ((h.e ι X).map (regular ω t))

theorem opOver_castMatrix (t : Matrix κ ι ℤ) (X : T'.Sub ι) : h.opOver ω (intCastMatrix₂ (𝓞 𝔽) t) X = X.map t := by
  have hc : intCastMatrix₂ ℤ (amplify (Fin (finrank ℚ 𝔽)) t) = amplify (Fin (finrank ℚ 𝔽)) t := by
    ext k i
    simp
  rw [opOver, regular_castM, hc, ← h.map, OrderIso.symm_apply_apply]

theorem opOver_mul (t : Matrix μ κ (𝓞 𝔽)) (s : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.opOver ω (t * s) X = h.opOver ω t (h.opOver ω s X) := by
  rw [opOver, opOver, opOver, OrderIso.apply_symm_apply, PP.Sub.map_map, regular_mul]

theorem opOver_sup (t : Matrix κ ι (𝓞 𝔽)) (X X' : T'.Sub ι) :
    h.opOver ω t (X ⊔ X') = h.opOver ω t X ⊔ h.opOver ω t X' := by
  rw [opOver, opOver, opOver, (h.e ι).map_sup, PP.Sub.map_sup, (h.e κ).symm.map_sup]

theorem opOver_add (t t' : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.opOver ω (t + t') X ≤ h.opOver ω t X ⊔ h.opOver ω t' X := by
  rw [opOver, opOver, opOver, ← (h.e κ).symm.map_sup, (h.e κ).symm.le_iff_le, regular_add]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := PP.Sub.mem_map.1 hy
  let _ : Module ℤ T.W := T.mod
  rw [act_add]
  exact add_mem (PP.Sub.le_def.1 le_sup_left (PP.Sub.mem_map.2 ⟨x, hx, rfl⟩))
    (PP.Sub.le_def.1 le_sup_right (PP.Sub.mem_map.2 ⟨x, hx, rfl⟩))

end IsPower

namespace PartitionModelExtensionParty
variable {A : Arith} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : PartitionModelExtensionParty A.toLeveledPartitionPartyModel 𝔽 ω) (ℓ : Nat.Primes) {T' : Closed}
  (h : IsPower (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem opOver_barOver_le (t : Matrix κ ι (𝓞 𝔽)) (S : E.B.M.Sub ι) :
    h.opOver ω t (E.barOver ℓ h ι S) ≤ E.barOver ℓ h κ (S.map (toField t)) := by
  change (h.e κ).symm ((h.e ι (E.barOver ℓ h ι S)).map (regular ω t)) ≤
    (h.e κ).symm (A.bar ℓ (E.st.e κ (S.map (toField t))))
  rw [e_barOver, (h.e κ).symm.le_iff_le, E.st.map, regular_toField E.b_eq]
  exact A.bar_map ℓ _ _

end PartitionModelExtensionParty
end AbcNumberFields.DegreeFree
