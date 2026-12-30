import AbcConjecture.NumberFields.RootDiscriminantBound.Degree
import AbcConjecture.NumberFields.AllDegrees.FieldExtension.ArithmeticDatum.ScalarLength

open scoped BigOperators ENNReal
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations NumberField Module UniformInequality

private theorem length_ext_eq {A : Arith} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : PartitionModelExtensionParty A.toLeveledPartitionPartyModel 𝔽 ω) (U : A.M.Sub Unit) :
    FiniteLengthSystem.lg (E.ext Unit U) = FiniteLengthSystem.lg U := by
  have key := E.st.lg (E.ext Unit U)
  rw [E.e_ext, FiniteLengthSystem.length_pi₂, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  exact (mul_left_cancel₀ hd key).symm

theorem powersOf : PowersOf := by
  intro power act A 𝔽 _ _ ω E words scalar redLength redLaws redSum
  have : Nonempty (Fin (finrank ℚ 𝔽)) := ⟨⟨0, Module.finrank_pos⟩⟩
  choose T' hT' using fun ℓ : Nat.Primes => power (A.pl ℓ).T (Fin (finrank ℚ 𝔽))
  let h : ∀ ℓ, IsPower (A.pl ℓ).T (T' ℓ) (Fin (finrank ℚ 𝔽)) := fun ℓ => (hT' ℓ).some
  choose a ha using fun ℓ => act (A.pl ℓ).T (T' ℓ) (Fin (finrank ℚ 𝔽)) (h ℓ) (A.actT ℓ)
  have ext_length : ∀ U, FiniteLengthSystem.lg (E.ext Unit U) = FiniteLengthSystem.lg U := length_ext_eq E
  refine ⟨{ toLeveledPartitionPartyModel := E.B
            pl := fun ℓ => Place.ofBar (T' ℓ) E.B.mass (E.barOver ℓ (h ℓ) Unit)
              (fun S => (E.barOver_pure ℓ (h ℓ) S).1) (fun S => (E.barOver_pure ℓ (h ℓ) S).2.trans (FiniteLengthSystem.val_eq_length S).symm)
            B_univ := fun _ => rfl
            ell := fun ℓ => (h ℓ).atPrime (A.atPrime ℓ)
            bar := fun ℓ ι _ => E.barOver ℓ (h ℓ) ι
            bar_unit := fun _ _ => rfl
            bar_pure := fun ℓ _ _ S => E.barOver_pure ℓ (h ℓ) S
            bar_oplus := fun ℓ _ _ _ _ S S' => E.barOver_oplus ℓ (h ℓ) S S'
            bar_comap := fun ℓ _ _ _ _ t S S' => E.barOver_comap ℓ (h ℓ) t S S'
            actT := a
            actT_bar := fun ℓ g ι _ S => E.barOver_act ℓ (h ℓ) (a ℓ) (ha ℓ) g ι S
            op := fun ℓ _ _ _ _ t X => (h ℓ).opOver ω t X
            op_int := fun ℓ _ _ _ _ t X => (h ℓ).opOver_castMatrix ω t X
            op_mul := fun ℓ _ _ _ _ _ _ t s X => (h ℓ).opOver_mul ω t s X
            op_sup := fun ℓ _ _ _ _ t X X' => (h ℓ).opOver_sup ω t X X'
            op_add := fun ℓ _ _ _ _ t t' X => (h ℓ).opOver_add ω t t' X
            bar_op := fun ℓ _ _ _ _ t S => E.opOver_barOver_le ℓ (h ℓ) t S
            rel_scalar := fun ℓ b S hb => E.rel_barOver_opOver ℓ (h ℓ) scalar b S hb
            red := fun π ι _ => ⟨fun S => E.red π S, fun _ _ hS =>
              PP.Sub.map_mono _ ((A.red π.1).monotone (OrderHomClass.mono (E.st.e ι) hS))⟩
            reduction_length := fun π ι _ S => redLength π ι S
            red_act := fun π g ι _ S => (redLaws π).1 g ι S
            red_oplus := fun π ι κ _ _ S S' => (redLaws π).2.1 ι κ S S'
            red_op := fun π ι κ _ _ t S => (redLaws π).2.2.1 ι κ t S
            red_map := fun P s ι κ _ _ t S =>
              (redSum P s ι κ t S).trans_eq (E.finrank_mul_rel_barOver P (h P) t S).symm
            ext := E.ext Unit
            ext_length := ext_length
            ext_top := RkLat.eq_top_of_val (((ext_length ⊤).trans A.mass).trans E.B.mass.symm).ge
            ext_word := fun U hU => words.2.1 Unit U hU
            red_ext := fun π U => (redLaws π).2.2.2 U },
    ⟨{ toIsBuiltOn := ⟨E.b, E.b_eq, E.st, E.act, words.1, E.e_ext Unit,
          fun ℓ _ _ _ _ t S => E.finrank_mul_rel_barOver ℓ (h ℓ) t S⟩
       pow := h
       e_bar := fun ℓ _ _ S => E.e_barOver ℓ (h ℓ) S
       e_op := fun ℓ _ _ _ _ t X => OrderIso.apply_symm_apply _ _ }⟩⟩

end AbcNumberFields.DegreeFree
