import AbcConjecture.NumberFields.AllDegrees.FieldExtension.ArithmeticDatum.Transfer

open scoped BigOperators ENNReal
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations NumberField Module UniformInequality

variable {A : Arith} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : PartitionModelExtensionParty A.toLeveledPartitionPartyModel 𝔽 ω) (ℓ : Nat.Primes) {T' : Closed}
  (h : IsPower (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]

def PartitionModelExtensionParty.barOver (ι : Type) [Fintype ι] : E.B.M.Sub ι →o T'.Sub ι where
  toFun S := (h.e ι).symm (A.bar ℓ (E.st.e ι S))
  monotone' _ _ hS := (h.e ι).symm.monotone ((A.bar ℓ).monotone (OrderHomClass.mono (E.st.e ι) hS))

namespace PartitionModelExtensionParty

@[simp] theorem e_barOver (S : E.B.M.Sub ι) : h.e ι (E.barOver ℓ h ι S) = A.bar ℓ (E.st.e ι S) :=
  (h.e ι).apply_symm_apply _

theorem barOver_pure (S : E.B.M.Sub ι) : T'.Pure (E.barOver ℓ h ι S) ∧ T'.rk (E.barOver ℓ h ι S) = FiniteLengthSystem.lg S := by
  refine ⟨(h.pure_iff _).2 (by rw [e_barOver]; exact (A.bar_pure ℓ _).1), ?_⟩
  have key := h.rk_e (E.barOver ℓ h ι S)
  rw [e_barOver, (A.bar_pure ℓ _).2, E.st.lg] at key
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  exact (mul_left_cancel₀ hd key).symm

theorem barOver_oplus (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.barOver ℓ h (ι ⊕ κ) (S.oplus S') = (E.barOver ℓ h ι S).oplus (E.barOver ℓ h κ S') := by
  apply (h.e (ι ⊕ κ)).injective
  rw [h.e_oplus, e_barOver, e_barOver, e_barOver, E.st.e_oplus, ← top_inf_eq ((E.st.e ι S).comap _),
    ← BarExtension.intCastMatrix_sel (R := ℚ), ← BarExtension.intCastMatrix_sel (R := ℚ), A.bar_comap, A.bar_comap,
    show A.bar ℓ ⊤ = _ from (A.bars ℓ).bar_top A.mass, inf_assoc]
  refine inf_eq_right.2 ?_
  rw [PP.Sub.le_def]
  intro x hx
  have h1 := (PP.Sub.mem_comap_selection_iff.1 hx.1)
  have h2 := (PP.Sub.mem_comap_selection_iff.1 hx.2)
  rw [PP.Sub.mem_pow]
  rintro ⟨j | j, m⟩
  · exact PP.Sub.mem_pow.1 ((A.bar_pure ℓ (E.st.e ι S)).1.2.1 h1) (j, m)
  · exact PP.Sub.mem_pow.1 ((A.bar_pure ℓ (E.st.e κ S')).1.2.1 h2) (j, m)

theorem barOver_comap (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.barOver ℓ h ι (S ⊓ S'.comap (intCastMatrix₂ 𝔽 t)) = E.barOver ℓ h ι S ⊓ (E.barOver ℓ h κ S').comap t := by
  apply (h.e ι).injective
  rw [e_barOver, map_inf, E.st.stableEmbed_comap_castMatrix, A.bar_comap, map_inf, h.comap, e_barOver, e_barOver]

theorem barOver_act (a : T'.Act (GG Name))
    (ha : ∀ g ι [Fintype ι] (S : T'.Sub ι), h.e ι (a.app g S) = (A.actT ℓ).app g (h.e ι S)) (g : GG Name) (ι : Type)
    [Fintype ι] (S : E.B.M.Sub ι) : a.app g (E.barOver ℓ h ι S) = E.barOver ℓ h ι ((E.B.act.hom g).app ι S) := by
  apply (h.e ι).injective
  rw [ha, e_barOver, e_barOver, A.actT_bar, E.act]

theorem finrank_mul_rel_barOver (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) :
    (finrank ℚ 𝔽 : ℝ≥0∞) * T'.rel (E.barOver ℓ h κ (S.map (intCastMatrix₂ 𝔽 t))) ((E.barOver ℓ h ι S).map t) =
      A.tauAtE ℓ (amplify (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S) := by
  have key := h.rel (E.barOver ℓ h κ (S.map (intCastMatrix₂ 𝔽 t))) ((E.barOver ℓ h ι S).map t)
  rw [Fintype.card_fin, e_barOver, h.map, e_barOver, E.st.stableEmbed_map_castMatrix] at key
  exact key

end PartitionModelExtensionParty
end AbcNumberFields.DegreeFree
