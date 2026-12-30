module

public import AbcConjecture.Foundations.HadamardValuedLattices.DefinableEndomorphisms.Rank
public import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationAction
import AbcConjecture.Foundations.Preliminaries.Filtrations.Associativity

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace AbcFoundations.DefinableEnd
universe u
open PP PP.Sub FiniteLengthSystem HCone

variable {R : Type} [CommRing R] {M : FiniteLengthSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem law2_powFiltration (x y : M.F) : Fil.law2 (powFiltration ι x) (powFiltration ι y) = (Fintype.card ι : ℝ≥0) • Fil.law2 x y :=
  Fil.jointLaw_unique _ _ fun a b => by
    rw [measureReal_nnreal_smul_apply, Fil.jointLaw_Ici_prod_Ici, powFiltration_step, powFiltration_step, ← pow_inf, val_eq_length, val_eq_length, length_pow₃,
      NNReal.coe_natCast]

theorem law_powFiltration (x : M.F) : (powFiltration ι x).law = (Fintype.card ι : ℝ≥0) • x.law := by
  rw [Fil.law, law2_powFiltration, Measure.map_smul _ (by fun_prop), Fil.law]

theorem powFiltration_box (x y : M.F) : powFiltration ι (x ⊞₂ y) = powFiltration ι x ⊞₂ powFiltration ι y := by
  have law : (powFiltration ι (x ⊞₂ y)).law = (powFiltration ι x ⊞₂ powFiltration ι y).law := by
    rw [law_powFiltration, Fil.law_box, Fil.law_box, law2_powFiltration, Measure.map_smul _ (by fun_prop)]
  ext1
  funext c
  refine (ValLat.eq_of_le_of_val_le ?_ (by rw [← Fil.law_Ici, ← Fil.law_Ici, law])).symm
  refine Fil.box_step_le (fun a b => ?_) c
  rw [powFiltration_step, powFiltration_step, powFiltration_step, ← pow_inf]
  exact pow_mono (Fil.inf_le_box_step x y a b)

theorem powFiltration_zero : powFiltration ι (0 : M.F) = 0 := by
  ext1
  funext a
  rw [powFiltration_step, Fil.zero_step, Fil.zero_step]
  split_ifs
  exacts [pow_top, pow_bot]

theorem opp_powFiltration {x x' : M.F} (h : Fil.Opp x x') : Fil.Opp (powFiltration ι x) (powFiltration ι x') := by
  rw [Fil.Opp, ← powFiltration_box, h, powFiltration_zero]

theorem powFiltration_unit (x : M.F) : powFiltration Unit x = x := Fil.ext (funext fun a => pow_unit (x.step a))

theorem exists_complementIdempotents {x x' : M.F} (h : Fil.Opp x x') : ∃ E : Set M.toPP.defEnd,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), Fil.KeepsSub (powFiltration ι x) (powFiltration ι x') S ↔ ∀ e ∈ E, S.mapEnd e ≤ S := by
  choose e he h₁ h₂ using fun a (ha : x.law {a} = 0) => exists_idem_of_isCompl (h.isCompl ha)
  have cut : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι) a ha,
      S.mapEnd (e a ha) ≤ S ↔ S = S ⊓ (powFiltration ι x).step a ⊔ S ⊓ (powFiltration ι x').step (-a) := fun ι _ S a ha => by
    rw [mapEnd_le_iff (he a ha), mapEnd_top_eq_pow, mapEnd_top_eq_pow (1 - e a ha), h₁, h₂, powFiltration_step, powFiltration_step]
  refine ⟨{f | ∃ a ha, e a ha = f}, fun ι _ S => ((opp_powFiltration h).keepsSub_iff S).trans ⟨?_, fun hS a ha => ?_⟩⟩
  · rintro hS _ ⟨a, ha, rfl⟩
    exact (cut ι S a ha).2 (hS a (by rw [law_powFiltration, Measure.smul_apply, ha, _root_.smul_zero]))
  · obtain _ | _ := isEmpty_or_nonempty ι
    · exact Subtype.ext (Subsingleton.elim _ _)
    · rw [law_powFiltration, Measure.smul_apply, smul_eq_zero] at ha
      have atom := ha.resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      exact (cut ι S a atom).1 (hS _ ⟨a, atom, rfl⟩)

theorem keepsSub_map {x x' : M.F} (h : Fil.Opp x x') (t : Matrix κ ι R) {S : M.Sub ι}
    (hS : Fil.KeepsSub (powFiltration ι x) (powFiltration ι x') S) : Fil.KeepsSub (powFiltration κ x) (powFiltration κ x') (S.map t) := by
  obtain ⟨E, hE⟩ := exists_complementIdempotents h
  refine (hE κ _).2 fun e he => ?_
  rw [mapEnd_map]
  exact Sub.map_mono t ((hE ι S).1 hS e he)

theorem keepsSub_comap {x x' : M.F} (h : Fil.Opp x x') (t : Matrix κ ι R) {S : M.Sub κ}
    (hS : Fil.KeepsSub (powFiltration κ x) (powFiltration κ x') S) : Fil.KeepsSub (powFiltration ι x) (powFiltration ι x') (S.comap t) := by
  obtain ⟨E, hE⟩ := exists_complementIdempotents h
  refine (hE ι _).2 fun e he => ?_
  rw [← map_le_iff, ← mapEnd_map]
  exact (mapEnd_mono e (map_comap_le t S)).trans ((hE κ S).1 hS e he)

theorem keepsSub_word {x x' : M.F} (h : Fil.Opp x x') {𝒰 : Set (M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, Fil.KeepsSub x x' U)
    {S : M.Sub ι} (hS : Word 𝒰 ι S) : Fil.KeepsSub (powFiltration ι x) (powFiltration ι x') S := by
  induction hS with
  | gen hU => rw [powFiltration_unit, powFiltration_unit]; exact h𝒰 _ hU
  | bot => exact (opp_powFiltration h).keepsSub_lattice.1
  | inf _ _ a b => exact (opp_powFiltration h).keepsSub_lattice.2.2.2.1 a b
  | sup _ _ a b => exact (opp_powFiltration h).keepsSub_lattice.2.2.1 a b
  | map t _ a => exact keepsSub_map h t a
  | comap t _ a => exact keepsSub_comap h t a

end AbcFoundations.DefinableEnd
