/- Reading edition
Proves the countable finiteness statement by combining domination of Ackermann iterates
with a definability witness and bounded enumeration data.
-/

import P.Vojta.P.PrependedSequenceCodeFacts
noncomputable section
namespace ArithmeticCore.Vojta
open V.SchemeSetting2 SearchHeights2 Encodable PrependFacts

theorem countable_finiteness_statement_holds : CountableFinitenessStatement := by
  intro _T S L hGerm13 D Γ R hR
  obtain ⟨G, hGBound, hGerm13⟩ := hGerm13
  obtain ⟨W, hWSpec, hL⟩ := L
  obtain ⟨B, relationDegreeBound, hPowFour, hB⟩ := hWSpec
  have hT : IsDefinableValue (Γ.adjoinCoordinates fun _ => Unit) fun _ x => x.2 () := (D.var (Γ := Γ) fun _ => Unit).pullback4 (Hom.identity4 (Γ.adjoinCoordinates fun _ => Unit)) fun _ => ()
  obtain ⟨c, hcSpec, hc⟩ := hR _ (Hom.adjoinProj Γ fun _ => Unit) _ hT
  refine ⟨fun π => B (G (c π)), (ShiftChainCondition.of_computable relationDegreeBound).comp (hGBound.comp hcSpec), fun π x hx => ?_⟩
  obtain ⟨R', ⟨E, v, hE, hRE⟩, hR'⟩ := hc π
  obtain ⟨y, hy⟩ := Γ.ex π x
  let w : ℕ → Option ℕ := fun i => match v i with
    | none => none
    | some (Sum.inl _) => some (i + 1)
    | some (Sum.inr _) => some 0
  obtain ⟨E', hOrder, hO⟩ := hGerm13.order ℕ (fun z => HasAuxiliarySolution E fun i => (w i).elim 0 z) (fun k => min k (c π)) (c π)
    ⟨E, w, hE, fun _ => Iff.rfl⟩ fun k => min_le_right k (c π)
  let x' : ℕ → ℂ := fun k => match v k with
    | some (Sum.inl u) => y u
    | _ => 0
  have key : ∀ t, R π x t ↔ HasAuxiliarySolution E' (prepend t x') := by
    intro t
    refine (hR' (x, fun _ => t) (Sum.elim y fun _ => t) ⟨by rw [Sum.elim_comp_inl]; exact hy, by
      rw [Sum.elim_comp_inr]⟩).trans ?_
    rw [hRE, ← hO]
    refine satisfies_congr_prefix S fun i hi => ?_
    rcases hvi3 : v i with _ | u | u
    · simp [w, hvi3]
    · have h1 : min (i + 1) (c π) = i + 1 := min_eq_left (by omega)
      simp [w, x', hvi3, h1, prepend_succ2]
    · simp [w, hvi3, prepend_zero2]
  obtain ⟨p, hp, hpEval, hpEq⟩ := hL E' x'
  have hEncodeLe : encode p ≤ B (G (c π)) := hp.trans ((hB _ : W _ ≤ B _).trans (hPowFour hOrder))
  obtain ⟨hfin, hcard⟩ := finite_roots_of_nonvanishing S p x' hpEval
  rcases hpEq with h1 | h1
  · have hsub : {t | R π x t} ⊆ {t | p.val (prepend t x') = 0} := fun t ht => h1 t ((key t).1 ht)
    exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans (hcard.trans hEncodeLe)⟩
  · have hsub : {t | R π x t}ᶜ ⊆ {t | p.val (prepend t x') = 0} := fun t ht => h1 t fun h => ht ((key t).2 h)
    exact absurd (by simpa using hx.union (hfin.subset hsub).countable) not_countable_complex

end ArithmeticCore.Vojta
