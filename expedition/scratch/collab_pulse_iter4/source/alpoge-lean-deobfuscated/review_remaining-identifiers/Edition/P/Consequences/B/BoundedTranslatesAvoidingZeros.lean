/- Reading edition
Combines bounded specialization with polynomial nonvanishing on integer grids to construct
finitely many translates avoiding a prescribed zero locus under arithmetic conjugation.
-/

module
public import P.Consequences.N.NonvanishingWitnessPolynomials
public import P.Consequences.S.SpecialisationTestPolynomials
public import P.Consequences.E.EmbeddedGeneratorIndependence
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
namespace BoundedTranslatesFromSpecialisation
open MvPolynomial ArithmeticCore.V.Vojta

def auxiliarySizeBound (G : ℕ → ℕ) (g : ℕ) : ℕ := G^[20] (g + (g + 1) * (g + 1) + 1) + G (g + g) + g + g

theorem translate_grid_growth_bounds {G G' : ℕ → ℕ} (h : IteratedLift 1 G G') (g : ℕ) :
    (auxiliarySizeBound G g + 1) ^ g ≤ G' g ∧ G (auxiliarySizeBound G g) ≤ G' g := by
  obtain ⟨hlt, -, -, hmono, hBounded, hLowerG, -⟩ := growth_closure_properties_hold G h.1
  have up : ∀ {x i j : ℕ}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun hx hij => hx.trans (hmono _ _ _ _ hij le_rfl)
  have h0 : g ≤ G^[0] g := le_rfl
  have h1 : 1 ≤ G^[1] g := by have := hlt g; simp only [Function.iterate_one]; omega
  have a1 : g + 1 ≤ G^[2] g := (hBounded 1 g g 1 (up h0 (by omega)) h1).1
  have a2 : (g + 1) * (g + 1) ≤ G^[3] g := (hBounded 2 g _ _ a1 a1).2.1
  have a3 : g + (g + 1) * (g + 1) ≤ G^[4] g := (hBounded 3 g _ _ (up h0 (by omega)) a2).1
  have hSqLe : g + (g + 1) * (g + 1) + 1 ≤ G^[5] g := (hBounded 4 g _ _ a3 (up h1 (by omega))).1
  have hIterTwenty : G^[20] (g + (g + 1) * (g + 1) + 1) ≤ G^[25] g := by
    calc _ ≤ G^[20] (G^[5] g) := hmono 20 20 _ _ le_rfl hSqLe
      _ = G^[25] g := by rw [← Function.iterate_add_apply]
  have hDoubleLe : g + g ≤ G^[1] g := (hBounded 0 g g g h0 h0).1
  have hGDouble : G (g + g) ≤ G^[2] g := (hBounded 1 g (g + g) (g + g) hDoubleLe hDoubleLe).2.2.2.2.2
  have c1 : auxiliarySizeBound G g ≤ G^[28] g := by
    have s1 := (hBounded 25 g _ _ hIterTwenty (up hGDouble (by omega))).1
    have s2 := (hBounded 26 g _ _ s1 (up h0 (by omega))).1
    exact (hBounded 27 g _ _ s2 (up h0 (by omega))).1
  have c2 : auxiliarySizeBound G g + 1 ≤ G^[29] g := (hBounded 28 g _ _ c1 (up h1 (by omega))).1
  have hPowLe : (auxiliarySizeBound G g + 1) ^ g ≤ G^[30] g := (hBounded 29 g _ _ c2 (up h0 (by omega))).2.2.1
  have hGLeIter : G (auxiliarySizeBound G g) ≤ G^[29] g := (hBounded 28 g _ _ c1 c1).2.2.2.2.2
  have hj : G^[30] g ≤ G' g := by
    have hThirtyLe : 30 ≤ G^[99] g := le_trans (by norm_num) ((hLowerG g).trans (hmono 3 99 g g (by norm_num) le_rfl))
    have hGTwo := h.2 g
    simp only [Function.iterate_one, jump2] at hGTwo
    exact (hmono 30 (G^[99] g) g g hThirtyLe le_rfl).trans hGTwo
  exact ⟨hPowLe.trans hj, hGLeIter.trans ((hmono 29 30 g g (by omega) le_rfl).trans hj)⟩

theorem exceptional_mono {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : Exceptional2 e t) (he : e ≤ e') :
    Exceptional2 e' t := by
  obtain ⟨H, hH, ⟨hd, hs⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans he, hs.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, hz⟩

theorem exists_nat_grid_eval_ne_zero {E T : Type} [Field E] [CharZero E] [Fintype T] {H : MvPolynomial T E} (hH : H ≠ 0)
    {D : ℕ} (hD : H.totalDegree ≤ D) : ∃ c : T → ℕ, (∀ i, c i ≤ D) ∧ eval (fun i => (c i : E)) H ≠ 0 := by
  classical
  by_contra! imported_bound_spec
  refine hH (eq_zero_of_eval_zero_at_prod_finset H (fun _ => (Finset.range (D + 1)).image (Nat.cast : ℕ → E))
    (fun i => ?_) fun x hx => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree H i).trans hD)
  · choose c hc hcx using fun i => Finset.mem_image.1 (hx i)
    have : x = fun i => (c i : E) := funext fun i => (hcx i).symm
    rw [this]
    exact imported_bound_spec c fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (hc i))

theorem total_degree_map_le5 {R R' σ : Type} [CommSemiring R] [CommSemiring R'] (f : R →+* R')
    (p : MvPolynomial σ R) : (map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)

theorem eval_natCast_map_int {E T : Type} [CommRing E] (c : T → ℕ) (a : MvPolynomial T ℤ) :
    eval (fun i => (c i : E)) (map (Int.castRingHom E) a) = ((eval (fun i => (c i : ℤ)) a : ℤ) : E) := by
  induction a using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem exists_point_of_chart_specialisation (S : ProductCompatibility) {K₀ Ω : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] [Field Ω] [Algebra K₀ Ω] [Algebra S.E Ω] [IsScalarTower S.E K₀ Ω]
    {chartIndex4 : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K₀} (hζ : S.ω.InChart2 chartIndex4 ζ) {T : Finset (Fin (S.r + 1))}
    {c : T → ℕ} {w : Fin (S.r + 1) → S.E}
    (h : SpecializesPolynomialRelations S.E (Sum.elim (fun t : T => algebraMap K₀ Ω (ζ t)) fun l => algebraMap K₀ Ω (ζ l))
      (Sum.elim (fun i => (c i : S.E)) w)) :
    ∃ s : S.G.RationalPoint2 S.E, s.Has2 w ∧ w chartIndex4 = 1 ∧ ∀ t : T, w t = c t := by
  have h1 : w chartIndex4 = 1 := by
    have := h (X (Sum.inr chartIndex4) - 1) (by simp [hζ.2.1])
    simpa [sub_eq_zero] using this
  have hT : ∀ t : T, w t = c t := fun t => by
    have := h (X (Sum.inr (t : Fin (S.r + 1))) - X (Sum.inl t)) (by simp)
    simpa [sub_eq_zero] using this
  have hρ : ∀ i, aeval w (S.ρ i) = 0 := fun i => by
    have := h (rename Sum.inr (map (algebraMap S.k S.E) (S.ρ i))) (by
      rw [aeval_rename]
      change aeval (algebraMap K₀ Ω ∘ ζ) _ = 0
      rw [aeval_algebraMap_apply, aeval_map_algebraMap, hζ.2.2 i, map_zero])
    rwa [aeval_rename, show (Sum.elim (fun i => (c i : S.E)) w ∘ Sum.inr) = w from rfl,
      aeval_map_algebraMap] at this
  obtain ⟨s, hs⟩ := importedLogForms.RationalPoint2.exists_point_of_equations (ω := S.ω) S.homogeneous hρ ⟨chartIndex4, hζ.1, by rw [h1]; exact one_ne_zero⟩
  exact ⟨s, hs, h1, hT⟩

end BoundedTranslatesFromSpecialisation

open BoundedTranslatesFromSpecialisation MvPolynomial ArithmeticCore.V.Vojta

theorem bounded_translates_of_specialisation : BoundedTranslatesFromSpecialisation := by
  intro G G' hIterLift hT hG S g θ hS K₀ _ _ _ _ Z chartIndex4 ζ T₀ hChartData hloc q hq hSupport
  classical
  obtain ⟨hInChart, hZHasCoords, hind, hsize⟩ := hChartData
  have hr : S.r + 1 ≤ g := by obtain ⟨_, ⟨-, -, -, hr, -⟩, -⟩ := hS; exact hr
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap S.E K₀).injective
  let Ω := AlgebraicClosure K₀
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K₀ Ω).injective
  obtain ⟨hIndAux, hSizeAux, hsz'⟩ := algIndependent_rat_embedded S (Ω := Ω) hind hsize
  have hT₀ : T₀.card ≤ S.r + 1 := by simpa using Finset.card_le_univ T₀
  obtain ⟨a, ha0, haDeg, haSpec8⟩ := hG (g + g) Ω S.E Empty T₀ (Fin (S.r + 1)) (fun i => i.elim)
    (fun t : T₀ => algebraMap K₀ Ω (ζ t)) (fun l => algebraMap K₀ Ω (ζ l)) (by simp; omega) hIndAux hSizeAux
    (fun l => exceptional_mono (hsz' l) (by omega))
  set D := auxiliarySizeBound G g with hDEq12
  have hDoubleLeD : g + g ≤ D := by simp only [hDEq12, auxiliarySizeBound]; omega
  have hGLeD : G (g + g) ≤ D := by simp only [hDEq12, auxiliarySizeBound]; omega
  set aMapped : MvPolynomial T₀ S.E := map (Int.castRingHom S.E) a with hPolyEq8
  have hPolyNeZero5 : aMapped ≠ 0 := by
    rw [hPolyEq8, Ne, ← map_zero (map (Int.castRingHom S.E) : MvPolynomial T₀ ℤ →+* _)]
    exact fun h => ha0 (map_injective _ (Int.castRingHom S.E).injective_int h)
  have hPolyDegree2 : aMapped.totalDegree ≤ D := ((total_degree_map_le5 _ _).trans haDeg).trans hGLeD
  have hEvalCast : ∀ c : T₀ → ℕ, eval (fun i => (c i : S.E)) aMapped = ((eval (fun i => (c i : ℤ)) a : ℤ) : S.E) := by
    intro c
    rw [hPolyEq8]
    exact eval_natCast_map_int c a
  obtain ⟨c₀, hcZeroBound, hc₀⟩ := exists_nat_grid_eval_ne_zero hPolyNeZero5 hPolyDegree2
  have hEvalNeZero : eval (fun i => (c₀ i : ℤ)) a ≠ 0 := fun h => hc₀ (by rw [hEvalCast, h, Int.cast_zero])
  let cc : (T₀ → Fin (D + 1)) → T₀ → ℕ := fun c =>
    if eval (fun i => ((c i : ℕ) : ℤ)) a ≠ 0 then fun i => c i else c₀
  have hcc : ∀ c, (∀ i, cc c i ≤ D) ∧ eval (fun i => (cc c i : ℤ)) a ≠ 0 := by
    intro c
    by_cases h : eval (fun i => ((c i : ℕ) : ℤ)) a ≠ 0
    · simp only [cc, if_pos h]; exact ⟨fun i => Nat.lt_succ_iff.1 (c i).2, h⟩
    · simp only [cc, if_neg h]; exact ⟨hcZeroBound, hEvalNeZero⟩
  choose w hwSpec13 hwBound6 using fun c => haSpec8 D (cc c) hDoubleLeD (hcc c).1 (hcc c).2
  choose s hs hw1 hwEqOnT0 using fun c => exists_point_of_chart_specialisation S (Ω := Ω) hInChart (hwBound6 c)
  let e := (Fintype.equivFin (T₀ → Fin (D + 1))).symm
  refine ⟨Fintype.card (T₀ → Fin (D + 1)), fun j => s (e j), fun j => w (e j), ?_, fun j => ⟨hs (e j), fun l =>
    exceptional_mono (exceptional_of_algOfSize_empty (hwSpec13 (e j) l)) (translate_grid_growth_bounds hIterLift g).2⟩, ?_⟩
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    exact (Nat.pow_le_pow_right (by omega) (hT₀.trans hr)).trans (translate_grid_growth_bounds hIterLift g).1
  intro M _ _ _ _ X
  obtain ⟨P, hPdeg, hPRoot, hPAux⟩ := exists_translate_test_polynomial S hS hInChart hZHasCoords hloc hq hSupport X
  obtain ⟨H, hHNeZero, hHDeg, hHSpec12⟩ := exists_nonvanishing_witness hIterLift.1 hT.1 ζ T₀ (by simpa using hr) hind hsize P hPdeg hPRoot
  have hDegLe : (H * aMapped).totalDegree ≤ D := by
    refine (totalDegree_mul _ _).trans ?_
    have hA : aMapped.totalDegree ≤ G (g + g) := (total_degree_map_le5 (Int.castRingHom S.E) a).trans haDeg
    have hDDef2 : D = G^[20] (g + (g + 1) * (g + 1) + 1) + G (g + g) + g + g := rfl
    omega
  obtain ⟨c, hcSpec, hc⟩ := exists_nat_grid_eval_ne_zero (mul_ne_zero hHNeZero hPolyNeZero5) hDegLe
  rw [eval_mul] at hc
  have hca : eval (fun i => (c i : ℤ)) a ≠ 0 := fun h => (right_ne_zero_of_mul hc) (by rw [hEvalCast, h, Int.cast_zero])
  refine ⟨e.symm fun i => ⟨c i, Nat.lt_succ_of_le (hcSpec i)⟩, fun τ => ?_⟩
  simp only [Equiv.apply_symm_apply]
  set c' : T₀ → Fin (D + 1) := fun i => ⟨c i, Nat.lt_succ_of_le (hcSpec i)⟩ with hc'
  have hccEq : cc c' = c := by simp only [cc, hc']; rw [if_pos hca]
  have hActHom : (S.act2 τ (s c')).Has2 fun l => τ (w c' l) := S.G.map_has_coords S.homogeneous (τ : S.E →ₐ[S.k] S.E) (hs c')
  have hτ1 : τ (w c' chartIndex4) = 1 := by rw [hw1, map_one]
  have hActMem : Z.Specialises2 S.E (S.act2 τ (s c')) := by
    have : S.act2 τ (s c') ∈ S.specialisations Z := hloc ▸ Set.mem_univ _
    exact this
  have hspec : SpecializesPolynomialRelations S.E ζ fun l => τ (w c' l) := (importedLogForms.RationalPoint2.specialises_iff_normalized_aeval hZHasCoords hActHom hInChart.2.1 hτ1).1 hActMem
  have hHEvalNe : aeval (fun t : T₀ => τ (w c' t)) H ≠ 0 := by
    have : (fun t : T₀ => τ (w c' t)) = fun i => (c i : S.E) := by
      funext t; rw [hwEqOnT0, hccEq, map_natCast]
    rw [this]
    exact left_ne_zero_of_mul hc
  exact hPAux _ _ hActHom hτ1 (hHSpec12 S.E _ hspec hHEvalNe)

end ArithmeticResults.LogCotangent2
