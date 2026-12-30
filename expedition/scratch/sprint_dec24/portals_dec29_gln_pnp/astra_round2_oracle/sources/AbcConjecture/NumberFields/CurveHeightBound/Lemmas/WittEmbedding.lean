import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.OneConjugateParts

noncomputable section
namespace AbcNumberFields.D
open Polynomial AbcFoundations.WittJets.WittPolynomials

theorem weight_mapDomain {σ τ M : Type} [AddCommMonoid M] (f : σ → τ) (w : τ → M) (u : σ →₀ ℕ) :
    Finsupp.weight w (u.mapDomain f) = Finsupp.weight (w ∘ f) u := by
  simp only [Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (fun i => zero_smul ℕ (w i)) (fun i c₁ c₂ => add_smul c₁ c₂ (w i))

theorem isWeightedHomogeneous_rename_xz {R : Type} [CommRing R] (a n : ℕ) {q : MvPolynomial (Fin 2) R}
    (hq : q.IsHomogeneous n) :
    (MvPolynomial.rename ![(0 : Fin 3), 2] q).IsWeightedHomogeneous (w3 a) n := by
  intro d hd
  obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hd
  have hw : w3 a ∘ ![(0 : Fin 3), 2] = 1 := by
    funext i
    fin_cases i <;> rfl
  rw [weight_mapDomain, ← hq hu, hw]

theorem toRel3_isWeightedHomogeneous {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : IsMonicWeightedForm a N G) : (toRel3 G).IsWeightedHomogeneous (w3 a) (a * N) := by
  rw [toRel3, Polynomial.eval₂_eq_sum_range, hG.deg]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hi : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h := (isWeightedHomogeneous_rename_xz a _ (hG.hom i hi)).mul
    ((MvPolynomial.isWeightedHomogeneous_X R (w3 a) (1 : Fin 3)).pow i)
  have e : a * (N - i) + i • w3 a 1 = a * N := by
    change a * (N - i) + i • a = a * N
    rw [smul_eq_mul, mul_comm i a, ← mul_add, Nat.sub_add_cancel hi]
  rw [e] at h
  exact h

theorem map_toRel3 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (toRel3 G) = toRel3 (G.map (MvPolynomial.map f)) := by
  simp only [toRel3]
  rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, MvPolynomial.map_X]
  congr 1
  refine RingHom.ext fun q => ?_
  simp [MvPolynomial.map_rename]

theorem rename_toRel3 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.rename xyz (toRel3 G) = toRel G := by
  simp only [toRel3, toRel]
  change (MvPolynomial.rename xyz).toRingHom (G.eval₂ _ _) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · refine RingHom.ext fun q => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_rename]
    have hx : xyz ∘ ![(0 : Fin 3), 2] = ![(0 : Fin 5), 2] := by
      funext i
      fin_cases i <;> rfl
    rw [hx]
  · simp [xyz]

section witt
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem map_wittEmbedding_eq_universalPoint (j : Fin 3) :
    WittVector.map (depthTwoEmbedding K).toRingHom (u3 p K j) = uni p depthTwo K (xyz j) := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff]
  match n with
  | 0 => simp [u3, uni, depthTwoEmbedding, depthTwoCoord]; exact MvPolynomial.rename_X _ _
  | 1 => simp [u3, uni, depthTwoEmbedding, depthTwoCoord]; exact MvPolynomial.rename_X _ _
  | n + 2 => simp [u3, uni]

theorem map_wittEmbedding_comp_map_C :
    (WittVector.map (depthTwoEmbedding K).toRingHom).comp (WittVector.map (MvPolynomial.C : K →+* B3 K)) =
      WittVector.map (p := p) (MvPolynomial.C : K →+* O K depthTwo) := by
  refine RingHom.ext fun x => WittVector.ext fun n => ?_
  simp [WittVector.map_coeff, depthTwoEmbedding]

theorem wittEmbedding_wittCoord_eq_coeff_relation (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K) (i : ℕ) :
    depthTwoEmbedding K (wG p K G i) = (universalPointRelations p K G m0 0).coeff i := by
  have h : depthTwoEmbedding K (wG p K G i) = (WittVector.map (depthTwoEmbedding K).toRingHom
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (u3 p K) (toRel3 G))).coeff i := by
    rw [WittVector.map_coeff]
    rfl
  have hu : WittVector.map (depthTwoEmbedding K).toRingHom ∘ u3 p K = uni p depthTwo K ∘ xyz :=
    funext fun j => map_wittEmbedding_eq_universalPoint j
  rw [h, MvPolynomial.eval₂_comp_left, map_wittEmbedding_comp_map_C, hu, universalPointRelations, ← MvPolynomial.eval₂_rename,
    rename_toRel3]
  rfl

theorem second_relation_coeff_zero (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K) :
    (universalPointRelations p K G m0 1).coeff 0 = MvPolynomial.C (wittReduction m0) -
      (MvPolynomial.X (depthTwoCoord 3 0) * MvPolynomial.X (depthTwoCoord 0 0) + MvPolynomial.X (depthTwoCoord 4 0) * MvPolynomial.X (depthTwoCoord 2 0)) := by
  have hc : ∀ x : WittVector p (O K depthTwo), x.coeff 0 = WittVector.constantCoeff x := fun _ => rfl
  have hr : rho G m0 1 = MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 := rfl
  rw [universalPointRelations, hr]
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
  rw [hc]
  simp only [map_sub, map_mul]
  simp only [← hc, WittVector.map_coeff]
  rw [sub_sub]
  rfl

omit [Fact p.Prime] in
theorem eval_wittEmbedding (ζ : Fin 5 → WittVector p K) (P : B3 K) :
    ev K depthTwo ζ (depthTwoEmbedding K P) = MvPolynomial.eval (firstTwoWittCoords ζ) P := by
  rw [ev, depthTwoEmbedding, MvPolynomial.aeval_rename]
  rfl

theorem truncate_eval_congr {R ι : Type} [CommRing R] (n : ℕ) (F : MvPolynomial ι (WittVector p R))
    (s t : ι → WittVector p R) (h : ∀ j, WittVector.truncate n (s j) = WittVector.truncate n (t j)) :
    WittVector.truncate n (MvPolynomial.eval s F) = WittVector.truncate n (MvPolynomial.eval t F) := by
  change WittVector.truncate n (MvPolynomial.eval₂ (RingHom.id _) s F) =
    WittVector.truncate n (MvPolynomial.eval₂ (RingHom.id _) t F)
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
  congr 1
  funext j
  exact h j

theorem eval_wittCoord_eq_zero (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K)
    (ζ : Fin 5 → WittVector p K) (hζ : MvPolynomial.eval ζ (rho G m0 0) = 0) (i : ℕ) (hi : i < 2) :
    MvPolynomial.eval (firstTwoWittCoords ζ) (wG p K G i) = 0 := by
  have h1 : (WittVector.map (MvPolynomial.eval (firstTwoWittCoords ζ))).comp (WittVector.map (MvPolynomial.C : K →+* B3 K)) =
      RingHom.id (WittVector p K) := by
    refine RingHom.ext fun x => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have e1 : MvPolynomial.eval (firstTwoWittCoords ζ) (wG p K G i) = (MvPolynomial.eval
      (fun j => WittVector.map (MvPolynomial.eval (firstTwoWittCoords ζ)) (u3 p K j)) (toRel3 G)).coeff i := by
    rw [wG, ← WittVector.map_coeff, MvPolynomial.eval₂_comp_left, h1]
    rfl
  have e2 : MvPolynomial.eval (ζ ∘ xyz) (toRel3 G) = 0 := by
    rw [← MvPolynomial.eval_rename, rename_toRel3]
    exact hζ
  have e3 := truncate_eval_congr 2 (toRel3 G)
    (fun j => WittVector.map (MvPolynomial.eval (firstTwoWittCoords ζ)) (u3 p K j)) (ζ ∘ xyz) fun j => by
      refine TruncatedWittVector.ext fun k => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      fin_cases k <;> simp [u3, firstTwoWittCoords]
  rw [e1, ← WittVector.coeff_truncate _ ⟨i, hi⟩, e3, e2, WittVector.coeff_truncate]
  exact WittVector.zero_coeff _ _ _
end witt

theorem weighted_normedDegree_coord_eq_weight_div (a p : ℕ) (hp : (p : ℝ) ≠ 0) (v : Fin 3 × Fin 2) :
    wt a (xyz v.1) * AbcFoundations.WittJets.WittPolynomials.dv p (depthTwoCoord (xyz v.1) v.2) = (w6 a p v : ℝ) / p := by
  obtain ⟨j, l⟩ := v
  fin_cases j <;> fin_cases l <;> simp [wt, w3, w6, xyz, depthTwoCoord, AbcFoundations.WittJets.WittPolynomials.dv] <;>
    field_simp

theorem normedDegree_coord_le_weight_div (a p : ℕ) (hp : (p : ℝ) ≠ 0) (ha : 1 ≤ a) (v : Fin 3 × Fin 2) :
    (1 : Fin 5 → ℝ) (xyz v.1) * AbcFoundations.WittJets.WittPolynomials.dv p (depthTwoCoord (xyz v.1) v.2) ≤
      (w6 a p v : ℝ) / p := by
  rw [← weighted_normedDegree_coord_eq_weight_div a p hp v, Pi.one_apply]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold AbcFoundations.WittJets.WittPolynomials.dv; positivity)
  obtain ⟨j, l⟩ := v
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  fin_cases j <;> simp [wt, xyz, ha']

theorem wittEmbedding_mem_weightedDegreeLE {a p : ℕ} [Fact p.Prime] {K : Type} [Field K] (ω : Fin 5 → ℝ)
    (hω : ∀ v : Fin 3 × Fin 2,
      ω (xyz v.1) * AbcFoundations.WittJets.WittPolynomials.dv p (depthTwoCoord (xyz v.1) v.2) ≤ (w6 a p v : ℝ) / p)
    {e : ℕ} {P : B3 K} (hP : P.IsWeightedHomogeneous (w6 a p) e) :
    depthTwoEmbedding K P ∈ weightedDegreeLE p depthTwo K ω ((e : ℝ) / p) := by
  rw [weightedDegreeLE, MvPolynomial.mem_restrictSupport_iff]
  intro m hm
  have hm' : (MvPolynomial.rename (fun v : Fin 3 × Fin 2 => depthTwoCoord (xyz v.1) v.2) P).coeff m ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hm'
  rw [Set.mem_ofPred_eq, AbcFoundations.WittJets.WittPolynomials.deg, weight_mapDomain, ← hP hu]
  simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul, Nat.cast_mul, nsmul_eq_mul,
    Finset.sum_div, Function.comp_apply]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hω v) (Nat.cast_nonneg _)

theorem bar_X_zero {p : ℕ} [Fact p.Prime] {K : Type} [Field K] :
    bar p depthTwo K (MvPolynomial.X 0) = depthTwoEmbedding K (MvPolynomial.X (0, 0)) ^ p := by
  rw [bar, MvPolynomial.aeval_X, depthTwoEmbedding, MvPolynomial.rename_X]
  simp [uni]
  rfl

theorem witt_embed : WittEmbed := by
  intro p _ K _ a N G m0 ζ hG
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact ⟨toRel3_isWeightedHomogeneous hG, map_toRel3 wittReduction G, fun i _ => wittEmbedding_wittCoord_eq_coeff_relation G m0 i,
    second_relation_coeff_zero G m0, eval_wittEmbedding ζ, fun h i hi => eval_wittCoord_eq_zero G m0 ζ h i hi,
    fun ha _ _ hP => ⟨wittEmbedding_mem_weightedDegreeLE _ (fun v => (weighted_normedDegree_coord_eq_weight_div a p hp v).le) hP,
      wittEmbedding_mem_weightedDegreeLE _ (normedDegree_coord_le_weight_div a p hp ha) hP⟩, bar_X_zero⟩

end AbcNumberFields.D
