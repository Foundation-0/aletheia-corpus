/- Reading edition
For a curve of large enough degree and a finite set of places where a given section
attains the divisor bound, selects small integer combinations giving a separating plane
chart with good reduction at all those places.
-/

module
public import P.Arithmetic.C.ChartPoleDivisorsAndDerivativeSections
public import P.Arithmetic.S.SmallIntegerCombinationsAvoidSubspaces
public import P.Arithmetic.F.FieldGenerationBySeparatedPoint
public import P.Arithmetic.G.GoodReductionAtSimplePoint
public import P.AdditionalResults.D.DimensionDropAtTwoPoints

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [hasGraphSizeBound k L]

theorem exists_separating_chart_good_at_places {io : Type} [Fintype io] {A : Divisor3 k L} {n n₀ c : ℕ} (hA : A.degree = n)
    (hg : 2 * genus2 k L + 1 ≤ n) (hc : NonzeroNatCastsThrough k c) (hSizeLe27 : n₀ * n + n ≤ c) {e : io → L}
    (he : Submodule.span k (Set.range e) = riemannRochSpace A) (T : Finset (Place2 k L)) (hT : T.Nonempty)
    (hcard : T.card ≤ n₀) {s₀ : L} (hs₀ : s₀ ∈ riemannRochSpace A) (hex : ∀ P ∈ T, AttainsDivisorBound A s₀ P) :
    ∃ (la₁ la₂ : io → Fin (c + 1)) (G : k[X][Y]),
      IsSeparatingPlaneChart A ![s₀, evalLinearForm e la₁, evalLinearForm e la₂] G ∧
        ∀ P ∈ T, IsRegularChartAt (evalLinearForm e la₁ / s₀) (evalLinearForm e la₂ / s₀) G P := by
  classical
  have hDegGe : 2 * (genus2 k L : ℤ) + 1 ≤ A.degree := by rw [hA]; exact_mod_cast hg
  obtain ⟨P₀, hP₀⟩ := hT
  have hs0 : s₀ ≠ 0 := (hex P₀ hP₀).ne_zero_of_ne_zero
  have hmem : ∀ la : io → Fin (c + 1), evalLinearForm e la ∈ riemannRochSpace A := fun la => he ▸ evalLinearForm_mem_span e la
  have hlt : ∀ {P : Place2 k L} {f : L}, AttainsDivisorBound A s₀ P → P.1 f < 1 →
      P.1 (f * s₀) < WithZero.exp (A P) := fun h hf => by
    rw [map_mul, h]
    exact mul_lt_of_lt_one_left (zero_lt_iff.2 WithZero.exp_ne_zero) hf
  have hle : ∀ {P : Place2 k L} {t : L}, AttainsDivisorBound A s₀ P → t ∈ riemannRochSpace A → P.1 (t / s₀) ≤ 1 := by
    intro P t h ht
    have := mem_riemann_roch_iff_valuation_le.1 ht P
    rw [← h, ← div_mul_cancel₀ t hs0, map_mul] at this
    exact (mul_le_iff_le_one_left (zero_lt_iff.2 (by rw [h]; exact WithZero.exp_ne_zero))).1 this
  have hsub : ∀ {D : Divisor3 k L} {P : Place2 k L} {f : L}, f ∈ riemannRochSpace D → P.1 f < WithZero.exp (D P) →
      f ∈ riemannRochSpace (D - point2 P) := fun hf h => by
    by_contra h'
    exact h.ne ((nonvanishing_iff_not_mem_sub_point hf).2 h')
  have hSubFactor : ∀ (t : L) (b : k), t - b • s₀ = (t / s₀ - algebraMap k L b) * s₀ := fun t b => by
    rw [Algebra.smul_def, sub_mul, div_mul_cancel₀ t hs0]
  have hSmulMem : ∀ b : k, b • s₀ ∈ (k ∙ s₀) := fun b =>
    Submodule.smul_mem _ b (Submodule.mem_span_singleton_self s₀)
  have hsup : ∀ P Q : Place2 k L, ¬riemannRochSpace A ≤ (k ∙ s₀) ⊔ riemannRochSpace (A - point2 P - point2 Q) := fun P Q h => by
    have h1 := Submodule.finrank_mono h
    have h2 := Submodule.finrank_add_le_finrank_add_finrank (k ∙ s₀) (riemannRochSpace (A - point2 P - point2 Q))
    have h3 := dimension_sub_two_points hDegGe P Q
    rw [finrank_span_singleton hs0] at h2
    unfold divisorSpaceDimension at h3
    omega
  have hNotLe : ∀ Q : Place2 k L, ¬riemannRochSpace A ≤ riemannRochSpace (A - point2 Q) := fun Q h => by
    have h1 := Submodule.finrank_mono h
    have hQ : (point2 Q : Divisor3 k L).degree = 1 := Finsupp.degree_single Q 1
    have h2 := riemann_roch_eq_of_degree_ge (D := A) (by omega)
    have h3 := riemann_roch_eq_of_degree_ge (D := A - point2 Q) (by rw [map_sub]; omega)
    rw [map_sub] at h3
    unfold divisorSpaceDimension at h2 h3
    omega
  obtain ⟨Z₀, hZeroSet3, hZCard⟩ := exists_zero_set_card_le_degree hs₀ hs0
  have hn₀ : n₀ ≤ n₀ * n := Nat.le_mul_of_pos_right n₀ (by omega)
  obtain ⟨la₁, hLa⟩ := exists_evalLinearForm_avoiding hc e (Z₀.disjSum T)
    (by rw [Finset.card_disjSum]; omega)
    (Sum.elim (fun Q => riemannRochSpace (A - point2 Q)) fun P => (k ∙ s₀) ⊔ riemannRochSpace (A - point2 P - point2 P))
    (by rintro (Q | P) - <;> rw [he]; exacts [hNotLe Q, hsup P P])
  set s₁ := evalLinearForm e la₁
  have hNotMemSup : ∀ P ∈ T, s₁ ∉ (k ∙ s₀) ⊔ riemannRochSpace (A - point2 P - point2 P) := fun P hP =>
    hLa (.inr P) (Finset.inr_mem_disjSum.2 hP)
  have hAttains : ∀ P, AttainsDivisorBound A s₀ P ∨ AttainsDivisorBound A s₁ P := fun P => by
    by_cases h : AttainsDivisorBound A s₀ P
    · exact .inl h
    · exact .inr ((nonvanishing_iff_not_mem_sub_point (hmem la₁)).2
        (hLa (.inl P) (Finset.inl_mem_disjSum.2 ((hZCard P).2 h))))
  set a : Place2 k L → k := fun P => P.ev (s₁ / s₀)
  have hd : ∀ P, s₁ - a P • s₀ ∈ riemannRochSpace A := fun P => sub_mem (hmem la₁) (Submodule.smul_mem _ _ hs₀)
  have hSubNe : ∀ P ∈ T, s₁ - a P • s₀ ≠ 0 := fun P hP h => hNotMemSup P hP <| by
    rw [sub_eq_zero.1 h]
    exact Submodule.mem_sup_left (hSmulMem _)
  have hx1 : ∀ P ∈ T, P.ord2 (s₁ / s₀ - algebraMap k L (a P)) = 1 := fun P hP => by
    have hValLt : P.1 (s₁ - a P • s₀) < WithZero.exp (A P) := by
      rw [hSubFactor]
      exact hlt (hex P hP) (P.valuation_sub_ev_lt_one (hle (hex P hP) (hmem la₁)))
    have hnot : s₁ - a P • s₀ ∉ riemannRochSpace (A - point2 P - point2 P) := fun h => hNotMemSup P hP <|
      Submodule.mem_sup.2 ⟨_, hSmulMem (a P), _, h, add_sub_cancel _ _⟩
    have h := (nonvanishing_iff_order_eq (hSubNe P hP)).1 (valuation_eq_of_mem_not_mem_sub_point (hsub (hd P) hValLt) hnot)
    have hDivSubNe : s₁ / s₀ - algebraMap k L (a P) ≠ 0 := fun h' => hSubNe P hP (by rw [hSubFactor, h', zero_mul])
    rw [hSubFactor, P.order_mul3 hDivSubNe hs0, (nonvanishing_iff_order_eq hs0).1 (hex P hP)] at h
    simp at h
    omega
  have : ∀ P, ∃ Z : Finset (Place2 k L), P ∈ T →
      (Z.card : ℤ) ≤ A.degree ∧ ∀ Q, Q ∈ Z ↔ ¬AttainsDivisorBound A (s₁ - a P • s₀) Q := fun P =>
    if hP : P ∈ T then (exists_zero_set_card_le_degree (hd P) (hSubNe P hP)).imp fun _ hZ _ => hZ
    else ⟨∅, fun h => (hP h).elim⟩
  choose Z hZ using this
  obtain ⟨la₂, hLambdaSpec4⟩ := exists_evalLinearForm_avoiding hc e (T.sigma Z)
    (by
      have h := Finset.sum_le_card_nsmul T (fun P => (Z P).card) n fun P hP => by
        have := (hZ P hP).1; omega
      rw [Finset.card_sigma]
      have := Nat.mul_le_mul_right n hcard
      rw [smul_eq_mul] at h
      omega)
    (fun j => (k ∙ s₀) ⊔ riemannRochSpace (A - point2 j.1 - point2 j.2)) fun j _ => by rw [he]; exact hsup _ _
  set s₂ := evalLinearForm e la₂
  set b : Place2 k L → k := fun P => P.ev (s₂ / s₀)
  have hy1 : ∀ P ∈ T, P.1 (s₂ / s₀ - algebraMap k L (b P)) < 1 := fun P hP =>
    P.valuation_sub_ev_lt_one (hle (hex P hP) (hmem la₂))
  have hsep : ∀ P ∈ T, ∀ Q : Place2 k L, Q.1 (s₁ / s₀ - algebraMap k L (a P)) < 1 →
      Q.1 (s₂ / s₀ - algebraMap k L (b P)) < 1 → Q = P := by
    intro P hP Q hx hy
    by_contra hQP
    have hAttainsQ : AttainsDivisorBound A s₀ Q := by
      rcases hAttains Q with h | h
      · exact h
      have hle₁ : Q.1 (s₁ / s₀) ≤ 1 := by
        rw [← sub_add_cancel (s₁ / s₀) (algebraMap k L (a P))]
        exact Q.1.map_add_le hx.le ((Q.order_nonneg_iff_valuation_le_one2 _).1 (Q.order_algebraMap _).ge)
      have : Q.1 s₁ ≤ Q.1 s₀ := by
        rw [← div_mul_cancel₀ s₁ hs0, map_mul]
        exact mul_le_of_le_one_left' hle₁
      exact le_antisymm (mem_riemann_roch_iff_valuation_le.1 hs₀ Q) (h.symm.trans_le this)
    have hQMem : Q ∈ Z P := ((hZ P hP).2 Q).2 fun h => (hlt hAttainsQ hx).ne (by rw [← hSubFactor]; exact h)
    refine hLambdaSpec4 ⟨P, Q⟩ (Finset.mem_sigma.2 ⟨hP, hQMem⟩) <|
      Submodule.mem_sup.2 ⟨_, hSmulMem (b P), _, ?_, add_sub_cancel _ _⟩
    have hP' := hsub (sub_mem (hmem la₂) (Submodule.smul_mem _ (b P) hs₀))
      (by rw [hSubFactor]; exact hlt (hex P hP) (hy1 P hP))
    refine hsub hP' ?_
    rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hQP, sub_zero, hSubFactor]
    exact hlt hAttainsQ hy
  have hX : chartX ![s₀, s₁, s₂] = s₁ / s₀ := rfl
  have hThree : BasePointFreeGeneratingTriple A ![s₀, s₁, s₂] :=
    { mem := fun i => by fin_cases i <;> simp [hs₀] <;> exact hmem _
      free := hAttains
      transcendental := transcendental_iff_not_constant.2 fun ⟨c', hc'⟩ => by
        have h := hx1 P₀ hP₀
        rw [← hX, ← hc', ← map_sub, Place2.order_algebraMap] at h
        exact zero_ne_one h
      heightBound22 := adjoin_pair_eq_top_of_simple_fiber  P₀ (hx1 P₀ hP₀) (hy1 P₀ hP₀) (hsep P₀ hP₀) }
  obtain ⟨G, hG⟩ := hThree.exists_chart_model (by
    rw [hA, Int.cast_natCast]
    exact hc n (by omega) (by omega))
  exact ⟨la₁, la₂, G, hG, fun P hP =>
    hG.isPlaneModel.good_reduction_of_unique_point P (hx1 P hP) (hy1 P hP) (hsep P hP)⟩

end ArithmeticCore.FrobeniusProjectiveFiltration
