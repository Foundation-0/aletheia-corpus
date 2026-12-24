/- Reading edition
Constructs normalized ratio generators and valuation rings centered at maximal ideals,
then uses local invertibility to derive monomial models from Jacobian hypotheses.
-/

import P.GeometricBounds.M.MonomialChartsAndAnalyticSectionBounds
import P.GeometricBounds.V.ValuationInputsForSolutionCounting

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.MilnorWood2.Cone
open ArithmeticModel
open Hyperbolic2 (Dominates2)

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private def localizationSubalgebra (A : Subalgebra k K) (q : PrimeSpectrum A) : Subalgebra k K where
  carrier := localizationSet A q
  mul_mem' := by
    rintro x x' ⟨s, hs, h⟩ ⟨s', hs', h'⟩
    refine ⟨s * s', fun hm => (q.isPrime.mem_or_mem hm).elim hs hs', ?_⟩
    have e : ((s * s' : A) : K) * (x * x') = ((s : K) * x) * ((s' : K) * x') := by push_cast; ring
    rw [e]
    exact A.mul_mem h h'
  add_mem' := by
    rintro x x' ⟨s, hs, h⟩ ⟨s', hs', h'⟩
    refine ⟨s * s', fun hm => (q.isPrime.mem_or_mem hm).elim hs hs', ?_⟩
    have e : ((s * s' : A) : K) * (x + x') = (s' : K) * ((s : K) * x) + (s : K) * ((s' : K) * x') := by
      push_cast; ring
    rw [e]
    exact A.add_mem (A.mul_mem s'.2 h) (A.mul_mem s.2 h')
  algebraMap_mem' r :=
    ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simp⟩

private lemma mem_chart_local_of_mem {A : Subalgebra k K} {q : PrimeSpectrum A} {x : K} (hx : x ∈ A) :
    x ∈ localizationSubalgebra A q :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using hx⟩

private lemma exists_valuation_centered_at_maximal {A : Subalgebra k K} {q : PrimeSpectrum A}
    (hq : q.asIdeal.IsMaximal) :
    ∃ O : ValuationSubring K, (∀ x ∈ A, x ∈ O) ∧ (∀ r : A, r ∈ q.asIdeal → O.valuation (r : K) < 1) ∧
      ∀ s : A, s ∉ q.asIdeal → O.valuation (s : K) = 1 := by
  obtain ⟨O, hle, hI⟩ := Ideal.image_subset_nonunits_valuationSubring (A := A.toSubring)
    (q.asIdeal : Ideal A) hq.ne_top
  have hA : ∀ x ∈ A, x ∈ O := fun x hx => hle hx
  have hlt : ∀ r : A, r ∈ q.asIdeal → O.valuation (r : K) < 1 := fun r hr =>
    (ValuationSubring.mem_nonunits_iff (A := O)).mp (hI ⟨r, hr, rfl⟩)
  refine ⟨O, hA, hlt, fun s hs => ?_⟩
  by_contra hNonzero
  have hValLtOne : O.valuation (s : K) < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr (hA _ s.2)) hNonzero
  obtain ⟨y, i, hi, hyi⟩ := hq.exists_inv hs
  have h1 : O.valuation ((y * s : A) : K) < 1 := by
    push_cast
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le ((O.valuation_le_one_iff _).mpr (hA _ y.2))) hValLtOne
  have h2 := Valuation.map_add_lt _ h1 (hlt i hi)
  rw [← Subalgebra.coe_add, hyi] at h2
  simp at h2

private def enumerateFrom {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) : Fin (Fintype.card ι - 1 + 1) ≃ ι :=
  let e := (finCongr (Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i₀⟩))).trans (Fintype.equivFin ι).symm
  e.trans (Equiv.swap (e 0) i₀)

private lemma enumerate_from_zero {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) : enumerateFrom i₀ 0 = i₀ := by
  simp [enumerateFrom]

private def normalizedRatioModel {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → K) (i₀ : ι) (hf : ∀ i, f i ≠ 0)
    (hgen : IntermediateField.adjoin k (Set.range fun i => f i / f i₀) = ⊤) : ImportedModel k K where
  M := Fintype.card ι - 1
  x j := f (enumerateFrom i₀ j) / f i₀
  x_zero := by simp [enumerate_from_zero, div_self (hf i₀)]
  x_ne j := div_ne_zero (hf _) (hf i₀)
  coordinatesGenerateField := by
    rw [← hgen]
    congr 1
    ext y
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨(enumerateFrom i₀).symm i, by simp⟩

private lemma prod_update_div_prod {m : ℕ} (α : Fin m → K) (hα : ∀ s, α s ≠ 0) (s : Fin m) (t : K) :
    (∏ s', Function.update α s t s') / ∏ s', α s' = t / α s := by
  rw [← Finset.prod_div_distrib, Finset.prod_eq_single s]
  · simp
  · intro s' _ hs'
    rw [Function.update_of_ne hs', div_self (hα s')]
  · simp

private lemma inv_mem_local_of_inv_mem_valuation {A : Subalgebra k K} {q : PrimeSpectrum A} {O : ValuationSubring K}
    (hlt : ∀ r : A, r ∈ q.asIdeal → O.valuation (r : K) < 1)
    (hu : ∀ s : A, s ∉ q.asIdeal → O.valuation (s : K) = 1) {t : K}
    (ht : t ∈ localizationSubalgebra A q) (ht' : t⁻¹ ∈ O) (h0 : t ≠ 0) : t⁻¹ ∈ localizationSubalgebra A q := by
  obtain ⟨s, hs, hst⟩ := ht
  have hOneLeVal : 1 ≤ O.valuation t := by
    have h1 : O.valuation t * O.valuation t⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
    calc (1 : _) = O.valuation t * O.valuation t⁻¹ := h1.symm
      _ ≤ O.valuation t := mul_le_of_le_one_right zero_le ((O.valuation_le_one_iff _).mpr ht')
  refine ⟨⟨(s : K) * t, hst⟩, fun hq => ?_, ?_⟩
  · have h := hlt _ hq
    simp only [map_mul, hu s hs, one_mul] at h
    exact absurd hOneLeVal (not_le.mpr h)
  · show (s : K) * t * t⁻¹ ∈ A
    rw [mul_inv_cancel_right₀ h0]
    exact s.2

theorem local_model_of_jacobian_hypotheses : LocalModelFromJacobianHypotheses := by
  intro hG k K _ _ _ _ n P ⟨W⟩ hW hP hdom
  classical
  let V : Fin 7 → Finset K := ![Finset.univ.image W.x, (Finset.univ.image (P.w 0)).erase 0,
    (Finset.univ.image (P.w 1)).erase 0, (Finset.univ.image (P.w 2) ∪ Finset.univ.image (P.w 3)).erase 0,
    (Finset.univ.image (P.w 3)).erase 0, (Finset.univ.image (P.w 4)).erase 0,
    insert 1 ((Finset.univ.image (P.w 4)).erase 0)]
  have hV0 : ∀ s, ∀ t ∈ V s, t ≠ 0 := by
    intro s t ht
    fin_cases s <;> simp [V] at ht
    · obtain ⟨a, rfl⟩ := ht; exact W.x_ne a
    all_goals first | exact ht.1 | (rcases ht with rfl | ht; exacts [one_ne_zero, ht.1])
  have mem : ∀ (i : Fin 5) (s : Fin 7), (i, s) ∈ [(0, 1), (1, 2), (2, 3), (3, 3), (3, 4), (4, 5), (4, 6)] →
      ∀ j, P.w i j ≠ 0 → P.w i j ∈ V s := by
    intro i s h j hj
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [V, hj]
  have back : ∀ (i : Fin 5) (s : Fin 7), (i, s) ∈ [(0, 1), (1, 2), (3, 4), (4, 5)] →
      ∀ t ∈ V s, ∃ j, P.w i j = t := by
    intro i s h t ht
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [V] at ht <;> exact ht.2
  have hVThreeCases : ∀ t ∈ V 3, (∃ j, P.w 2 j = t) ∨ ∃ j, P.w 3 j = t := fun t ht => by
    simp [V] at ht
    exact ht.2
  have hVSixCases : ∀ t ∈ V 6, t = 1 ∨ ∃ j, P.w 4 j = t := fun t ht => by
    simp [V] at ht
    rcases ht with h | h
    exacts [.inl h, .inr h.2]
  have affineHeightCoordinates : (1 : K) ∈ V 6 := by simp [V]
  have hNonzero : ∀ s, (V s).Nonempty := by
    intro s
    fin_cases s
    · exact ⟨W.x 0, by simp [V]⟩
    · obtain ⟨j, hj⟩ := hP 0; exact ⟨_, mem 0 1 (by simp) j hj⟩
    · obtain ⟨j, hj⟩ := hP 1; exact ⟨_, mem 1 2 (by simp) j hj⟩
    · obtain ⟨j, hj⟩ := hP 2; exact ⟨_, mem 2 3 (by simp) j hj⟩
    · obtain ⟨j, hj⟩ := hP 3; exact ⟨_, mem 3 4 (by simp) j hj⟩
    · obtain ⟨j, hj⟩ := hP 4; exact ⟨_, mem 4 5 (by simp) j hj⟩
    · exact ⟨1, affineHeightCoordinates⟩
  have hUpdateMem : ∀ α ∈ Fintype.piFinset V, ∀ s t, t ∈ V s → Function.update α s t ∈ Fintype.piFinset V := by
    intro α hα s t ht
    rw [Fintype.mem_piFinset] at hα ⊢
    intro s'
    rcases eq_or_ne s' s with rfl | h
    · simpa using ht
    · rw [Function.update_of_ne h]; exact hα s'
  have hAlphaNe : ∀ α ∈ Fintype.piFinset V, ∀ s, α s ≠ 0 := fun α hα s =>
    hV0 s _ (Fintype.mem_piFinset.mp hα s)
  let α₀ : Fin 7 → K := Function.update (fun s => (hNonzero s).choose) 0 1
  have hα₀ : α₀ ∈ Fintype.piFinset V :=
    hUpdateMem _ (Fintype.mem_piFinset.mpr fun s => (hNonzero s).choose_spec) 0 1 (by simpa [V] using ⟨0, W.x_zero⟩)
  let F : Fintype.piFinset V → K := fun α => ∏ s, α.1 s
  have hF : ∀ α, F α ≠ 0 := fun α => Finset.prod_ne_zero_iff.mpr fun s _ => hAlphaNe α.1 α.2 s
  have hgen : IntermediateField.adjoin k (Set.range fun α => F α / F ⟨α₀, hα₀⟩) = ⊤ := by
    rw [eq_top_iff, ← W.coordinatesGenerateField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    apply IntermediateField.subset_adjoin
    refine ⟨⟨Function.update α₀ 0 (W.x a), hUpdateMem _ hα₀ 0 _ (by simp [V])⟩, ?_⟩
    simp only [F]
    rw [prod_update_div_prod α₀ (hAlphaNe _ hα₀) 0 (W.x a)]
    simp [α₀]
  let Y₀ := normalizedRatioModel (k := k) F ⟨α₀, hα₀⟩ hF hgen
  let e := enumerateFrom (⟨α₀, hα₀⟩ : Fintype.piFinset V)
  have hx : ∀ j j', Y₀.x j / Y₀.x j' = F (e j) / F (e j') := fun j j' =>
    div_div_div_cancel_right₀ (hF _) _ _
  let isImageThree : Fintype.piFinset V → Prop := fun α => α.1 3 ∈ Finset.univ.image (P.w 3)
  let g : Fin (Y₀.M + 1) → MvPolynomial (Fin (Y₀.M + 1)) k := fun j => if isImageThree (e j) then X j else 0
  have hg : ∀ j, aeval Y₀.x (g j) = if isImageThree (e j) then Y₀.x j else 0 := by
    intro j; simp only [g]; split_ifs <;> simp
  have hhom : ∀ j, (g j).IsHomogeneous 1 := by
    intro j; simp only [g]; split_ifs
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_zero _ _ _
  have hThreeProp : ∀ α (hα : α ∈ Fintype.piFinset V) j (hj : P.w 3 j ≠ 0),
      isImageThree (e (e.symm ⟨Function.update α 3 (P.w 3 j), hUpdateMem α hα 3 _ (mem 3 3 (by simp) j hj)⟩)) := by
    intro α hα j hj
    simp [isImageThree]
  obtain ⟨hP3Fst, hP3Snd⟩ := hP 3
  obtain ⟨Y, hY⟩ := hG.smoothModelMonomial k K Y₀ n (Y₀.M + 1) 1 g hW hhom
    ⟨e.symm ⟨_, hUpdateMem _ hα₀ 3 _ (mem 3 3 (by simp) hP3Fst hP3Snd)⟩, by
      convert Y₀.x_ne (e.symm ⟨_, hUpdateMem _ hα₀ 3 _ (mem 3 3 (by simp) hP3Fst hP3Snd)⟩) using 1
      exact (hg _).trans (ite_eq_left (hThreeProp _ hα₀ hP3Fst hP3Snd))⟩
  refine ⟨Y, fun b => ⟨(hY b).1.formallySmooth, fun q hq => ?_⟩⟩
  obtain ⟨b₀, hle, hb⟩ := (hY b).2
  obtain ⟨z, a, l, hz, hSpan, hgl, hPowMono, hCompare⟩ := hb q hq
  let S := localizationSubalgebra (Y.chart2 b) q
  let β : Fin 7 → K := (e b₀).1
  have hβ : ∀ s, β s ∈ V s := Fintype.mem_piFinset.mp (e b₀).2
  have hBetaNe : ∀ s, β s ≠ 0 := hAlphaNe _ (e b₀).2
  have hsub : ∀ j, F (e j) / F (e b₀) ∈ S := fun j => by
    have h : Y₀.x j / Y₀.x b₀ ∈ S := mem_chart_local_of_mem (hle (Algebra.subset_adjoin ⟨j, rfl⟩))
    convert h using 1
    exact (hx j b₀).symm
  have hRatioMem : ∀ s t, t ∈ V s → t / β s ∈ S := by
    intro s t ht
    have h := hsub (e.symm ⟨Function.update β s t, hUpdateMem β (e b₀).2 s t ht⟩)
    rwa [Equiv.apply_symm_apply, show F ⟨Function.update β s t, _⟩ / F (e b₀) = t / β s from
      prod_update_div_prod β hBetaNe s t] at h
  have hEdges : ∀ (i : Fin 5) (s : Fin 7), (i, s) ∈ [(0, 1), (1, 2), (2, 3), (3, 3), (3, 4), (4, 5), (4, 6)] →
      ∀ c, c = β s → ∀ j, P.w i j / c ∈ S := by
    intro i s hi c hc j
    by_cases h : P.w i j = 0
    · rw [h, zero_div]; exact S.zero_mem
    · rw [hc]; exact hRatioMem s _ (mem i s hi j h)
  obtain ⟨idx1, hj1⟩ := back 0 1 (by simp) _ (hβ 1)
  obtain ⟨idx2, hj2⟩ := back 1 2 (by simp) _ (hβ 2)
  obtain ⟨idx4, hIdx4Eq⟩ := back 3 4 (by simp) _ (hβ 4)
  obtain ⟨idx5, hIdx5Eq⟩ := back 4 5 (by simp) _ (hβ 5)
  have hW3Ne : P.w 3 idx4 ≠ 0 := hIdx4Eq ▸ hBetaNe 4
  have hW4Ne : P.w 4 (idx5) ≠ 0 := hIdx5Eq ▸ hBetaNe 5
  let m : K := ∏ i, z i ^ a i
  have hm : m ∈ S := Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hz i).1 _
  have hRatioMem5 : ∀ j, isImageThree (e j) → F (e j) / F (e b₀) / m ∈ S := by
    intro j hj
    have e1 : aeval Y₀.x (g j) / Y₀.x b₀ ^ 1 / m = F (e j) / F (e b₀) / m :=
      congrArg (· / m) ((congrArg₂ (· / ·) ((hg j).trans (ite_eq_left hj)) (pow_one _)).trans (hx j b₀))
    exact (congrArg (fun x => x ∈ S) e1).mp (hCompare j)
  have hD : P.w 3 idx4 / β 3 / m ∈ S := by
    have h := hRatioMem5 _ (hThreeProp β (e b₀).2 idx4 hW3Ne)
    rwa [Equiv.apply_symm_apply, show F ⟨Function.update β 3 (P.w 3 idx4), _⟩ / F (e b₀) = P.w 3 idx4 / β 3 from
      prod_update_div_prod β hBetaNe 3 _] at h
  have hbl : isImageThree (e l) := by
    by_contra hn
    exact hgl ((hg l).trans (ite_eq_right hn))
  have hU : m / (P.w 3 idx4 / β 3) ∈ S := by
    have hMRatioMem : m / (F (e l) / F (e b₀)) ∈ S := by
      have e1 : m / (aeval Y₀.x (g l) / Y₀.x b₀ ^ 1) = m / (F (e l) / F (e b₀)) :=
        congrArg (m / ·) ((congrArg₂ (· / ·) ((hg l).trans (ite_eq_left hbl)) (pow_one _)).trans (hx l b₀))
      exact (congrArg (fun x => x ∈ S) e1).mp hPowMono
    let γ : Fin 7 → K := (e l).1
    have hγ : ∀ s, γ s ∈ V s := Fintype.mem_piFinset.mp (e l).2
    obtain ⟨j, hj⟩ : ∃ j, P.w 3 j = γ 3 := by simpa [isImageThree] using hbl
    have hsplit : F (e l) / F (e b₀) = γ 3 / β 3 * ∏ s ∈ Finset.univ.erase 3, γ s / β s := by
      simp only [F]
      rw [← Finset.prod_div_distrib, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 3)]
    have hr : ∏ s ∈ Finset.univ.erase 3, γ s / β s ∈ S := Subalgebra.prod_mem _ fun s _ => hRatioMem s _ (hγ s)
    have hr0 : ∏ s ∈ Finset.univ.erase 3, γ s / β s ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s _ => div_ne_zero (hAlphaNe _ (e l).2 s) (hBetaNe s)
    have hj0 : P.w 3 j ≠ 0 := hj ▸ hAlphaNe _ (e l).2 3
    have hu := S.mul_mem (hEdges 3 4 (by simp) _ hIdx4Eq j) hr
    have key : m / (P.w 3 idx4 / β 3) =
        m / (F (e l) / F (e b₀)) * (P.w 3 j / P.w 3 idx4 * ∏ s ∈ Finset.univ.erase 3, γ s / β s) := by
      rw [hsplit, ← hj]
      field_simp [hBetaNe 3]
    rw [key]
    exact S.mul_mem hMRatioMem hu
  obtain ⟨routing_lower_bound, hPivotNe5, hWeightRatioMem, hW2Extra, hW2Last⟩ : ∃ routing_lower_bound, P.w 2 routing_lower_bound ≠ 0 ∧ (∀ j, P.w 2 j / P.w 2 routing_lower_bound ∈ S) ∧
      P.w 3 idx4 / P.w 2 routing_lower_bound / m ∈ S ∧ m / (P.w 3 idx4 / P.w 2 routing_lower_bound) ∈ S := by
    by_cases hB : ∃ pivotIdx, P.w 3 pivotIdx = β 3
    · obtain ⟨pivotIdx, hj0⟩ := hB
      obtain ⟨O, hOLocal, hOSpec6, hOu⟩ := exists_valuation_centered_at_maximal (A := Y.chart2 b) hq
      have hk : ∀ c : k, algebraMap k K c ∈ O := fun c => hOLocal _ ((Y.chart2 b).algebraMap_mem c)
      obtain ⟨routing_lower_bound, hPivot2⟩ := hdom idx4 O hk
      have hPivotNe5 : P.w 2 routing_lower_bound ≠ 0 := by
        intro h
        rw [h, map_zero] at hPivot2
        exact hW3Ne ((Valuation.zero_iff _).mp (le_antisymm hPivot2 zero_le))
      have hBetaRatioMem : β 3 / P.w 3 idx4 ∈ S := by
        rw [← hj0]; exact hEdges 3 4 (by simp) _ hIdx4Eq pivotIdx
      have ht : P.w 2 routing_lower_bound / P.w 3 idx4 ∈ S := by
        have h := S.mul_mem (hRatioMem 3 _ (mem 2 3 (by simp) routing_lower_bound hPivotNe5)) hBetaRatioMem
        rwa [show P.w 2 routing_lower_bound / β 3 * (β 3 / P.w 3 idx4) = P.w 2 routing_lower_bound / P.w 3 idx4 by field_simp [hBetaNe 3]] at h
      have ht' : (P.w 2 routing_lower_bound / P.w 3 idx4)⁻¹ ∈ O := by
        rw [inv_div, ← O.valuation_le_one_iff, map_div₀]
        exact div_le_one_of_le₀ hPivot2 zero_le
      have hc : P.w 3 idx4 / P.w 2 routing_lower_bound ∈ S := by
        have h := inv_mem_local_of_inv_mem_valuation hOSpec6 hOu ht ht' (div_ne_zero hPivotNe5 hW3Ne)
        rwa [inv_div] at h
      have hInvMMem : 1 / m ∈ S := by
        have h := hRatioMem5 b₀ (Finset.mem_image.mpr ⟨pivotIdx, Finset.mem_univ _, hj0⟩)
        rwa [div_self (hF _)] at h
      refine ⟨routing_lower_bound, hPivotNe5, fun j => ?_, ?_, ?_⟩
      · by_cases h : P.w 2 j = 0
        · rw [h, zero_div]; exact S.zero_mem
        · have h' := S.mul_mem (S.mul_mem (hRatioMem 3 _ (mem 2 3 (by simp) j h)) hBetaRatioMem) hc
          rwa [show P.w 2 j / β 3 * (β 3 / P.w 3 idx4) * (P.w 3 idx4 / P.w 2 routing_lower_bound) = P.w 2 j / P.w 2 routing_lower_bound by
            field_simp [hBetaNe 3]] at h'
      · rw [div_eq_mul_one_div (P.w 3 idx4 / P.w 2 routing_lower_bound) m]
        exact S.mul_mem hc hInvMMem
      · rw [div_div_eq_mul_div, mul_div_assoc]
        exact S.mul_mem hm ht
    · obtain ⟨routing_lower_bound, hPivot2⟩ := (hVThreeCases _ (hβ 3)).resolve_right hB
      refine ⟨routing_lower_bound, hPivot2 ▸ hBetaNe 3, hEdges 2 3 (by simp) _ hPivot2, ?_, ?_⟩
      · rw [hPivot2]; exact hD
      · rw [hPivot2]; exact hU
  refine ⟨z, a, ![idx1, idx2, routing_lower_bound, idx4, idx5], ⟨fun i => ⟨(hz i).1, (hz i).2.1⟩, hSpan, fun i => (hz i).2.2, ?_⟩, ?_⟩
  · have hValNegOne : pairwiseDiffProduct (fun j : Fin (0 + 2) => (![0, 1] : Fin (0 + 2) → K) j / ![0, 1] 1) = -1 := by
      have h0 : (Finset.univ : Finset (Fin (0 + 2))).erase 0 = {1} := by ext j; fin_cases j <;> simp
      have h1 : (Finset.univ : Finset (Fin (0 + 2))).erase 1 = {0} := by ext j; fin_cases j <;> simp
      rw [pairwiseDiffProduct, Fin.prod_univ_two, h0, h1]
      simp
    refine ⟨1, by simp, fun j => ?_, ?_, ?_⟩
    · show _ ∈ S
      fin_cases j
      · simp
      · simp
    · show _ ∈ S
      rw [hValNegOne]
      simp
    · show _ ∈ S
      rw [hValNegOne]
      simp
  · refine ⟨fun i => ?_, ?_, hW2Extra, hW2Last⟩
    · fin_cases i
      · exact ⟨hj1 ▸ hBetaNe 1, hEdges 0 1 (by simp) _ hj1⟩
      · exact ⟨hj2 ▸ hBetaNe 2, hEdges 1 2 (by simp) _ hj2⟩
      · exact ⟨hPivotNe5, hWeightRatioMem⟩
      · exact ⟨hW3Ne, hEdges 3 4 (by simp) _ hIdx4Eq⟩
      · exact ⟨hW4Ne, hEdges 4 5 (by simp) _ hIdx5Eq⟩
    · show P.w 4 idx5 ∈ S ∨ (P.w 4 idx5)⁻¹ ∈ S
      rcases hVSixCases _ (hβ 6) with hOne14 | ⟨p, hp⟩
      · left
        have h := hRatioMem 6 _ (mem 4 6 (by simp) idx5 hW4Ne)
        rwa [hOne14, div_one] at h
      · right
        have h := S.mul_mem (hRatioMem 6 1 affineHeightCoordinates) (hEdges 4 5 (by simp) _ hIdx5Eq p)
        rwa [hp, show 1 / β 6 * (β 6 / P.w 4 idx5) = (P.w 4 idx5)⁻¹ by field_simp [hBetaNe 6]] at h

end ArithmeticCore.MilnorWood2.Cone
