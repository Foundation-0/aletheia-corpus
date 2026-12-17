/- Reading edition
Proves the main height statement, obtaining a single finite set valid for every point from
local existence, symmetry, cofinite stability, monotonicity and scaling, using elements
separating comparable points.
-/

import P.SurfaceInequalities.L.LocalDropAssemblyStatements
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

namespace FiniteWitnessCondition

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem exists_prime_valuation_of_not_integral (k : GaloisBasis) (hb : FunctionFieldBase L t) (N : FiniteIntermediateField L t) (b₀ : NormalizedPlace L t) (s : ℝ≥0) : ∃ c : Ω, c ≠ 0 ∧
    ∀ b, (NormalizedPlace.MutuallyComparable N b b₀ → s ≤ b.1 c) ∧ (¬NormalizedPlace.MutuallyComparable N b b₀ → b.1 c ≤ 1) := by
  obtain ⟨hc, π, -, h1, h2, -⟩ := (k.hMoment3 hb).slot_optional_label_card_le N
  obtain ⟨Q, hQ⟩ := @exists_ne _ (@Infinite.instNontrivial _ (k.saturated_of_lift_base.liftExt L N.1)) (π b₀)
  obtain ⟨f, f1, f2⟩ := k.saturated_of_lift_base.weightEnergy L N.1 {Q} (π b₀) (fun _ => Q.uniformizer5) (fun _ => 2) (by simpa using hQ.symm)
  have hOrderProp := Q.order_uniformizer k.saturated_of_lift_base.valNeZero
  have hOrderOne : Q.order3 f = 1 := by
    rcases f1 Q (by simp) with h | h
    · rw [sub_eq_zero.1 h, hOrderProp]
    · rw [← add_sub_cancel Q.uniformizer5 f, Q.order_add_eq_left_of_lt2 k.saturated_of_lift_base (Q.uniformizer_ne_zero4 k.saturated_of_lift_base.valNeZero) (by omega), hOrderProp]
  have hFNeZero : f ≠ 0 := fun h => by simp [h, Place5.valuation_order_zero] at hOrderOne
  have reg : ∀ P, P ≠ π b₀ → P.OrderAtLeast3 0 f := fun P hP => by
    by_cases h : P = Q
    · exact .inr (by rw [h, hOrderOne]; norm_num)
    · exact f2 P (by simpa using h) hP
  have neg : (π b₀).order3 f < 0 := not_le.1 fun h => by
    obtain ⟨c, rfl⟩ := k.saturated_of_lift_base.liftBound2 L N.1 f fun P => (em (P = π b₀)).elim (fun e => .inr (e ▸ h)) (reg P)
    rw [k.saturated_of_lift_base.valZero L N.1 Q c (by simpa using hFNeZero)] at hOrderOne
    omega
  have v0 : ∀ b : NormalizedPlace L t, b.1 (f : Ω) ≠ 0 := fun b => by simpa using hFNeZero
  have hBGtOne : 1 < b₀.1 (f : Ω) := not_le.1 fun h => by
    have := (negLog_le_iff one_ne_zero (v0 b₀)).2 h
    rw [neg_log_one, h2] at this
    exact absurd (mul_neg_of_neg_of_pos (by exact_mod_cast neg) ((k.hMoment3 hb).exists_local_uniformizer_pow_factorization N b₀).1) this.not_gt
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt s hBGtOne
  refine ⟨(f : Ω) ^ m, pow_ne_zero _ (by simpa using hFNeZero), fun b => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [map_pow, h _ f.2]
    exact hm.le
  · rw [map_pow]
    refine pow_le_one₀ zero_le ((negLog_le_iff one_ne_zero (v0 b)).1 ?_)
    rw [neg_log_one, h2]
    exact mul_nonneg (by exact_mod_cast ((π b).upperTail_iff_of_ne_zero hFNeZero).1 (reg _ (mt (h1 b b₀).1 h))) ((k.hMoment3 hb).exists_local_uniformizer_pow_factorization N b).1.le

end FiniteWitnessCondition

theorem main_height_statement_holds : MainHeightStatementOfBase := by
  intro k L Ω _ _ _ t hb I N hNormBound mv p dom hc hm hex hg hmono hs hFinal
  have hBase := k.hMoment3 hb
  choose D hD using hex
  choose lv hlv using hc
  obtain ⟨b₀⟩ := k.nonempty_scaled_point hb
  obtain ⟨a, a0, ha⟩ := hg b₀ _ (hD b₀)
  obtain ⟨s, hs₁⟩ := hBase.finite N (fun b => b.1 a = 1) ⟨a, a0, fun _ h => h⟩
  obtain ⟨N₁, n1, hLevelMax, sampleDegrees, hPeriod⟩ := exists_galois_overfield_containing_finsets hBase (s.biUnion D) lv N {a}
  have step : ∀ b : NormalizedPlace L t, ∃ d, (b.1 a = 1 → d = D b₀) ∧ ∀ b', NormalizedPlace.MutuallyComparable N₁ b' b → p b' d := fun b => by
    by_cases h : b.1 a = 1
    · exact ⟨_, fun _ => rfl, fun b' e => ha b' ((e a (sampleDegrees a (by simp))).trans h)⟩
    obtain ⟨b₁, hb₁, e⟩ := (hs₁ b).resolve_left h
    obtain ⟨γ, hγ⟩ := hBase.conj N b b₁ e
    refine ⟨(D b₁).image (mv γ), fun h' => (h h').elim, fun b' e' => ?_⟩
    obtain ⟨δ, hδ⟩ := hBase.conj N₁ b' b e'
    have := hm (γ.trans (restrictAut n1 δ)) b' b₁ _ (fun c => by rw [hγ c, hδ]; rfl) (hD b₁)
    rwa [Finset.image_congr (g := mv γ) fun i hi => hlv i _ _ fun c hc => ?_] at this
    have hc' : c ∈ N₁.1 := hLevelMax i (Finset.mem_biUnion.2 ⟨b₁, hb₁, hi⟩) hc
    have e2 := ((γ.restrictScalars L⟮t⟯).restrictNormal_commutes N₁.1 ⟨c, hc'⟩).symm
    have : γ c ∈ N₁.1 := by
      rw [show γ c = _ from e2]
      exact SetLike.coe_mem _
    exact δ.commutes ⟨γ c, this⟩
  choose D' hD1 hMonotone7 using step
  obtain ⟨s₁, hs₂⟩ := hBase.finite N₁ (fun b => b.1 a = 1) ⟨a, a0, fun _ h => h⟩
  set T : Finset (Finset I) := insert (D b₀) (s₁.image D') with hT
  have hExistsB : ∀ d ∈ T, ∃ b, p b d := fun d hd => by
    rcases Finset.mem_insert.1 hd with rfl | hd
    · exact ⟨_, hD b₀⟩
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hd
      exact ⟨b, hMonotone7 b b fun _ _ => rfl⟩
  have hA : ∀ d d' : T, ∃ A : Finset Ω, ∀ b c c', c ≠ 0 → b.1 c' ≤ b.1 c → (∀ a ∈ A, b.1 (c' * a) ≤ b.1 c) →
      ∀ i ∈ d'.1, dom b (d.1.image (hNormBound c)) (hNormBound c' i) := fun d d' =>
    let ⟨b, h⟩ := hExistsB d.1 d.2
    let ⟨b', h'⟩ := hExistsB d'.1 d'.2
    hFinal b b' _ _ h h'
  choose A hA using hA
  set A₀ : Finset Ω := insert 1 (Finset.univ.biUnion fun q : T × T => A q.1 q.2) with hA₀
  obtain ⟨N₂, m1, hLevel, -⟩ := hBase.level N₁ A₀
  obtain ⟨hc₂, π, hπ, hπ', -⟩ := hBase.slot_optional_label_card_le N₂
  obtain ⟨s₂, hs₃⟩ := hBase.finite N₂ _ (hBase.both _ _ ⟨a, a0, fun _ h => h⟩ (cofinite_units_of_finset hBase A₀))
  choose rep hrep using hπ
  have pick : ∀ b : NormalizedPlace L t, ∃ d : T, ∀ b', NormalizedPlace.MutuallyComparable N₂ b' b → p b' d.1 := fun b => by
    rcases hs₂ b with h | ⟨b₁, hb₁, e⟩
    · exact ⟨⟨_, Finset.mem_insert_self _ _⟩, fun b' e => ha b' ((e a (m1 (sampleDegrees a (by simp)))).trans h)⟩
    · exact ⟨⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem D' hb₁)⟩,
        fun b' e' => hMonotone7 b₁ b' fun c hc => (e' c (m1 hc)).trans (e c hc)⟩
  choose U hU using pick
  choose c c0 hc using fun b : NormalizedPlace L t => FiniteWitnessCondition.exists_prime_valuation_of_not_integral k hb N₂ b (A₀.sup b.1)
  have one : (1 : Ω) ∈ A₀ := Finset.mem_insert_self _ _
  have sub : ∀ d d', ∀ a ∈ A d d', a ∈ A₀ := fun d d' a ha =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨(d, d'), Finset.mem_univ _, ha⟩)
  have key : ∀ (b : NormalizedPlace L t) (d d' : T) e e', e ≠ 0 → (∀ a ∈ A₀, b.1 a ≤ b.1 e) → b.1 e' ≤ 1 →
      ∀ i ∈ d'.1.image (hNormBound e'), dom b (d.1.image (hNormBound e)) i := fun b d d' e e' e0 h1 h2 i hi => by
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.1 hi
    refine hA d d' b e e' e0 (h2.trans (by simpa using h1 1 one)) (fun a ha => ?_) i hi'
    rw [map_mul]
    exact (mul_le_of_le_one_left' h2).trans (h1 a (sub d d' a ha))
  refine ⟨(D b₀).image (hNormBound 1) ∪ (s₂.image π).biUnion fun P => (U (rep P)).1.image (hNormBound (c (rep P))), fun b => ?_⟩
  have hValLeOne : ∀ P, P ≠ π b → b.1 (c (rep P)) ≤ 1 := fun P hP =>
    (hc _ b).2 fun e => hP ((hrep P).symm.trans ((hπ' _ _).2 e).symm)
  by_cases h : π b ∈ s₂.image π
  · have e : NormalizedPlace.MutuallyComparable N₂ b (rep (π b)) := (hπ' _ _).1 (hrep _).symm
    have hBGtOne : ∀ a ∈ A₀, b.1 a ≤ b.1 (c (rep (π b))) := fun a ha =>
      ((e a (hLevel a ha)).le.trans (Finset.le_sup (f := (rep (π b)).1) ha)).trans ((hc _ b).1 e)
    refine hmono b _ _ (hs b _ _ (c0 (rep (π b))) (hU _ b e))
      (fun i hi => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, h, hi⟩)) fun i hi => ?_
    rcases Finset.mem_union.1 hi with hi | hi
    · exact .inr (key b _ ⟨_, Finset.mem_insert_self _ _⟩ _ 1 (c0 _) hBGtOne (by simp) i hi)
    obtain ⟨P, -, hi⟩ := Finset.mem_biUnion.1 hi
    by_cases hP : P = π b
    · exact .inl (hP ▸ hi)
    · exact .inr (key b _ _ _ _ (c0 _) hBGtOne (hValLeOne P hP) i hi)
  · obtain ⟨g1, g2⟩ := (hs₃ b).resolve_right fun ⟨b', hb', e⟩ => h (Finset.mem_image.2 ⟨b', hb', ((hπ' _ _).2 e).symm⟩)
    refine hmono b _ _ (hs b _ 1 one_ne_zero (ha b g1)) Finset.subset_union_left fun i hi => ?_
    refine (Finset.mem_union.1 hi).imp id fun hi => ?_
    obtain ⟨P, hP, hi⟩ := Finset.mem_biUnion.1 hi
    exact key b ⟨_, Finset.mem_insert_self _ _⟩ _ 1 _ one_ne_zero (fun a ha => by simpa using (g2 a ha).1)
      (hValLeOne P fun e => h (e ▸ hP)) i hi

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
