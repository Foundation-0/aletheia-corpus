/- Reading edition
Develops ultralimits of points in a special point system, showing polynomial vanishing
passes to the limit, conjugate loci are irreducible with dimension equal to transcendence
degree, and related sequences have related limits.
-/

import P.Shimura.S.SpecialPointSystemAxioms
import P.MixedShimura.U.UltralimitRealizationOfModelPoints

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura3
open MvPolynomial Filter Siegel2.F
open MixedShimura2 (GeometricAndArithmeticHypotheses Inputs2 growthRate kerFixedField IsRatioAlgebraic IsAlgebraicUltralimit mem_own_locus locus_closed point_closure_subset_of_mem_closed closed_of_coeff_set_subset exists_choice_of_eventually_exists)
namespace SpecialPointSystem
variable {S S' : SpecialPointSystem} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {p a : ℕ → S.A} {q q' x : S.A}
abbrev projectiveLocus (S : SpecialPointSystem) (K : Subfield ℂ) (p : S.A) : Set S.A := pointClosureOver S.X S.θ K p
theorem derivation_div_self_sub (S : SpecialPointSystem) : idealDefinedOver S.θ AlgNumbers S.X := (S.spec.sub _ S.spec.top).2
theorem HasTaggedMatrixLimit.mem_hom_iff_intertwines (h : S.HasTaggedMatrixLimit K 𝒰 p q) {V : Set S.A} (hV : Closed2 S.X (formsOver S.θ K) V)
    (e : ∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ V) : q ∈ V := by
  obtain ⟨T, hT, rfl⟩ := hV
  exact ⟨h.1, fun f hf => (h.2 f (hT hf)).2 (e.mono fun _ y => y.2 f hf)⟩
theorem HasTaggedMatrixLimit.projectiveLocus (h : S.HasTaggedMatrixLimit K 𝒰 p q) (h' : S.HasTaggedMatrixLimit K 𝒰 p q') : q' ∈ S.projectiveLocus K q := ⟨h'.1, fun f hf e => (h'.2 f hf).2 ((h.2 f hf).1 e)⟩
theorem algebraic_ultralimit_aeval_eq_zero_iff {σ : Type} {x : ℕ → σ → ℂ} {ξ : σ → ℂ} (h : IsAlgebraicUltralimit K 𝒰 x ξ) (P : MvPolynomial σ K) :
    aeval ξ P = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), aeval (x m) P = 0 := by
  have := h _ (MixedShimura2.over_iff_exists_map.2 ⟨P, rfl⟩)
  simp only [eval_map] at this
  exact this
theorem algebraic_independent_sum_elim_of_eventually {σ τ : Type} {x : ℕ → σ → ℂ} {y : ℕ → τ → ℂ} {ξ : σ → ℂ} {η : τ → ℂ}
    (h : IsAlgebraicUltralimit K 𝒰 (fun m => Sum.elim (x m) (y m)) (Sum.elim ξ η)) (hη : AlgebraicIndependent K η)
    (e : ∀ᶠ m in (𝒰 : Filter ℕ), AlgebraicIndependent K (x m) ∧ ∀ i, y m i ∈ K) : AlgebraicIndependent K (Sum.elim ξ η) := by
  have inv : ∀ P, iterToSum K σ τ (sumToIter K σ τ P) = P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => rw [sumToIter_C, iterToSum_C_C]
    | add _ _ a b => simp only [map_add, a, b]
    | mul_X _ i a => rcases i with i | i <;> simp only [map_mul, a, sumToIter_Xl, sumToIter_Xr, iterToSum_X, iterToSum_C_X]
  refine algebraicIndependent_iff.2 fun P hP => Function.LeftInverse.injective inv ?_
  rw [map_zero]
  ext α : 1
  refine algebraicIndependent_iff.1 hη _ ((algebraic_ultralimit_aeval_eq_zero_iff (h.comp Sum.inr) _).2 ?_)
  filter_upwards [(algebraic_ultralimit_aeval_eq_zero_iff h P).1 hP, e] with m u v
  have id : ∀ P : MvPolynomial (σ ⊕ τ) K, aeval (x m) (map (eval fun i => (⟨y m i, v.2 i⟩ : K)) (sumToIter K σ τ P)) =
      aeval (Sum.elim (x m) (y m)) P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => simp [sumToIter_C]
    | add _ _ a b => simp only [map_add, a, b]
    | mul_X _ i a => rcases i with i | i <;> simp [a, sumToIter_Xl, sumToIter_Xr] <;> exact Or.inl rfl
  have z := congrArg (fun P => P.coeff α) (algebraicIndependent_iff.1 v.1 _ ((id P).trans u))
  simp only [coeff_map] at z
  have z' : aeval (fun i => (⟨y m i, v.2 i⟩ : K)) ((sumToIter K σ τ P).coeff α) = 0 := z.trans (by simp)
  have := aeval_algebraMap_apply ℂ (fun i => (⟨y m i, v.2 i⟩ : K)) ((sumToIter K σ τ P).coeff α)
  rw [z', map_zero] at this
  exact this
variable (G : GeometricAndArithmeticHypotheses) (k : Inputs2)
include G
theorem closed_set_dimension_axioms (S : SpecialPointSystem) : NoetherianClosedSystem S.X (coordForm S.θ) := (G.f.hFieldInput _ _ _ S.θ S.𝒯 S.model).1
theorem mono {W W' : Set S.A} (h : W ⊆ W') : S.complexDimension2 W ≤ S.complexDimension2 W' := (G.f.hNSucc _ _ _ (closed_set_dimension_axioms G S)).2.2.2.1 W W' h
theorem special_closure_closed (h : x ∈ S.X) : Closed2 S.X (formsOver S.θ AlgNumbers) (S.sp x) :=
  have h := S.spec.sub _ (S.spec.least x h).1.1
  ((G.f.hBinaryInput _ _ S.X S.θ).1 _ h.1.1).2.1 _ h.2
theorem locus_irreducible_of_algClosed [i : IsAlgClosed K] (h : x ∈ S.X) : Subvariety2 S.X (coordForm S.θ) (S.projectiveLocus K x) :=
  ((G.f.binaryTag _ _ _ S.θ S.𝒯 S.model).2 S.derivation_div_self_sub K i x h).1
theorem special_dim_le_of_mem_special (h : q ∈ S.X) (h' : x ∈ S.X) (e : x ∈ S.sp q) : S.sd x ≤ S.sd q :=
  mono G ((S.spec.least x h').2 ⟨(S.spec.least q h).1.1, e⟩)
theorem HasTaggedMatrixLimit.ev (h : S.HasTaggedMatrixLimit K 𝒰 p q) (hp : ∀ m, p m ∈ S.X) : ∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ S.projectiveLocus K q := by
  obtain ⟨s, s1, s2, hsSpec⟩ := MixedShimura2.exists_finite_defining_subset2 (closed_set_dimension_axioms G S) (T := {f ∈ formsOver S.θ K | f q = 0})
    fun f hf => MixedShimura2.homogeneous_forms_mono _ (Set.subset_univ _) hf.1
  exact ((eventually_all_finite s2).2 fun f hf => (h.2 f (s1 hf).1).1 (s1 hf).2).mono fun m y =>
    ⟨hp m, fun f hf h0 => hsSpec _ (hp m) y f ⟨hf, h0⟩⟩
include k
theorem dim_locus_eq_trdeg [i : IsAlgClosed K] (h : x ∈ S.X) : S.complexDimension2 (S.projectiveLocus K x) = growthRate K (S.θ x) := by
  have n := S.model.ne x h
  obtain ⟨c, hc⟩ := Function.ne_iff.1 n
  exact eq_of_forall_le_iff fun r => ((((G.f.binaryTag _ _ _ S.θ S.𝒯 S.model).2 S.derivation_div_self_sub K i x h).2 c hc).2 r).trans
    ((k.hRK _ _ K _ _ n n).1 c hc r).symm
theorem sd_trdeg_le_of_mem_locus (h : q ∈ S.X) (e : x ∈ S.projectiveLocus AlgNumbers q) : S.sd x ≤ S.sd q ∧ S.thetaRatioTrDeg x ≤ S.thetaRatioTrDeg q :=
  ⟨special_dim_le_of_mem_special G h e.1 (point_closure_subset_of_mem_closed (special_closure_closed G h) (S.spec.least q h).1.2 e), MixedShimura2.ratio_rank_le_of_mem_locus k.hRK (S.model.ne x e.1) e⟩
omit G in
theorem exists_limit (R : S.IsTranslationBound S') (𝒰 : Ultrafilter ℕ) {p' : ℕ → S'.A} (hp : ∀ m, p m ∈ S.X) (hp' : ∀ m, p' m ∈ S'.X)
    (e : ∀ᶠ m in (𝒰 : Filter ℕ), R.R (p m) (p' m)) : ∃ q q', S.HasTaggedMatrixLimit AlgNumbers 𝒰 p q ∧ S'.HasTaggedMatrixLimit AlgNumbers 𝒰 p' q' ∧ R.R q q' ∧
      ∀ n, (∀ᶠ m in (𝒰 : Filter ℕ), n ≤ S.thetaRatioTrDeg (p m) ∧ S'.thetaRatioTrDeg (p' m) = 0) → S'.thetaRatioTrDeg q' + n ≤ S.thetaRatioTrDeg q ∧ S'.sd q' + n ≤ S.sd q := by
  obtain ⟨c₀, T, hT, ev⟩ := MixedShimura2.exists_nonvanishing_eventually S.model 𝒰 hp
  obtain ⟨cover, T', hT', hTCover⟩ := MixedShimura2.exists_nonvanishing_eventually S'.model 𝒰 hp'
  obtain ⟨ξ, hξ⟩ := (k.optimalAlg _ AlgNumbers 𝒰 (fun m => Sum.elim (embed2 S.θ c₀ (p m)) (embed2 S'.θ cover (p' m))) inferInstance).1
  obtain ⟨q, a1, a2, a3⟩ := MixedShimura2.ultralimit_realized S.model S.derivation_div_self_sub le_rfl hp hT ev (hξ.comp Sum.inl)
  obtain ⟨q', hqMem, hqTag, hQSpec⟩ := MixedShimura2.ultralimit_realized S'.model S'.derivation_div_self_sub le_rfl hp' hT' hTCover (hξ.comp Sum.inr)
  obtain rfl : ξ = Sum.elim (embed2 S.θ c₀ q) (embed2 S'.θ cover q') := by rw [a3, hQSpec]; ext (_ | _) <;> rfl
  obtain ⟨𝓡, r1, r2⟩ := R.cl
  have r : R.R q q' := (r2 q a1 q' hqMem _ _ (inv_ne_zero a2) (inv_ne_zero hqTag)).1 fun f hf => by
    rw [← MixedShimura2.normalized_coords_eq_inv_smul, ← MixedShimura2.normalized_coords_eq_inv_smul]
    refine (hξ f (r1 f hf)).2 ?_
    filter_upwards [e, ev, hTCover] with m u v v'
    rw [MixedShimura2.normalized_coords_eq_inv_smul, MixedShimura2.normalized_coords_eq_inv_smul]
    exact (r2 _ (hp m) _ (hp' m) _ _ (inv_ne_zero v.1) (inv_ne_zero v'.1)).2 u f hf
  refine ⟨q, q', ⟨a1, ?_⟩, ⟨hqMem, ?_⟩, r, fun n hn => ?_⟩
  · rintro _ ⟨e, P, h1, h2, rfl⟩
    simpa using MixedShimura2.eval_homogeneous_iff_eventually (hξ.comp Sum.inl) a2 h1 h2 id (t := fun _ => 1) fun _ => AlgNumbers.one_mem
  · rintro _ ⟨e, P, h1, h2, rfl⟩
    simpa using MixedShimura2.eval_homogeneous_iff_eventually (hξ.comp Sum.inr) hqTag h1 h2 id (t := fun _ => 1) fun _ => AlgNumbers.one_mem
  have n1 := S.model.ne q a1
  have hQNe := S'.model.ne q' hqMem
  obtain ⟨-, -, al, -, hRelationSpec⟩ := R.mem q q' r
  obtain ⟨j, -, hj⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰)
    (P := fun (j : Fin n → S.κ) m => AlgebraicIndependent AlgNumbers fun i => embed2 S.θ c₀ (p m) (j i)) Set.finite_univ).1 (by
      filter_upwards [hn, ev] with m u v
      have z := S.model.ne _ (hp m)
      exact (((k.hRK _ _ AlgNumbers _ _ z z).1 c₀ v.1 n).1 u.1).imp fun _ h => ⟨trivial, h⟩)
  obtain ⟨j', hj'⟩ := ((k.hRK _ _ AlgNumbers _ _ hQNe hQNe).1 cover hqTag _).1 le_rfl
  have hSeqComparison := algebraic_independent_sum_elim_of_eventually (x := fun m i => embed2 S.θ c₀ (p m) (j i)) (y := fun m i => embed2 S'.θ cover (p' m) (j' i))
    (ξ := fun i => embed2 S.θ c₀ q (j i)) (by
      have e : ∀ (u : S.κ → ℂ) (v : S'.κ → ℂ), (fun i => Sum.elim u v (Sum.map j j' i)) =
        Sum.elim (fun i => u (j i)) fun i => v (j' i) := fun u v => by ext (_ | _) <;> rfl
      have := hξ.comp (Sum.map j j')
      rw [e, funext fun m => e (embed2 S.θ c₀ (p m)) (embed2 S'.θ cover (p' m))] at this
      exact this) hj'
    (by filter_upwards [hn, hj] with m u v
        exact ⟨v, fun i => (MixedShimura2.ratio_rank_zero_iff_ratios_mem k.hRK (S'.model.ne _ (hp' m))).1 u.2 _ _⟩)
  generalize hz : Sum.elim (fun i => embed2 S.θ c₀ q (j i)) (fun i => S'.θ q' (j' i) / S'.θ q' cover) = z at hSeqComparison
  have z0 : (fun o : Option _ => o.elim 1 z) ≠ 0 := fun h => one_ne_zero (congrFun h none)
  have hOptionAlgebraic : ∀ o : Option _, IsAlgebraic (kerFixedField AlgNumbers (S.θ q)) (o.elim 1 z) := by
    rintro (_ | i | i) <;> rw [← hz]
    · exact isAlgebraic_one
    · exact isAlgebraic_algebraMap (⟨_, le_sup_right (a := AlgNumbers) (Subfield.subset_closure ⟨c₀, j i, rfl⟩)⟩ : kerFixedField AlgNumbers (S.θ q))
    · exact al _ _
  have l1 := MixedShimura2.ratio_rank_le_of_dependence k.hRK n1 z0 fun c c' => by rw [div_eq_mul_inv]; exact (hOptionAlgebraic c').mul (hOptionAlgebraic c).inv
  have routing_lower_bound := ((k.hRK _ _ AlgNumbers _ _ z0 z0).1 none one_ne_zero _).2 ⟨some ∘ finSumFinEquiv.symm, by
    simpa [Function.comp_def] using hSeqComparison.comp _ finSumFinEquiv.symm.injective⟩
  obtain ⟨-, u1, hRKCondition, -⟩ := k.hRK _ _ AlgNumbers _ _ n1 hQNe
  have hAlgebraicBound := hRKCondition.1 al
  unfold thetaRatioTrDeg; omega
end SpecialPointSystem
open SpecialPointSystem

theorem core_of_theta_comparison_and_special_of_geometric_inputs (G : GeometricAndArithmeticHypotheses) (k : Inputs2) : uniformLevelBound := by
  intro ι S h
  suffices main : ∀ s a (𝒰 : Ultrafilter ℕ) (p : ℕ → (S a).A) q, (S a).sd q < s → (∀ m, p m ∈ (S a).X) → (S a).HasTaggedMatrixLimit AlgNumbers 𝒰 p q →
      ∀ᶠ m in (𝒰 : Filter ℕ), (S a).sd q + (S a).thetaRatioTrDeg (p m) ≤ (S a).sd (p m) + (S a).thetaRatioTrDeg q from
    fun a 𝒰 p q => main _ a 𝒰 p q (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => exact fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ s ih =>
  have hModelProp := fun a => (G.f.binaryTag _ _ _ (S a).θ (S a).𝒯 (S a).model).1
  have hSpecConclusion := fun a => (G.f.hDyadicTheta _ _ _ (S a).θ (S a).𝒯 _ _ _ _ (S a).model (S a).spec).2.2
  have gen : ∀ a W, Subvariety2 (S a).X (coordForm (S a).θ) W → W ⊆ (S a).X → ∃ w ∈ W, W ⊆ (S a).projectiveLocus AlgNumbers w ∧ (S a).complexDimension2 W ≤ (S a).thetaRatioTrDeg w :=
    fun a W hWidthBound periodVector3 => (hModelProp a W AlgNumbers hWidthBound MixedShimura2.algebraic_numbers_countable).imp fun w u => ⟨u.1, u.2, (mono G u.2).trans (dim_locus_eq_trdeg G k (periodVector3 u.1)).le⟩
  have pos : ∀ a (𝒰 : Ultrafilter ℕ) (p : ℕ → (S a).A) q, (S a).sd q < s + 1 → (∀ m, p m ∈ (S a).X) → (S a).HasTaggedMatrixLimit AlgNumbers 𝒰 p q →
      (∀ᶠ m in (𝒰 : Filter ℕ), 0 < (S a).thetaRatioTrDeg (p m)) →
      ∀ᶠ m in (𝒰 : Filter ℕ), (S a).sd q + (S a).thetaRatioTrDeg (p m) ≤ (S a).sd (p m) + (S a).thetaRatioTrDeg q := by
    intro a 𝒰 p q hs hp lim ev
    obtain ⟨n, b, R, hR⟩ := (h a).1 _ (locus_closed _ _ _ q) (locus_irreducible_of_algClosed G lim.1)
    obtain ⟨⟨i, e⟩, -, hi⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun (i : Fin n × ℕ) m =>
      ∃ x : (S a).A × (S (b i.1)).A, (x.1 ∈ (S a).projectiveLocus AlgNumbers q ∧ (R i.1).R x.1 x.2 ∧ 0 < i.2 ∧ i.2 ≤ (S a).thetaRatioTrDeg x.1 ∧ (S (b i.1)).thetaRatioTrDeg x.2 = 0) ∧
        (R i.1).R (p m) x.2 ∧ (S (b i.1)).sd x.2 + (R i.1).lam + (S a).thetaRatioTrDeg (p m) ≤ (S a).sd (p m) + i.2)
      (Set.finite_univ.prod (Set.finite_Iic ((S a).complexDimension2 ((S a).projectiveLocus AlgNumbers q))))).1 (by
        filter_upwards [ev, lim.ev G hp] with m u v
        obtain ⟨i, p', W, hWidthBound, periodVector3, cube_apply_eq_zero, hSpanProp2, hWBound19, hRelationCondition, hRelationConclusion⟩ := hR _ v u
        obtain ⟨w, x1, -, scaled_C_zero_add_beta_le_C_zero_aux⟩ := gen a W hWidthBound fun _ y => (cube_apply_eq_zero y).1
        exact ⟨(i, _), ⟨trivial, mono G cube_apply_eq_zero⟩, (w, p'), ⟨cube_apply_eq_zero x1, hSpanProp2 w x1, hRelationCondition, scaled_C_zero_add_beta_le_C_zero_aux, hWBound19⟩, hSpanProp2 _ periodVector3, hRelationConclusion⟩)
    obtain ⟨x, x1, scaled_C_zero_add_beta_le_C_zero_aux⟩ := exists_choice_of_eventually_exists hi
    have hp' := fun m => ((R i).mem _ _ (x1 m).2.1).2.1
    obtain ⟨q₁, q', l1, routing_lower_bound, r1, -⟩ := exists_limit k (R i) 𝒰 hp hp' (scaled_C_zero_add_beta_le_C_zero_aux.mono fun _ y => y.1)
    obtain ⟨ω, q'', exists_singleton_norm_lower_bound, hLimitCondition, -, r2⟩ := exists_limit k (R i) 𝒰 (fun m => (x1 m).1.1) hp' (Eventually.of_forall fun m => (x1 m).2.1)
    have theta_mem_projective_cone := r2 e (Eventually.of_forall fun m => (x1 m).2.2.2)
    have y2 := sd_trdeg_le_of_mem_locus G k lim.1 (exists_singleton_norm_lower_bound.mem_hom_iff_intertwines (locus_closed _ _ _ q) (Eventually.of_forall fun m => (x1 m).1))
    have hDimSplit := sd_trdeg_le_of_mem_locus G k l1.1 (l1.projectiveLocus lim)
    have hComparison := sd_trdeg_le_of_mem_locus G k hLimitCondition.1 (hLimitCondition.projectiveLocus routing_lower_bound)
    have hMemComponent2 := ((R i).mem _ _ r1).2.2.2.1
    have hEPos9 : 0 < e := (x1 0).2.2.1
    filter_upwards [ih _ 𝒰 _ q'' (by omega) hp' hLimitCondition, scaled_C_zero_add_beta_le_C_zero_aux] with m u v
    have : (S (b i)).sd (x m).2 + (R i).lam + (S a).thetaRatioTrDeg (p m) ≤ (S a).sd (p m) + e := v.2
    omega
  intro a 𝒰 p q hs hp lim
  rcases 𝒰.em fun m => 0 < (S a).thetaRatioTrDeg (p m) with h0 | h0
  · exact pos a 𝒰 p q hs hp lim h0
  obtain ⟨J, b, R, hFamilyRelation, n, N, ⟨j₀, h₀⟩, hBound⟩ := (h a).2
  suffices zero : ∀ t j, N < n j + t → ∀ (p : ℕ → (S a).A) q, (S a).sd q < s + 1 → (∀ m, p m ∈ (S a).X) → (S a).HasTaggedMatrixLimit AlgNumbers 𝒰 p q →
      (∀ᶠ m in (𝒰 : Filter ℕ), (S a).thetaRatioTrDeg (p m) = 0 ∧ ∃ p', hFamilyRelation j (p m) p') →
      ∀ᶠ m in (𝒰 : Filter ℕ), (S a).sd q ≤ (S a).sd (p m) + (S a).thetaRatioTrDeg q by
    filter_upwards [h0, zero (N + 1) j₀ (by omega) p q hs hp lim (h0.mono fun m u => ⟨by omega, h₀ _ (hp m)⟩)] with m u v
    omega
  intro t
  induction t with
  | zero => exact fun j u => absurd (hBound j).1 (by omega)
  | succ t ih4 =>
  intro j hj p q hs hp lim ev
  obtain ⟨-, g1, ⟨ζ, hZetaCondition, g2⟩, hComp⟩ := hBound j
  obtain ⟨p', hp', e1⟩ := exists_choice_of_eventually_exists (P := fun x => x ∈ (S (b j)).X) (Q := fun m x => hFamilyRelation j (p m) x ∧ (S (b j)).thetaRatioTrDeg x = 0)
    (ev.mono fun m ⟨u, x, v⟩ => by
      obtain ⟨a1, a2, a3, -⟩ := (R j).mem _ _ (g1 _ _ v).1
      exact ⟨x, a2, v, Nat.le_zero.1 ((MixedShimura2.ratio_rank_le_of_dependence k.hRK ((S a).model.ne _ a1) ((S _).model.ne _ a2) a3).trans u.le)⟩)
  obtain ⟨q₁, q', l1, routing_lower_bound, r1, r2⟩ := exists_limit k (R j) 𝒰 hp hp' (e1.mono fun _ y => (g1 _ _ y.1).1)
  have theta_mem_projective_cone := r2 0 (e1.mono fun _ y => ⟨Nat.zero_le _, y.2⟩)
  have y2 := sd_trdeg_le_of_mem_locus G k l1.1 (l1.projectiveLocus lim)
  have hDimSplit := sd_trdeg_le_of_mem_locus G k lim.1 (lim.projectiveLocus l1)
  have hMemComponent2 := ((R j).mem _ _ r1).2.2.2.1
  have fin : (∀ᶠ m in (𝒰 : Filter ℕ), (S (b j)).sd q' ≤ (S (b j)).sd (p' m) + (S (b j)).thetaRatioTrDeg q') →
      ∀ᶠ m in (𝒰 : Filter ℕ), (S a).sd q ≤ (S a).sd (p m) + (S a).thetaRatioTrDeg q := fun u => by
    filter_upwards [u, e1] with m u v
    have := (g1 _ _ v.1).2
    omega
  have hl := routing_lower_bound.ev G hp'
  rcases 𝒰.em fun m => IsOptimalAt (S (b j)).X (S (b j)).θ (S (b j)).sp ((S (b j)).projectiveLocus AlgNumbers q') (p' m) with ju | ju
  · obtain ⟨w, hWidthBound, periodVector3⟩ := exists_choice_of_eventually_exists (P := fun x => x ∈ (S (b j)).projectiveLocus AlgNumbers q' ∧ 0 < (S (b j)).thetaRatioTrDeg x)
      (Q := fun m x => p' m ∈ (S (b j)).projectiveLocus AlgNumbers x ∧ (S (b j)).sd x ≤ (S (b j)).sd (p' m) + (S (b j)).thetaRatioTrDeg x)
      (ju.mono fun m ⟨W, hWidthBound, periodVector3, cube_apply_eq_zero, hSpanProp2, hWBound19⟩ => by
        obtain ⟨w, x1, scaled_C_zero_add_beta_le_C_zero_aux, hGeneratorSpec⟩ := gen _ W hWidthBound fun _ y => (cube_apply_eq_zero y).1
        exact ⟨w, ⟨cube_apply_eq_zero x1, lt_of_lt_of_le hSpanProp2 hGeneratorSpec⟩, scaled_C_zero_add_beta_le_C_zero_aux periodVector3, (hWBound19 w x1).trans (Nat.add_le_add_left hGeneratorSpec _)⟩)
    refine fin ?_
    filter_upwards [periodVector3, pos _ 𝒰 w q' (by omega) (fun m => (hWidthBound m).1.1) ⟨routing_lower_bound.1, fun f hf =>
      ⟨fun x => Eventually.of_forall fun m => (hWidthBound m).1.2 f hf x, fun x => (routing_lower_bound.2 f hf).2 ((x.and periodVector3).mono fun _ y => y.2.1.2 f hf y.1)⟩⟩
      (Eventually.of_forall fun m => (hWidthBound m).2)] with m u v
    omega
  obtain ⟨t₁, t1, t2, hLeftConclusion⟩ := MixedShimura2.exists_finite_coeff_closed (closed_set_dimension_axioms G (S a)) (locus_closed _ _ AlgNumbers q) AlgNumbers.zero_mem
  obtain ⟨t₂, hRightFinite, hRightCondition, hRightConclusion⟩ := MixedShimura2.exists_finite_coeff_closed (closed_set_dimension_axioms G (S (b j))) (locus_closed _ _ AlgNumbers q') AlgNumbers.zero_mem
  obtain ⟨E, hEMem, E2, hESpec⟩ := MixedShimura2.exists_number_field_of_finite_subset ((((t1.union hRightFinite).insert ζ).insert (S a).ζ).insert (S (b j)).ζ)
    (Set.insert_subset (MixedShimura2.mem_algebraic_numbers_iff.2 (S _).alg) (Set.insert_subset (MixedShimura2.mem_algebraic_numbers_iff.2 (S a).alg)
      (Set.insert_subset (MixedShimura2.mem_algebraic_numbers_iff.2 hZetaCondition) (Set.union_subset t2 hRightCondition))))
  simp only [Set.insert_subset_iff, Set.union_subset_iff] at E2
  obtain ⟨hThetaMem, hBaseMem, hECondition, hZAux, hSBound⟩ := E2
  have hClosed21 := closed_of_coeff_set_subset hZAux hLeftConclusion
  have hArithInput := closed_of_coeff_set_subset hSBound hRightConclusion
  obtain ⟨c, e, hA⟩ := (S (b j)).arith E _ hEMem hArithInput
  rcases 𝒰.em fun m => ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) → ∀ x, GaloisRelated (S (b j)).X (S (b j)).θ σ (p' m) x →
    ∀ d, BoundedAlgebraicDegree E d ((S (b j)).θ x) → (S (b j)).KernelTestBounds ((S (b j)).sp x) (c * d ^ e) with hx | hx
  · have f := k.transport3 _ _ _ _ _ _ _ _ _ (S (b j)).model (S _).spec (S _).orbit E (MixedShimura2.algebraic_numbers_countable.mono hESpec).to_subtype hThetaMem _ hArithInput c e
    obtain ⟨Z, -, hEventuallySpEq⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun Z m => Z = (S (b j)).sp (p' m)) f).1 (by
      filter_upwards [hl, e1, ju, hx] with m x1 scaled_C_zero_add_beta_le_C_zero_aux hGeneratorSpec hRest12
      exact ⟨_, ⟨p' m, x1, fun c₀ i => MixedShimura2.is_algebraic_of_mem_algebraic_numbers E ((MixedShimura2.ratio_rank_zero_iff_ratios_mem k.hRK ((S _).model.ne _ (hp' m))).1 scaled_C_zero_add_beta_le_C_zero_aux.2 c₀ i), hGeneratorSpec, rfl, hRest12⟩, rfl⟩)
    refine fin (hEventuallySpEq.mono fun m u => (special_dim_le_of_mem_special G (hp' m) routing_lower_bound.1 (routing_lower_bound.mem_hom_iff_intertwines (special_closure_closed G (hp' m)) (hEventuallySpEq.mono fun m' v => ?_))).trans (Nat.le_add_right _ _))
    rw [← u, v]; exact ((S _).spec.least _ (hp' m')).1.2
  obtain ⟨F, hF⟩ := hComp c
  obtain ⟨j', -, hEventuallyExistsX⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun j' m => ∃ x,
    (x ∈ (S a).projectiveLocus AlgNumbers q ∧ n j < n j' ∧ (S a).thetaRatioTrDeg x = 0 ∧ ∃ x', hFamilyRelation j' x x') ∧ (S a).projectiveLocus E x = (S a).projectiveLocus E (p m) ∧ (S a).sd x = (S a).sd (p m))
    F.finite_toSet).1 (by
      filter_upwards [hl, e1, ju, hx, ev, lim.ev G hp] with m x1 scaled_C_zero_add_beta_le_C_zero_aux hGeneratorSpec hRest12 hModelMem n_le_T
      simp only [not_forall] at hRest12
      obtain ⟨σ, hσ, y, c1, d, hd, hWitnessSpec⟩ := hRest12
      obtain ⟨hSigmaCondition, hSigmaConclusion⟩ := ((((hSpecConclusion _ σ (hσ _ hThetaMem)).2 _ _ c1).2 E hσ).2 _ hArithInput)
      obtain ⟨σ', y', hσ', c2, id⟩ := (hA d y (hSigmaCondition.1 x1) hd fun j => hGeneratorSpec (hSigmaConclusion j)).resolve_left hWitnessSpec
      obtain ⟨x, hXConjugate, -⟩ := (S a).spec.is_galois_of_algebraic_alg_closed σ (hσ _ hBaseMem) _ (hp m)
      obtain ⟨x', hOtherXConjugate, -⟩ := (S a).spec.is_galois_of_algebraic_alg_closed σ' (hσ' _ hBaseMem) _ hXConjugate.2.1
      obtain ⟨j', m1, rho_inv_mul_rho, base_ad_cube_mul_vec⟩ := hF _ _ (g2 σ' (hσ' _ hECondition) _ _ _ _ (g2 σ (hσ _ hECondition) _ _ _ _ scaled_C_zero_add_beta_le_C_zero_aux.1 hXConjugate c1) hOtherXConjugate c2) id
      obtain ⟨f1, f2⟩ := (hSpecConclusion _ σ (hσ _ hBaseMem)).2 _ _ hXConjugate
      obtain ⟨hSigmaImage, hConstraint⟩ := (hSpecConclusion _ σ' (hσ' _ hBaseMem)).2 _ _ hOtherXConjugate
      exact ⟨j', m1, x', ⟨((hConstraint E hσ').2 _ hClosed21).1.1 (((f2 E hσ).2 _ hClosed21).1.1 n_le_T), rho_inv_mul_rho,
        (MixedShimura2.ratio_rank_zero_iff_ratios_mem k.hRK ((S a).model.ne _ hOtherXConjugate.2.1)).2 (MixedShimura2.conjugate_ratio_mem_algebraics hOtherXConjugate (MixedShimura2.conjugate_ratio_mem_algebraics hXConjugate
          ((MixedShimura2.ratio_rank_zero_iff_ratios_mem k.hRK ((S a).model.ne _ (hp m))).1 hModelMem.1))), base_ad_cube_mul_vec⟩, (hConstraint E hσ').1.trans (f2 E hσ).1, hSigmaImage.trans f1⟩)
  obtain ⟨x, x1, scaled_C_zero_add_beta_le_C_zero_aux⟩ := exists_choice_of_eventually_exists hEventuallyExistsX
  choose x' hx' using fun m => (x1 m).2.2.2
  have hRelationMem := fun m => ((hBound j').2.1 _ _ (hx' m)).1
  obtain ⟨q₂, -, exists_singleton_norm_lower_bound, -⟩ := exists_limit k (R j') 𝒰 (fun m => (x1 m).1.1) (fun m => ((R j').mem _ _ (hRelationMem m)).2.1) (Eventually.of_forall hRelationMem)
  have m1 := exists_singleton_norm_lower_bound.mem_hom_iff_intertwines (locus_closed _ _ _ q) (Eventually.of_forall fun m => (x1 m).1)
  have rho_inv_mul_rho : q ∈ (S a).projectiveLocus E q₂ := ⟨lim.1, fun f hf u => (lim.2 f (MixedShimura2.homogeneous_forms_mono _ hESpec hf)).2 (by
    filter_upwards [(exists_singleton_norm_lower_bound.2 f (MixedShimura2.homogeneous_forms_mono _ hESpec hf)).1 u, scaled_C_zero_add_beta_le_C_zero_aux] with m v w
    exact (w.1.ge (mem_own_locus _ _ (hp m))).2 f hf v)⟩
  have hThetaValueEq : ∀ y ∈ (S a).X, (S a).thetaRatioTrDeg y = growthRate E ((S a).θ y) := fun y u =>
    ((k.hRK _ _ E _ _ ((S a).model.ne y u) ((S a).model.ne y u)).2.2.2 AlgNumbers hESpec).2 fun _ => MixedShimura2.is_algebraic_of_mem_algebraic_numbers E
  have base_ad_cube_mul_vec := MixedShimura2.ratio_rank_le_of_mem_locus k.hRK ((S a).model.ne q lim.1) rho_inv_mul_rho
  rw [← hThetaValueEq _ lim.1, ← hThetaValueEq _ exists_singleton_norm_lower_bound.1] at base_ad_cube_mul_vec
  have hQValuesEq : (S a).projectiveLocus AlgNumbers q₂ = (S a).projectiveLocus AlgNumbers q := by_contra fun ne => by
    have := ((G.f.hNSucc _ _ _ (closed_set_dimension_axioms G (S a))).2.2.2.2 _ (locus_irreducible_of_algClosed G exists_singleton_norm_lower_bound.1)).2 _ (locus_irreducible_of_algClosed G lim.1)
      ((point_closure_subset_of_mem_closed (locus_closed _ _ _ q) m1).ssubset_of_ne ne)
    exact absurd (((dim_locus_eq_trdeg G k lim.1).le.trans base_ad_cube_mul_vec).trans (dim_locus_eq_trdeg G k exists_singleton_norm_lower_bound.1).ge) (not_le.2 this)
  have hEPos9 := sd_trdeg_le_of_mem_locus G k lim.1 m1
  have hLimitComparison := sd_trdeg_le_of_mem_locus G k exists_singleton_norm_lower_bound.1 (hQValuesEq.ge (mem_own_locus _ _ lim.1))
  have hInitialMem := (x1 0).2.1
  filter_upwards [ih4 j' (by omega) x q₂ (by omega) (fun m => (x1 m).1.1) exists_singleton_norm_lower_bound
    (Eventually.of_forall fun m => (x1 m).2.2), scaled_C_zero_add_beta_le_C_zero_aux] with m u v
  omega

theorem finiteness_proof (G : GeometricAndArithmeticHypotheses) (k : Inputs2) : optFiniteOfCoreAndLift := by
  intro ι S a co em V hV
  by_contra hinf
  obtain ⟨s, hSForV⟩ := ((G.f.hBinaryInput _ _ (S a).X (S a).θ).1 V hV.1).1
  obtain ⟨n, κ, K, hNCondition, hKCondition, hLower, hFirstTerm, hMulLe, hLeMulLeft⟩ := MixedShimura2.exists_countable_closed_field s
  have hClosed21 : Closed2 (S a).X (formsOver (S a).θ K) V := closed_of_coeff_set_subset (Subfield.closure_le.2 hLeMulLeft) hSForV
  have VX : V ⊆ (S a).X := by obtain ⟨T, -, rfl⟩ := hClosed21; exact fun _ h => h.1
  have hPointwiseSpec := fun x u => ((G.f.hDyadicTheta _ _ _ (S a).θ (S a).𝒯 _ _ _ _ (S a).model (S a).spec).2.1 K hKCondition x u).2
  let W := Set.Infinite.natEmbedding _ hinf
  have opt : ∀ m, ∀ T ∈ V, (W m).1 ⊆ (S a).projectiveLocus K T → ((S a).sd T : ℤ) - growthRate K ((S a).θ T) ≤ sectionMassDefect _ _ (S a).SpecialSet2 (W m).1 →
      (W m).1 = (S a).projectiveLocus K T := fun m T hT h1 h2 => by_contra fun ne => by
    have := (W m).2.2.2 _ (locus_irreducible_of_algClosed G (VX hT)) (h1.ssubset_of_ne ne) (point_closure_subset_of_mem_closed hClosed21 hT)
    rw [hPointwiseSpec T (VX hT) _ (mem_own_locus _ _ (VX hT)) subset_rfl] at this
    rw [← dim_locus_eq_trdeg G k (VX hT)] at h2
    exact absurd this (not_lt.2 h2)
  choose p p1 p2 using fun m => (G.f.binaryTag _ _ _ (S a).θ (S a).𝒯 (S a).model).1 (W m).1 K (W m).2.1 (Set.countable_coe_iff.1 hLower)
  have hPMemV : ∀ m, p m ∈ V := fun m => (W m).2.2.1 (p1 m)
  have hp := fun m => VX (hPMemV m)
  have lo : ∀ m, ((S a).sd (p m) : ℤ) - growthRate K ((S a).θ (p m)) ≤ sectionMassDefect _ _ (S a).SpecialSet2 (W m).1 := fun m => by
    have e2 : (S a).complexDimension2 (W m).1 ≤ _ := (mono G (p2 m)).trans (dim_locus_eq_trdeg G k (hp m)).le
    rw [hPointwiseSpec _ (hp m) _ (p1 m) (p2 m)]
    exact sub_le_sub_left (by exact_mod_cast e2) _
  obtain ⟨b, e, e1, e2⟩ := em n κ K hNCondition hKCondition hFirstTerm hMulLe
  obtain ⟨q, lim, routing_lower_bound⟩ := e2 (hyperfilter ℕ) p hp
  obtain ⟨i, hi⟩ := (e1 q lim.1).2
  have fin : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), (W m).1 = (S a).projectiveLocus K q := by
    filter_upwards [co b _ _ _ (fun m => ((e1 _ (hp m)).1 i).1) (routing_lower_bound i), lim.ev G hp] with m x y
    refine opt m q (lim.mem_hom_iff_intertwines hClosed21 (Eventually.of_forall hPMemV)) ((p2 m).trans (point_closure_subset_of_mem_closed (locus_closed _ _ _ _) y)) (le_trans ?_ (lo m))
    obtain ⟨-, theta_mem_projective_cone, -⟩ := (e1 q lim.1).1 i
    obtain ⟨-, y2, hDimSplit⟩ := (e1 _ (hp m)).1 i
    omega
  refine Set.Finite.notMem_hyperfilter (Set.Subsingleton.finite fun m hm m' hm' => ?_) fin
  exact W.injective (Subtype.ext (hm.trans hm'.symm))
end MixedShimura3
