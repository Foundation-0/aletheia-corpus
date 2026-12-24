/- Reading edition
Defines the coordinate budget of an admissible bounded integer vector and shows that the
chart-level comparison condition is polynomially definable and reduces to the uniform
power comparison along charts.
-/

import P.Shimura.P.ProductChartsForMixedPoints
import P.MixedShimura.R.RankEquationsForProjectedSpans
import P.MixedShimura.T.TangentComparisonAndTraceIdentities

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.N
open Matrix Complex Filter Topology Metric MvPolynomial PureShimura2 PureShimura2.N PureShimura2.N.ComplexStructureProjections MixedDatum
open Siegel2 (CoordinateFamily MatrixFamily SymplecticIndex NonzeroScalarProportional HasTranscendenceDegreeAtMost intToRat)
open Siegel2.Count2 (expMap)
open Siegel2.Count2.flagWeightsSatisfy (upperRightBlock2)
open PureShimura2.N.HeightCounting (polynomialFunctions2)
open PureShimura2.N.HolomorphicSliceChart (logHeight2 mul_adjoint_eq_one)
open MixedShimura2.N (chartData2)
variable {g r : ℕ} {B : MixedDatum g} {α β : Type}

abbrev LayeredIndex (B : MixedDatum g) (r : ℕ) := ((SymplecticIndex (g + r) × SymplecticIndex (g + r)) × SymplecticIndex (g + r) × SymplecticIndex (g + r)) ⊕ Fin B.E.n × Fin B.E.n
def lowerBlock {R : Type} (d : LayeredIndex B r → R) : SquareMatrix B.E.n R := of fun i j => d (.inr (i, j))
def TaggedMatrixRank (μ : ℕ × ℕ) (d : LayeredIndex B r → ℂ) (T : CoordinateFamily (g + r)) : Prop :=
  MixedShimura2.exists_lift_embedding (chartData2 fun e => d (.inl e)) T ≤ μ.1 ∧ MixedShimura2.periodGraphPairRank (chartData2 fun e => d (.inl e)) T ≤ μ.2
def UniformPowerComparison (μ : ℕ × ℕ) (d : LayeredIndex B r → ℂ) (x : B.P r) : Prop := TaggedMatrixRank μ d x.1 ∧ B.E.PreservesPeriodFlag (lowerBlock d) (B.flipFirstBlock x)
def degreePair (l : B.L r) (x : B.P r) : ℕ × ℕ := (MixedShimura2.exists_lift_embedding (MixedShimura2.degreeBlock l.1) x.1, MixedShimura2.periodGraphPairRank (MixedShimura2.degreeBlock l.1) x.1)
structure GaussianFiltrationData (l : B.L r) (Y : ℝ) (v : LayeredIndex B r → ℤ) : Prop where
  rowSchedule : ∀ e, |(v e : ℝ)| ≤ Y
  sp : (chartData2 fun e => (v (.inl e) : ℂ)) = MixedShimura2.degreeBlock l.1
  du : ∃ L : SymplecticIndex (g + r) × SymplecticIndex (g + r) → MatrixFamily (g + r) ℤ, (∀ k i j, |(L k i j : ℝ)| ≤ Y) ∧
    ∀ W, W ∈ MixedShimura2.degreeBlock l.1 ↔ ∀ k, (MixedShimura2.toC (intToRat (L k)) * W).trace = 0
  pj : ∃ N, B.E.IsCellProjection l.2 N (lowerBlock v)
theorem comparison_iff (a : OptimalSubvarietyInputs) (b : LieAndAnalyticInputs) {l : B.L r} {Y v} (h : GaussianFiltrationData l Y v) {p x : B.P r} (hp : IsAdmissibleExtension l p) (hx : x ∈ B.X r) :
    UniformPowerComparison (degreePair l p) (fun e => v e) x ↔ IsAdmissibleExtension l x := by
  obtain ⟨N, pj⟩ := h.pj
  refine and_congr (by rw [TaggedMatrixRank, h.sp]; exact (((a.l.rankBound g r).1 _ _ hp.1).1 _ hx.1).symm)
    (((b.overflow_le_bucket_capacity _ _ _ (negStep.torsionCompat_of_admissible hp.2)).2.2.2.2.2.2.2.2 N _ pj _ (paired_point_mem_domain hx)).trans ⟨fun u => ?_, negStep.torsionCompat_of_admissible⟩)
  exact ((b.hBlock5 _ _ _).1 hp.2).1 _ (negStep.mem_lie_domain_iff_admissible b.overflow_le_bucket_capacity b.energyBounds hp.2 u)

abbrev BoundedDegreeHomogeneousFamily (α β : Type) (δ : ℕ) := {f : β → MvPolynomial α ℂ // ∀ k, ∃ e ≤ δ, (f k).IsHomogeneous e}
variable (Θ : B.P r → α → ℂ) {δ : ℕ}
def PointCountHypotheses (c : ℝ) (f : BoundedDegreeHomogeneousFamily α β δ) (Y : ℝ) (p : B.P r) (l : B.L r) : Prop :=
  (∀ k, eval (Θ p) (f.1 k) = 0) ∧ MixedShimura2.IsReducedMixedPoint c p.1 ∧ IsAdmissibleExtension l p ∧ ∃ v, GaussianFiltrationData l Y v
def HasLocalDeformation (f : BoundedDegreeHomogeneousFamily α β δ) (p : B.P r) (l : B.L r) : Prop := ∃ (Y : ℝ) (v : LayeredIndex B r → ℤ) (p' : B.P r) (x : ℂ → B.P r) (d : ℂ → LayeredIndex B r → ℂ),
  GaussianFiltrationData l Y v ∧ IsAdmissibleExtension l p' ∧ LocalModelGrowth x ∧ x 0 = p ∧ Siegel2.IsHolomorphicAtIdentity d ∧ (d 0 = fun e => (v e : ℂ)) ∧ HasTranscendenceDegreeAtMost 1 d ∧
    ∀ t ∈ ball (0 : ℂ) 1, (∀ k, eval (Θ (x t)) (f.1 k) = 0) ∧ UniformPowerComparison (degreePair l p') (d t) (x t)
variable {Θ}
theorem vanishing_iff_of_related (f : BoundedDegreeHomogeneousFamily α β δ) {x y : α → ℂ} (h : NonzeroScalarProportional x y) : (∀ k, eval x (f.1 k) = 0) ↔ ∀ k, eval y (f.1 k) = 0 := by
  obtain ⟨s, s0, rfl⟩ := h
  refine forall_congr' fun k => ?_
  obtain ⟨e, -, u⟩ := f.2 k
  rw [HeightCounting.hom u, mul_eq_zero, or_iff_right (pow_ne_zero _ s0)]
theorem conj_eq {D : Datum2} {u v G G' : SquareMatrix D.n ℂ} (a : isAutomorphismMatrix D G) (a' : isAutomorphismMatrix D G') (e : G' = u * G) (c : u * v = v * u) :
    logHeight2 G' * v * G' = logHeight2 G * v * G := by
  refine cancel_left_of_det_ne_zero a'.1.ne_zero ?_
  rw [← mul_assoc, ← mul_assoc, mul_adjoint_eq_one a', one_mul, e, mul_assoc u, ← mul_assoc G, ← mul_assoc G, mul_adjoint_eq_one a, one_mul, ← mul_assoc,
    ← mul_assoc, c]
theorem ad_mem_bot {D : Datum2} {x : Vec2 D.n ℂ} (h : IsIntegerValued x) (i j : Fin D.n) : ad D.L ℂ x i j ∈ (⊥ : Subring ℂ) := by
  simp only [PureShimura2.ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul]
  exact sum_mem fun k _ => mul_mem (h k) (intCast_mem _ _)

theorem forms2 {K : ℕ} {κ : Type} {Λ : (Fin K → ℂ) →ₗ[ℂ] CoordinateFamily (g + r)} {Z : (Fin K → ℂ) →ₗ[ℂ] Vec2 B.E.n ℂ} {A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ}
    (z : (∀ ζ, IsIntegerValued ζ → ∀ a b, Λ ζ a b ∈ (⊥ : Subring ℂ)) ∧ preservesIntegerVectors Z ∧ preservesIntegerVectors A) {c : ℝ} (hc : 0 ≤ c) : ∃ c' : ℝ, 1 ≤ c' ∧
    ∀ (l : B.L r) Y v, 1 ≤ Y → GaussianFiltrationData l Y v → ∃ A' : (Fin K → ℂ) →ₗ[ℂ] ((SymplecticIndex (g + r) × SymplecticIndex (g + r)) ⊕ MixedShimura2.EuclideanPlane B.E.n) ⊕ κ → ℂ, preservesIntegerVectors A' ∧
      (∀ s, A' s = 0 → upperRightBlock2 (Λ s) ∈ MixedShimura2.degreeBlock l.1 ∧ Commute (lowerBlock fun e => (v e : ℂ)) (ad B.E.L ℂ (Z s)) ∧ A s = 0) ∧
      ∀ ζ, ∀ W ∈ MixedShimura2.degreeBlock l.1, ∀ w, (∀ i j, ‖upperRightBlock2 (Λ ζ) i j - W i j‖ ≤ c) → Commute (lowerBlock fun e => (v e : ℂ)) (ad B.E.L ℂ w) →
        ‖Z ζ + w‖ ≤ c → (∀ k, ‖A ζ k‖ ≤ c) → ∀ k, ‖A' ζ k‖ ≤ c' * Y := by
  obtain ⟨b, hBCondition, hb⟩ := HeightCounting.finalCost (D := B.E)
  obtain ⟨m, m0, hm⟩ : ∃ m : ℝ, 0 ≤ m ∧ m = (g + r : ℕ) + (g + r : ℕ) := ⟨_, by positivity, rfl⟩
  have p1 : 0 ≤ m * m * c := by positivity
  have p2 : 0 ≤ b * c := by positivity
  refine ⟨m * m * c + b * c + c + 1, by linarith, fun l Y v y h => ?_⟩
  obtain ⟨L, l1, hLBound⟩ := h.du
  have hMatrixNormLeY : ‖(fun i j => (v (.inr (i, j)) : ℂ) : hasGraphSizeBound B.E.n)‖ ≤ Y := (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i =>
    (pi_norm_le_iff_of_nonneg (by linarith)).2 fun j => (Complex.norm_intCast _).trans_le (h.rowSchedule _)
  replace hb : ∀ w i j, ‖(ad B.E.L ℂ w * (lowerBlock fun e => (v e : ℂ)) - (lowerBlock fun e => (v e : ℂ)) * ad B.E.L ℂ w) i j‖ ≤ _ := fun w => hb w _
  have hEntriesMemBot : ∀ i j, (lowerBlock fun e => (v e : ℂ)) i j ∈ (⊥ : Subring ℂ) := fun _ _ => intCast_mem _ _
  generalize (lowerBlock fun e => (v e : ℂ)) = V at *
  refine ⟨sumLinear (sumLinear (LinearMap.pi fun k => traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ (MixedShimura2.toC (intToRat (L k))) ∘ₗ upperRightBlock2 ∘ₗ Λ)
    (entryLinear ∘ₗ (LinearMap.mulRight ℂ V - LinearMap.mulLeft ℂ V) ∘ₗ negStep.adLinear B.E.L ℂ ∘ₗ Z)) A, fun ζ u => ?_, fun s u =>
      ⟨(hLBound _).2 fun k => congrFun u (.inl (.inl k)), (sub_eq_zero.1 (Matrix.ext fun i j => congrFun u (.inl (.inr (i, j))))).symm,
        funext fun k => congrFun u (.inr k)⟩, fun ζ W hWidthBound w periodVector3 hWAux hWCondition hWSpec => ?_⟩
  · rintro ((k | ⟨i, j⟩) | k)
    · exact (MixedShimura2.N.sum_entries_eq_trace (L k) (Λ ζ)).subst (motive := (· ∈ (⊥ : Subring ℂ)))
        (sum_mem fun e _ => mul_mem (intCast_mem _ _) (z.1 ζ u _ _))
    · exact sub_mem (sum_mem (t := Finset.univ) fun e _ => mul_mem (ad_mem_bot (z.2.1 ζ u) i e) (hEntriesMemBot e j))
        (sum_mem (t := Finset.univ) fun e _ => mul_mem (hEntriesMemBot i e) (ad_mem_bot (z.2.1 ζ u) e j))
    · exact z.2.2 ζ u k
  · rintro ((k | ⟨i, j⟩) | k)
    · have := MixedShimura2.N.norm_trace_mul_le_of_entry_bounds (Y := upperRightBlock2 (Λ ζ) - W) (l1 k) periodVector3
      rw [Matrix.mul_sub, trace_sub, (hLBound W).1 hWidthBound k, sub_zero, ← hm] at this
      exact this.trans (by nlinarith)
    · have := (hb (Z ζ + w) i j).trans (mul_le_mul (mul_le_mul_of_nonneg_left hWCondition hBCondition) hMatrixNormLeY (norm_nonneg _) p2)
      rw [negStep.ad_add, add_mul, mul_add, hWAux.eq, add_sub_add_right_eq_sub] at this
      exact this.trans (by nlinarith)
    · exact (hWSpec k).trans (by nlinarith)

section
variable {K : ℕ} {κ : Type} {X : (Fin K → ℂ) → B.P r} {Λ z₀ G Z} {A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ} {goodPred 𝔉 c F}
  (h : CoverData Θ X Λ z₀ G Z A goodPred 𝔉 c F) (μ : ℕ × ℕ)
def IsAdmissiblePoint (_ : CoverData Θ X Λ z₀ G Z A goodPred 𝔉 c F) (μ : ℕ × ℕ) (d : LayeredIndex B r → ℂ) (ζ : Fin K → ℂ) : Prop :=
  (TaggedMatrixRank μ d (Λ ζ) ∧ B.E.PreservesPeriodFlag (logHeight2 (G ζ) * lowerBlock d * G ζ) z₀) ∧ goodPred ζ
theorem chart_condition_definable (a : OptimalSubvarietyInputs) : ProductDatumExists (polynomialFunctions2 (LayeredIndex B r ⊕ Fin K)) fun x => IsAdmissiblePoint h μ (fun e => x (.inl e)) fun j => x (.inr j) := by
  obtain ⟨L, _, R, hR⟩ := MixedShimura2.N.exists_rank_and_tangent_equations a.k (g + r) μ.1 μ.2 (SymplecticIndex (g + r) × SymplecticIndex (g + r))
  have p : HasPolynomialCoordinates (polynomialFunctions2 (LayeredIndex B r ⊕ Fin K)) fun x j => x (.inr j) := fun j => coord_mem_polynomialFunctions (Sum.inr j)
  obtain ⟨p1, p2⟩ := h.pm _ _ p
  have hMatrixCoords : BoundedEntries (polynomialFunctions2 (LayeredIndex B r ⊕ Fin K)) fun x => lowerBlock fun e => x (.inl e) := fun i j => coord_mem_polynomialFunctions (Sum.inl (Sum.inr (i, j)))
  have hSumCoords : HasPolynomialCoordinates (polynomialFunctions2 (LayeredIndex B r ⊕ Fin K)) fun x => Sum.elim (fun e => x (.inl (.inl e))) (MixedShimura2.pairEntry (Λ fun j => x (.inr j))) := by
    rintro (e | e)
    exacts [coord_mem_polynomialFunctions (Sum.inl (Sum.inl e)), linearMap_comp_mem p (entryLinear ∘ₗ Λ) e]
  have hCombinedMap : ProductDatumExists (polynomialFunctions2 (LayeredIndex B r ⊕ Fin K)) fun x => TaggedMatrixRank μ (fun e => x (.inl e)) (Λ fun j => x (.inr j)) :=
    ⟨L, inferInstance, fun x l => eval (Sum.elim (fun e => x (.inl (.inl e))) (MixedShimura2.pairEntry (Λ fun j => x (.inr j)))) (R l),
      fun l => polynomial_comp_mem hSumCoords (R l), fun x => (hR _ _).1.symm⟩
  exact (hCombinedMap.conj2 (cancels_condition_definable (((inverse_entries_mem p1).mul hMatrixCoords).mul p1) z₀)).conj2 p2
variable {μ}
theorem chart_condition_iff_comparison (b : LieAndAnalyticInputs) {ζ d} (t : movesTo B.E (G ζ) z₀ (B.flipFirstBlock (X ζ))) : IsAdmissiblePoint h μ d ζ ↔ UniformPowerComparison μ d (X ζ) ∧ goodPred ζ := by
  rw [IsAdmissiblePoint, UniformPowerComparison, h.fst, (((b.aut _).2.2 _ h.mem).2.2.2 _ _ (h.aut ζ) t).2.2, inv_eq_right_inv (mul_adjoint_eq_one (h.aut ζ))]
theorem translate3 (a : OptimalSubvarietyInputs) {l : B.L r} {Y v p} (hWitness : GaussianFiltrationData l Y v) (hp : IsAdmissibleExtension l p) {ζ t} (e1 : upperRightBlock2 (Λ t) ∈ MixedShimura2.degreeBlock l.1)
    (e2 : Commute (lowerBlock fun e => (v e : ℂ)) (ad B.E.L ℂ (Z t))) (e3 : A t = 0) (u : IsAdmissiblePoint h μ (fun e => v e) ζ) :
    IsAdmissiblePoint h μ (fun e => v e) (ζ + t) := by
  obtain ⟨hRankLeft, hRankRight⟩ := ((a.l.rankBound g r).1 _ _ hp.1).2.1 (Λ ζ) (Λ t) e1
  rw [IsAdmissiblePoint, conj_eq (h.aut ζ) (h.aut _) (h.add ζ t e3).1
    (((Commute.one_right _).add_right e2).add_right ((e2.pow_right 2).smul_right _)).eq.symm, TaggedMatrixRank, hWitness.sp, map_add, hRankLeft, hRankRight, ← hWitness.sp]
  exact ⟨u.1, (h.add ζ t e3).2 u.2⟩
theorem upper_companion (b : LieAndAnalyticInputs) {l : B.L r} {Y v p'} (hWitness : GaussianFiltrationData l Y v) (hp' : IsAdmissibleExtension l p') (f : BoundedDegreeHomogeneousFamily α β δ) {p} (hp : p ∈ 𝔉)
    (k : Siegel2.Count2.Germ (fun d ζ => (∀ k, eval (F (expMap ζ)) (f.1 k) = 0) ∧ IsAdmissiblePoint h (degreePair l p') d ζ) v p) : HasLocalDeformation Θ f (X p) l := by
  obtain ⟨d, ζ, h1, h2, rfl, h4, h5, hZetaAux, h7⟩ := k
  choose H H0 hH using h7
  obtain ⟨b1, b2⟩ := h.arithmetic_action_preserves_curve ζ h2 hp
  obtain ⟨ρ, r1, r2⟩ := HeightCounting.exists_scale_ball (b1.eventually_analyticAt.and (h1.eventually_analyticAt.and (b2.and
    (hZetaAux.and (eventually_all.2 fun e => eventually_all.2 (hH e))))))
  have o := HeightCounting.holomorphic (f := fun s => lexKey (X (ζ s))) fun t ht => (r1 t ht).1
  refine ⟨Y, v, p', fun t => X (ζ (ρ * t)), fun t => d (ρ * t), hWitness, hp', ⟨⟨fun i => o (.inl i), fun t ht => (r1 t ht).2.2.1.1.1⟩,
      fun i => o (.inr i), fun t ht => (r1 t ht).2.2.1.1.2, by_contra fun n => h5 (r2 (fun s => ζ s = ζ 0) fun t ht =>
        (r1 t ht).2.2.1.2.2.2 (r1 t ht).2.2.2.1.2.2 (by_contra fun m => n ⟨t, ht, by simpa only [mul_zero] using m⟩))⟩,
    by simp only [mul_zero], HeightCounting.holomorphic (f := d) fun t ht => (r1 t ht).2.1, by simp only [mul_zero, h4],
    fun j => ⟨H (j 0) (j 1), H0 _ _, fun t ht => ?_⟩, fun t ht => ⟨(vanishing_iff_of_related f (r1 t ht).2.2.1.2.2.1).1 (r1 t ht).2.2.2.1.1,
      ((chart_condition_iff_comparison h b (r1 t ht).2.2.1.2.1).1 (r1 t ht).2.2.2.1.2).1⟩⟩
  refine (congrArg (eval · _) (funext fun i => ?_)).trans ((r1 t ht).2.2.2.2 (j 0) (j 1))
  fin_cases i <;> rfl
end

theorem left_independent_input_proof (a : OptimalSubvarietyInputs) (b : LieAndAnalyticInputs) [Fintype α] [Fintype β] {𝔊} (h : IsCovered2 Θ 𝔊) {c₁ ε : ℝ} (hc : 0 < c₁) (hε : 0 < ε) (μ : ℕ × ℕ) :
    SubringCounting ε (PointCountHypotheses (β := β) (δ := δ) Θ c₁) (HasLocalDeformation Θ) {q | q.1 ∈ 𝔊 ∧ degreePair q.2 q.1 = μ} := by
  classical
  obtain ⟨K, κ, _, X, Λ, z₀, G, Z, A, goodPred, 𝔉, c, F, h, s⟩ := h
  obtain ⟨C₁, hRankConstant⟩ := (a.l.rankBound g r).2 c₁ hc
  obtain ⟨C, hC⟩ := exists_germ_of_card_gt a.G.closureProp2 δ (((SymplecticIndex (g + r) × SymplecticIndex (g + r)) ⊕ MixedShimura2.EuclideanPlane B.E.n) ⊕ κ) β (fun ζ m => (h.box ζ m).1) h.hAnalytic2
    (chart_condition_definable h μ a) hε
  obtain ⟨x₁, x1⟩ := Finite.exists_le fun e : Fin K × SymplecticIndex (g + r) × SymplecticIndex (g + r) => ‖upperRightBlock2 (Λ (Pi.single e.1 1)) e.2.1 e.2.2 - 0‖
  obtain ⟨x₂, hZBasisNormBound⟩ := Finite.exists_le fun j : Fin K => ‖Z (Pi.single j 1) + 0‖
  obtain ⟨x₃, hABasisNormBound⟩ := Finite.exists_le fun e : Fin K × κ => ‖A (Pi.single e.1 1) e.2‖
  obtain ⟨c₂, c0⟩ := Finite.exists_le ![0, c, C₁, x₁, x₂, x₃]
  obtain ⟨c', hConstantCondition, hConstantBound⟩ := forms2 h.int (c0 0)
  refine ⟨C * c' ^ ε, fun f Y S l y hS hcard => ?_⟩
  obtain ⟨S', hS', rfl⟩ := (Finset.subset_set_image_iff (s := 𝔉) (f := X)).1 fun p hp => s (hS p hp).1.1
  replace hS := fun ζ (m : ζ ∈ S') => hS _ (Finset.mem_image_of_mem _ m)
  have rk : ∀ ζ ∈ S', degreePair (l (X ζ)) (X ζ) = μ := fun ζ m => (hS ζ m).1.2
  choose! v hWitness using fun ζ m => (hS ζ m).2.2.2.2
  have y' : Y ≤ c' * Y := le_mul_of_one_le_left (by linarith) hConstantCondition
  have hPointwiseOnS := fun ζ (m : ζ ∈ S') => (h.arithmetic_action_preserves_curve (fun _ => ζ) analyticAt_const (hS' m)).2.self_of_nhds
  have ad : ∀ p' ∈ S', ∀ p ∈ S', UniformPowerComparison μ (fun e => v p' e) (X p) ↔ IsAdmissibleExtension (l (X p')) (X p) := fun p' m' p m => by
    rw [← rk p' m']
    exact comparison_iff a b (hWitness p' m') (hS p' m').2.2.2.1 (hPointwiseOnS p m).1
  obtain ⟨p, hp, p', hp', k⟩ := hC (c' * Y) S' v f.1 (y.trans y')
    (fun k => (f.2 k).elim fun e u => u.2.totalDegree_le.trans u.1)
    (fun p m => ⟨hS' m, (vanishing_iff_of_related f (hPointwiseOnS p m).2.2.1).2 (hS p m).2.1, (chart_condition_iff_comparison h b (hPointwiseOnS p m).2.1).2 ⟨(ad p m p m).2 (hS p m).2.2.2.1,
      (h.box p (hS' m)).2.2.2⟩, fun e => ((hWitness p m).rowSchedule e).trans y'⟩)
    (fun p' m' => by
      obtain ⟨A', a1, a2, a3⟩ := hConstantBound _ Y _ y (hWitness p' m')
      refine ⟨A', a1, fun j => a3 _ 0 (zero_mem _) 0 (fun i i' => (x1 (j, i, i')).trans (c0 3))
        (by rw [negStep.eq_zero_of_ad_eq_zero]; exact Commute.zero_right _) ((hZBasisNormBound j).trans (c0 4)) fun k => (hABasisNormBound (j, k)).trans (c0 5),
        fun t ζ e => translate3 h a (hWitness p' m') (hS p' m').2.2.2.1 (a2 t e).1 (a2 t e).2.1 (a2 t e).2.2, fun p m u => ?_⟩
      have u1 := ((chart_condition_iff_comparison h b (hPointwiseOnS p m).2.1).1 u).1
      obtain ⟨W, hWidthBound, periodVector3⟩ := hRankConstant _ _ (hS p m).2.2.1 ((ad p' m' p m).1 u1).1
      obtain ⟨-, b1, b2, -⟩ := h.box p (hS' m)
      rw [h.fst] at periodVector3
      refine a3 p W hWidthBound _ (fun i j => (periodVector3 i j).trans (c0 2)) ?_ (b2.trans (c0 1)) fun k => (b1 k).trans (c0 1)
      rw [negStep.ad_smul]
      exact Commute.smul_right (HeightCounting.genericFiberMap b.aut (paired_point_mem_domain (hPointwiseOnS p m).1) (v := lowerBlock (v p')) u1.2) _)
    (by
      rw [Real.mul_rpow (by linarith) (by linarith), ← mul_assoc]
      exact hcard.trans_le (Nat.cast_le.2 Finset.card_image_le))
  rw [← rk p' hp'] at k
  exact ⟨_, Finset.mem_image_of_mem _ hp, _, Finset.mem_image_of_mem _ hp', upper_companion h b (hWitness p' hp') (hS p' hp').2.2.2.1 f (hS' hp) k⟩
end MixedShimura3.N
