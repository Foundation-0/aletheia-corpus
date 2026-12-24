/- Reading edition
Expresses subspaces as matrix kernels and counts isolated points in eigen-slices via a
pigeonhole fiber bound, establishing the step fiber estimate for Siegel space.
-/

import P.SpecialPoints.C.CoreStatementInterfaces
import P.AdditionalResults.I.IteratedExponentialTowerCalculus
import P.AdditionalResults.D.DifferentialAlgebraOfFunctionSpans

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.B.FiberCounting
open Matrix Complex MvPolynomial Filter Topology Siegel2
open GrowthBounds (ComplexDegreeBound ComplexDegreeClosureRules ComplexFunction HasBoundedGraphParametrization Le)
open Siegel2.N (isSiegelReduced)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem exists_matrix_kernel_eq {ι : Type} [Fintype ι] (U : Submodule ℂ (ι → ℂ)) : ∃ a : Matrix ι ι ℂ, ∀ x, a *ᵥ x = 0 ↔ x ∈ U := by
  classical
  obtain ⟨π, e⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  refine ⟨LinearMap.toMatrix' (LinearMap.id - U.subtype ∘ₗ π), fun x => ?_⟩
  rw [LinearMap.toMatrix'_mulVec, LinearMap.sub_apply, sub_eq_zero]
  exact ⟨fun h => h.symm.subst (motive := (· ∈ U)) (π x).2, fun h => (congrArg Subtype.val (LinearMap.congr_fun e ⟨x, h⟩)).symm⟩
theorem weightLevelSet {α β : Type} {s : Finset α} (t : Finset β) (f : α → β) (h : ∀ a ∈ s, f a ∈ t) {n : ℕ}
    (k : ∀ Q ⊆ s, (∀ x ∈ Q, ∀ x' ∈ Q, f x = f x') → Q.card ≤ n) : s.card ≤ n * t.card := by
  classical
  exact Finset.card_le_mul_card_image_of_maps_to h n fun y _ => k _ (Finset.filter_subset _ _)
    fun x m x' m' => (Finset.mem_filter.1 m).2.trans (Finset.mem_filter.1 m').2.symm
variable (hBaseInput16 : ComplexDegreeClosureRules) (netParams : EffectiveModularRelations.existsCountingInput)
include hBaseInput16 netParams
theorem first_joint_of_inputs {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] {c D : ℕ} {K : PfaffianCounting.SchemeClass c} {L : List (PfaffianCounting.hasGraphSizeBound κ)} (ok : K.ok (2 * D) L)
    {H : ν → ComplexFunction κ} (h : ∀ a, ComplexDegreeBound L D (H a)) (z : {x | ∀ a, H a x = 0}.Countable) (P : Finset (κ → ℝ))
    (hP : ∀ x ∈ P, ∀ a, H a x = 0) : P.card ≤ PfaffianCounting.slotDegree (c + 11) (2 * D) := by
  have w := fun a => ((hBaseInput16 κ L D 0 _ 0).2.2.1 (h a)).2.2.2
  have cl : IsClosed {x | ∀ a, H a x = 0} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter fun a => isClosed_eq (((w a).2.2 _ (K.out ok).2.2.1).1 0).continuous continuous_const
  have e : ∀ x, (∑ a, fun x => ‖H a x‖ ^ 2) x = 0 ↔ x ∈ {x | ∀ a, H a x = 0} := fun x => by
    rw [Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
    simp
  replace hP : ↑P ⊆ {x | ∀ a, H a x = 0} := hP
  generalize {x | ∀ a, H a x = 0} = Z at *
  have k : ∀ Q : Finset (κ → ℝ), ↑Q ⊆ {p ∈ Z | ∀ᶠ x in 𝓝 p, x ∈ Z → x = p} → Q.card ≤ PfaffianCounting.slotDegree (c + 11) (2 * D) := fun Q hQ => by
    have := netParams c K κ (2 * D) L (∑ a, fun x => ‖H a x‖ ^ 2) ∅ 1 Q ⟨ok, sum_mem fun a _ => (w a).1, le_rfl,
      fun p => ⟨C ((∑ a, fun x => ‖H a x‖ ^ 2) p), (totalDegree_C _).trans_le (Nat.zero_le _), fun x => by
        rw [Finset.piecewise_empty, eval_C]⟩, fun p m => ⟨(e p).2 (hQ m).1, fun _ u => absurd u (Finset.notMem_empty _), fun p' _ =>
          ⟨fun _ _ => by
            rw [Finset.piecewise_empty]
            exact (hQ m).2.mono fun x u v _ i _ => congrFun (u ((e x).1 v)) i, fun u => funext fun i => u i (Finset.notMem_empty i)⟩⟩⟩
    rwa [Real.one_rpow, mul_one, Finset.card_empty, zero_add, Nat.cast_le] at this
  have f : {p ∈ Z | ∀ᶠ x in 𝓝 p, x ∈ Z → x = p}.Finite := by_contra fun n =>
    let ⟨Q, u, v⟩ := Set.Infinite.exists_subset_card_eq n (PfaffianCounting.slotDegree (c + 11) (2 * D) + 1)
    Nat.not_succ_le_self _ (v.ge.trans (k Q u))
  have := cl.completeSpace_coe
  have := z.to_subtype
  refine k P fun p m => closure_minimal ?_ (f.isClosed.preimage continuous_subtype_val) (dense_iUnion_interior_of_closed
    (fun q : Z => isClosed_singleton (x := q)) (Set.iUnion_of_singleton Z) ⟨p, hP m⟩)
  refine Set.iUnion_subset fun q y u => ?_
  obtain rfl : y = q := interior_subset (s := {q}) u
  rw [mem_interior_iff_mem_nhds, nhds_subtype] at u
  exact ⟨y.2, ((eventually_comap (p := (· = y))).1 u).mono fun x u m => congrArg Subtype.val (u ⟨x, m⟩ rfl)⟩

theorem chart2 (l1 : coefficientNorm2) {g M b₁ b : ℕ} (t : HasBoundedGraphParametrization g M b₁) (hb : b₁ ≤ b) (hg : g ≤ b) (v : TensorMatrix g ℝ) (N : ℝ) (U : Submodule ℂ (LayeredIndex g M → ℂ))
    (z : {σ ∈ siegelProof g | map_mem2 v (hcLe2 σ) = N • hcLe2 σ ∧ thetaConstantAtLevel M σ ∈ U}.Countable) (P : Finset (CoordinateFamily g))
    (hP : ∀ σ ∈ P, isSiegelReduced σ ∧ map_mem2 v (hcLe2 σ) = N • hcLe2 σ ∧ thetaConstantAtLevel M σ ∈ U) : P.card ≤ GrowthBounds.slotDegree 25 (2 * (1 + b + 2 * (b * b))) := by
  classical
  obtain ⟨J, _, _, L, K, τ, s, c1, c2, -, slotLabels, widthFactor, hPowerLower, hLowerBound, hCEightLe⟩ := t
  obtain ⟨a, ha⟩ := exists_matrix_kernel_eq U
  have al := PfaffianCounting.A.function_span_algebra.1
  have ok := c2 (J ⊕ SymplecticIndex g × SymplecticIndex g) .inl (2 * (1 + b + 2 * (b * b))) (by omega) (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul hg hg])
  have pl : ∀ f, ComplexDegreeBound L b₁ f → ComplexDegreeBound (L.map (PfaffianCounting.pull (Function.Embedding.inl (β := SymplecticIndex g × SymplecticIndex g)))) b₁ fun x => f (x ∘ .inl) := fun f u =>
    ⟨(al J L 0 b₁).2.2.1 _ _ _ u.1, (al J L 0 b₁).2.2.1 _ _ _ u.2⟩
  generalize L.map (PfaffianCounting.pull (Function.Embedding.inl (β := SymplecticIndex g × SymplecticIndex g))) = L' at ok pl
  obtain ⟨D, hD, d1⟩ : ∃ D, 1 + b + 2 * (b * b) = D ∧ 1 + b₁ ≤ D := ⟨_, rfl, by omega⟩
  rw [hD] at ok ⊢
  have co : ∀ q, ComplexDegreeBound L' 1 fun x => (x (.inr q) : ℂ) := fun q => by
    simpa only [eval_X] using (hBaseInput16 _ L' 1 0 0 0).2.1 _ ((al _ L' 0 1).2.2.2.2.1 (X (.inr q)) (totalDegree_X _).le)
  have cs := fun D z => (hBaseInput16 _ L' D 0 0 0).1 z
  have mu : ∀ {n n' f f'}, ComplexDegreeBound L' n f → ComplexDegreeBound L' n' f' → n + n' ≤ D → ComplexDegreeBound L' D fun x => f x * f' x := fun {n n' f f'} u w le =>
    ((hBaseInput16 _ L' (n + n') D _ 0).2.2.1 (((hBaseInput16 _ L' n n' f f').2.2.1 u).2.2.1 w)).1 le
  have ad : ∀ {f f'}, ComplexDegreeBound L' D f → ComplexDegreeBound L' D f' → ComplexDegreeBound L' D fun x => f x + f' x := fun {f f'} u => ((hBaseInput16 _ L' D 0 f f').2.2.1 u).2.1
  have hSumDegreeBound : ∀ {ι : Type} [Fintype ι] {f : ι → ComplexFunction _}, (∀ i, ComplexDegreeBound L' D (f i)) → ComplexDegreeBound L' D fun x => ∑ i, f i x := fun {ι _ f} u => by
    have := Finset.sum_induction (s := Finset.univ) f (ComplexDegreeBound L' D) (fun _ _ => ad) (cs D 0) fun i _ => u i
    rwa [Finset.sum_fn] at this
  have om : ∀ p j, ComplexDegreeBound L' b₁ fun x => fromRows (τ (x ∘ .inl)) (1 : CoordinateFamily g) p j := Sum.rec (fun i j => pl _ (hLowerBound i j)) fun i j => cs _ ((1 : CoordinateFamily g) i j)
  obtain ⟨H, h1, h2⟩ : ∃ H : (SymplecticIndex g × Fin g) ⊕ (SymplecticIndex g × SymplecticIndex g) ⊕ LayeredIndex g M → ComplexFunction (J ⊕ SymplecticIndex g × SymplecticIndex g), (∀ k, ComplexDegreeBound L' D (H k)) ∧ ∀ x,
      (∀ k, H k x = 0) ↔ (of fun i j => x (.inr (i, j))) = hcLe2 (τ (x ∘ .inl)) ∧ map_mem2 v (of fun i j => x (.inr (i, j))) =
        N • (of fun i j => x (.inr (i, j))) ∧ thetaConstantAtLevel M (τ (x ∘ .inl)) ∈ U := by
    refine ⟨Sum.elim (fun p x => ∑ q, (x (.inr (p.1, q)) : ℂ) * fromRows (τ (x ∘ .inl)) (1 : CoordinateFamily g) q p.2 +
        -I * fromRows (τ (x ∘ .inl)) (1 : CoordinateFamily g) p.1 p.2) (Sum.elim (fun k x => ∑ q, (v k q : ℂ) * x (.inr q) + -(N : ℂ) * x (.inr k))
      fun k x => ∑ i, a k i * (s (x ∘ .inl) * thetaConstantAtLevel M (τ (x ∘ .inl)) i)), ?_, fun x => ?_⟩
    · rintro (p | k | k)
      exacts [ad (hSumDegreeBound fun q => mu (co _) (om _ _) d1) (mu (cs 1 _) (om _ _) d1),
        ad (hSumDegreeBound fun q => mu (cs b₁ _) (co _) (by omega)) (mu (cs b₁ _) (co _) (by omega)), hSumDegreeBound fun i => mu (cs 1 _) (pl _ (hCEightLe i)) d1]
    rw [Sum.forall, Sum.forall, ← ((l1 g).1 _ (widthFactor _).1).2.2.2.2, ← U.smul_mem_iff (widthFactor (x ∘ .inl)).2, ← ha, isComplexStructureAt, ← Matrix.ext_iff,
      ← Matrix.ext_iff, funext_iff, Prod.forall, Prod.forall]
    refine and_congr (forall₂_congr fun i j => ?_) (and_congr (forall₂_congr fun i j => ?_) Iff.rfl)
    · rw [Sum.elim_inl, neg_mul, add_neg_eq_zero]
      rfl
    · rw [Sum.elim_inr, Sum.elim_inl, neg_mul, add_neg_eq_zero, ← ofReal_inj]
      simp only [map_mem2, of_apply, Matrix.smul_apply, smul_eq_mul, ofReal_sum, ofReal_mul]
  choose! tt ht using fun p hp => hPowerLower p (hP p hp).1
  have := first_joint_of_inputs hBaseInput16 netParams ok h1 (Set.MapsTo.countable_of_injOn (f := fun x => τ (x ∘ .inl))
    (t := {σ ∈ siegelProof g | map_mem2 v (hcLe2 σ) = N • hcLe2 σ ∧ thetaConstantAtLevel M σ ∈ U})
    (fun x u => let ⟨p, q, r⟩ := (h2 x).1 u; ⟨(widthFactor _).1, by rwa [← p], r⟩) (fun x u y w e => funext (Sum.rec (congrFun (slotLabels e))
      fun q => congrFun₂ (((h2 x).1 u).1.trans ((congrArg hcLe2 e).trans ((h2 y).1 w).1.symm)) q.1 q.2)) z)
    (P.image fun σ => Sum.elim (tt σ) fun q => hcLe2 σ q.1 q.2) (Finset.forall_mem_image.2 fun σ m => (h2 _).2 (by
      rw [Sum.elim_comp_inl, ht σ m]
      exact ⟨rfl, (hP σ m).2⟩))
  rwa [Finset.card_image_of_injOn fun p m q m' e => (ht p m).symm.trans ((congrArg τ (funext fun i => congrFun e (.inl i))).trans
    (ht q m')), ← GrowthBounds.slotDegree_eq_head_add] at this
omit hBaseInput16 netParams

theorem step_fiber_bound_holds (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (hEstimates8 : hCoordBounds) (overflow_le_bucket_capacity : SpecialLieStructure) (map_arithmeticAction2 : LieDomainTransportByIsomorphism) : StepFiberFromInputs := fun hBaseInput16 netParams g M b₀ b₁ b N 𝔥 σ G t h0 h1 gateValues ad down2 hN U F P hF hP => by
  classical
  have hMemIff : ∀ x, x ∈ domain2 𝔥 ↔ IsAdmissibleExtension 𝔥 x := fun x => ⟨fun ⟨u, _, v, w⟩ => ⟨u, ad.2.1, (((l1 g).1 x u).2.2.2.2 _).1 w ▸ v⟩,
    fun u => ⟨u.1, _, u.2.2, (((l1 g).1 x u.1).2.2.2.2 _).2 rfl⟩⟩
  have M0 : 0 < 8 * M ^ 2 := by have := G.scaled_adjoint_product_nonneg; positivity
  choose π ζ hOneLeZ2 _ dvd_of_hat_eq_zero using G.base.mono
  replace dvd_of_hat_eq_zero : ∀ γ : SubFamily g, ∀ x ∈ siegelProof g, ∃ s : ℂ, s ≠ 0 ∧ (fun i => (ζ γ i)⁻¹ * thetaConstantAtLevel M (act2 γ.1 x) (π γ i)) = s • thetaConstantAtLevel M x := fun γ x m =>
    let ⟨s, u, w⟩ := dvd_of_hat_eq_zero γ x m
    ⟨s, fun e => pow_ne_zero _ (((routing_lower_bound g).2.1 γ).2 x m).1 (by rw [← u, e, zero_pow (by omega)]), funext fun i => by
      rw [w, mul_comm s, mul_assoc, inv_mul_cancel_left₀ fun e => zero_ne_one (α := ℂ) (by rw [← hOneLeZ2 γ i, e, zero_pow M0.ne'])]
      rfl⟩
  choose! γ 𝔨 v k1_2 k2 hLower8 hPowEq19 hMulLe18 using fun x (m : x ∈ P) => show ∃ (γ : SubFamily g) (𝔨 : Lie g) (v : TensorMatrix g ℤ), isSiegelReduced (act2 γ.1 x) ∧
      (∀ p q, |(v p q : ℝ)| ≤ b * N ^ 2) ∧ (∀ Y, map_mem2 (v.map (Int.cast : ℤ → ℝ)) Y = (N : ℝ) • Y ↔ Y ∈ project2 𝔨) ∧ hcLe2 (act2 γ.1 x) ∈ project2 𝔨 ∧
        act2 γ.1 '' lieLocus 𝔥 x = lieLocus 𝔨 (act2 γ.1 x) by
    have a := (hMemIff x).1 (hP x m).1
    obtain ⟨γ, r⟩ := G.red.1 x a.1
    obtain ⟨u, -, w⟩ := map_arithmeticAction2 g _ ((routing_lower_bound g).2.1 γ).1
    obtain ⟨𝔨, c⟩ := u 𝔥
    obtain ⟨-, hWidthBound, hExistsWitness⟩ := w _ _ c
    obtain ⟨n, -, n1, hWitnessBound, -⟩ := hExistsWitness x a.1
    rw [← funext ((routing_lower_bound g).1 γ.1)] at n n1 hWitnessBound
    replace n := n ⟨a.1, a.2.1, fun A u => ((hEstimates8 g).2.2 𝔥).2.2.1 _ a.2.2 _ ((((hEstimates8 g).2.2 𝔥).2.1 A).2 u)⟩
    obtain ⟨v, v1, v2⟩ := gateValues 𝔨 _ N (G.red.2.1 _ r) n (hWidthBound γ rfl N down2)
    obtain ⟨e1, e2, -⟩ := (overflow_le_bucket_capacity g 𝔨 _ n).2.2.2.2.2 N v ⟨down2.1, v2⟩
    exact ⟨γ, 𝔨, v, r, v1, fun Y => ⟨fun e => ((project2 𝔨).smul_mem_iff (Nat.cast_pos.2 down2.1).ne').1 (e ▸ e1 Y), e2 Y⟩, (n1 a).2.2, hWitnessBound⟩
  have hTransBound := G.le_bound.trans h0
  have a : ∀ {n j}, n ≤ b → Le j b n := Le.pairSub
  have hPolynomialBound : Le 4 b (2 * (1 + b + 2 * (b * b))) :=
    Le.mul Le.discriminant_estimates_le_bound ((Le.add (j := 1) Le.discriminant_estimates_le_bound (a le_rfl)).add (Le.mul Le.discriminant_estimates_le_bound (Le.mul (j := 0) (a le_rfl) (a le_rfl))))
  have slotLabels : Le (25 + 4) b (GrowthBounds.slotDegree 25 (2 * (1 + b + 2 * (b * b)))) := fun B => (GrowthBounds.tower_mono_base 25 (hPolynomialBound B)).trans (GrowthBounds.tower_comp 25 4 b).le
  have ch := chart2 hBaseInput16 netParams l1 t h1 hTransBound
  generalize GrowthBounds.slotDegree 25 (2 * (1 + b + 2 * (b * b))) = Δ at slotLabels ch
  refine (weightLevelSet (n := Δ) ((Fintype.piFinset fun _ => Finset.Icc (-(b * b ^ 2 : ℕ) : ℤ) (b * b ^ 2 : ℕ)) ×ˢ Finset.univ ×ˢ
      Fintype.piFinset fun _ => (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset)
    (fun x => (fun p : _ × _ => v x p.1 p.2, ⇑(π (γ x)), ζ (γ x))) (fun x m => Finset.mem_product.2
      ⟨Fintype.mem_piFinset.2 fun p => Finset.mem_Icc.2 (abs_le.1 ?_), Finset.mem_product.2 ⟨Finset.mem_univ _,
        Fintype.mem_piFinset.2 fun i => Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots M0).2 (hOneLeZ2 _ i))⟩⟩) fun Q hQ hQ' => ?_).trans ?_
  · have := (k2 x m p.1 p.2).trans (show (b : ℝ) * N ^ 2 ≤ b * b ^ 2 by gcongr)
    exact_mod_cast this
  · obtain rfl | ⟨x₀, m₀⟩ := Q.eq_empty_or_nonempty
    · exact Nat.zero_le _
    have q : ∀ x ∈ Q, x ∈ P ∧ v x = v x₀ ∧ ⇑(π (γ x)) = π (γ x₀) ∧ ζ (γ x) = ζ (γ x₀) := fun x m => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj (hQ' x m x₀ m₀)
      exact ⟨hQ m, Matrix.ext fun i j => congrFun e1 (i, j), Prod.mk.inj e2⟩
    have hGammaAt := fun x m => dvd_of_hat_eq_zero (γ x) x (hP x (q x m).1).1.1
    have p₀ := (q x₀ m₀).1
    have : Countable (MatrixFamily g ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
    have := ch ((v x₀).map Int.cast) N (U.comap (LinearMap.pi fun i => (ζ (γ x₀) i)⁻¹ • LinearMap.proj (π (γ x₀) i)))
      ((Set.countable_range fun p : SubFamily g × F => act2 (γ x₀).1 (act2 p.1.1 p.2.1)).mono fun τ ⟨u1, hMember, hActionEq⟩ => by
        obtain ⟨x, w, rfl⟩ := (hMulLe18 x₀ p₀).ge ⟨u1, sub_mem ((hLower8 x₀ p₀ _).1 hMember) (hPowEq19 x₀ p₀)⟩
        obtain ⟨s, s0, e⟩ := dvd_of_hat_eq_zero (γ x₀) x w.1
        obtain ⟨y, hYMem, y2, hYProperty⟩ := hF x ((hMemIff x).2 ⟨w.1, ad.2.1, by simpa using add_mem w.2 ((hMemIff _).1 (hP _ p₀).1).2.2⟩)
          ((U.smul_mem_iff s0).1 (e.subst (motive := (· ∈ U)) hActionEq))
        obtain ⟨δ, -, rfl⟩ := G.base.sep y y2.1 x w.1 hYProperty
        exact ⟨(δ, ⟨y, hYMem⟩), rfl⟩) (Q.image fun x => act2 (γ x).1 x) (Finset.forall_mem_image.2 fun x m => by
        obtain ⟨u, e1, e2, hUProperty⟩ := q x m
        obtain ⟨s, -, e⟩ := hGammaAt x m
        rw [← e1, ← e2, ← hUProperty]
        exact ⟨k1_2 x u, (hLower8 x u _).2 (hPowEq19 x u), e.symm.subst (motive := (· ∈ U)) (U.smul_mem s (hP x u).2.1)⟩)
    rwa [Finset.card_image_of_injOn fun x m x' m' e => (hP x (q x m).1).2.2 x' (q x' m').1 (by
      obtain ⟨⟨s, s0, u⟩, s', s1, u'⟩ := And.intro (hGammaAt x m) (hGammaAt x' m')
      rw [(q x m).2.2.1, (q x m).2.2.2, show act2 (γ x).1 x = _ from e] at u
      rw [(q x' m').2.2.1, (q x' m').2.2.2, u] at u'
      exact ⟨s'⁻¹ * s, mul_ne_zero (inv_ne_zero s1) s0, by rw [mul_smul, u', inv_smul_smul₀ s1]⟩)] at this
  have c0 : Fintype.card (LayeredIndex g M) ≤ b := by simpa [two_mul] using G.le.2.trans h0
  have c1 : Le 1 b (Fintype.card (SymplecticIndex g)) := ((a hTransBound).add (a hTransBound)).of_le2 (by simp)
  have c2 : Le 3 b (b * b ^ 2) := (a le_rfl).mul (Le.pow (j := 0) (a le_rfl) Le.discriminant_estimates_le_bound)
  rw [Finset.card_product, Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Finset.card_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_prod,
    show (Finset.Icc (-(b * b ^ 2 : ℕ) : ℤ) (b * b ^ 2 : ℕ)).card = b * b ^ 2 + b * b ^ 2 + 1 by rw [Int.card_Icc]; omega]
  refine GrowthBounds.up (GrowthBounds.le_E_one_of_Le (G.hundred_le_lam.mono h0) (Le.mono (j := 25 + 4 + 1) (Le.mul slotLabels
    (Le.mono (j := 8) (Le.mul (((c2.add c2).add Le.discriminant_estimates_le_bound).pow ((c1.mul c1).mul (c1.mul c1)).mono) (Le.mul ((a c0).pow (a c0))
      (Le.pow (j := 4) ?_ (a c0))))))))
  exact (Le.mul Le.discriminant_estimates_le_bound (Le.pow (j := 1) (a (G.le.1.trans h0)) Le.discriminant_estimates_le_bound)).of_le2
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _))

end PureShimuraBounds2.B.FiberCounting
