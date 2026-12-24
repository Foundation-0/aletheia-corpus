/- Reading edition
Proves existence of a uniform factorial exponent making scaled local data lower
unitriangular, and combines generic lift bounds with Ackermann growth to obtain explicit
étale lift bounds.
-/

import P.SpecialPoints.L.LieLatticeBoundFrameworks

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.LocalizedEtaleBounds
open PureShimura2 PureShimura2.BinaryPolynomial2 PureShimura2.BinaryPolynomial2.W Matrix Module PureShimura2.L Filter
open PureShimura2.Lie (Sub)

variable {n c₀ : ℕ} {L : LieLattice2 n} {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]
local notation3 "∀* "(...)", "r:(scoped p => Filter.Eventually p (hyperfilter ℕ : Filter ℕ)) => r
section
variable {q : (ℕ → ℂ) →+* K} {hs : Function.Surjective q} {hq : ∀ a b, q a = q b ↔ ∀* k, a k = b k}
  {O : ℕ → ValuationSubring ℂ} {β : ℕ → ℂ}
set_option maxHeartbeats 800000 in
include hs hq in
theorem exists_lower_unitriangular_index (hCore14 : ToralNormalizerStability) {J} (hIndexJ : J ∈ periodPoints2 L) {U : ℕ → Condition n ℂ} (d : ∀ k, Loc L ι c₀ (O k) (β k) (U k)) (s : ∀ k, offDiagonalScaled (d k))
    (hQ : ∀ r : ℚ, ∀* k, β k * r ∈ O k) : ∃ k, DualityCondition L (O k) (β k ^ (k + 1)) (U k) := by_contra fun h => by
  simp only [DualityCondition, not_exists, not_forall] at h
  choose x x1 scaled_C_zero_add_beta_le_C_zero_aux hNonzeroRow using h
  have hβ := fun k => (d k).wittVariables.1
  have z : ∀ k, β k ≠ 0 := fun k z => hNonzeroRow k fun i => by simp [z]
  have := charZero_of_injective_ringHom (q.comp (Pi.constRingHom ℕ ℂ)).injective
  have := curve_valuation_ratio_cases hs
  replace hQ : ∀ r : ℚ, (r : K) ∈ ring hs hq hβ := fun r =>
    ⟨_, ⟨1, by simpa using hQ r⟩, map_ratCast (q.comp (Pi.constRingHom ℕ ℂ)) r⟩
  have := charZero_of_injective_ringHom ((IsLocalRing.residue _).comp ((Rat.castHom K).codRestrict _ hQ)).injective
  have s1 : ∀ {M : Type} [MulAction ℂ M] k j (a : M), β k • β k ^ j • a = β k ^ (j + 1) • a := fun k j a => by
    rw [pow_succ', mul_smul]
  refine (forall_mem_ring_iff (hs := hs) (hq := hq) (hβ := hβ) (x := x)).not.2 (fun ⟨j, h⟩ => ?_) fun i => by_contra fun ht => ht ?_
  · obtain ⟨k, a, b⟩ := (h.and (Nat.hyperfilter_le_atTop (eventually_ge_atTop j))).exists
    exact hNonzeroRow k fun i => pow_mul_mem_of_le3 hβ (Nat.le_succ_of_le b) (a i)
  choose 𝔱 t1 t2 hEstimate13 using fun k => (d k).tor.2.2
  choose f f1 f2 using fun k => exists_fin_spanning_family2 (S := {z ∈ (d k).Z | residualTerm2 c₀ (ad L ℂ z)}) ⟨zero_mem _, by
    rw [residualTerm2, ← Finset.mul_prod_erase _ _ (a := 0) (by simp), map_mul]; simp [ad_zero]⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Vec2 n K →ₗ[K] Matrix ι ι K, ∀ y, ρ (u q y) = hProdNonneg3 q fun k => (d k).ρ (y k) :=
    ⟨Fintype.linearCombination K fun p => hProdNonneg3 q fun k => (d k).ρ (Pi.single p 1), fun y => (ultraMatrix_sum_smul q y _).trans
      (congrArg _ (funext fun k => by simp only [← map_smul, ← map_sum, ← pi_eq_sum_univ']))⟩
  let g : (∀ k, (d k).Γ) →* GL (Fin n) K × GL ι K := .prod
    (MonoidHom.toHomUnits ⟨⟨fun γ => hProdNonneg3 q fun k => (γ k).1.1, map_one (hProdNonneg3 q)⟩, fun _ _ => map_mul (hProdNonneg3 q) _ _⟩)
    (MonoidHom.toHomUnits ⟨⟨fun γ => hProdNonneg3 q fun k => (γ k).1.2, map_one (hProdNonneg3 q)⟩, fun _ _ => map_mul (hProdNonneg3 q) _ _⟩)
  refine one_mul (u q x i) ▸ ultralimitFiltration (hs := IsLocalRing.residue_surjective) hCore14 hIndexJ hQ ht (c₀ := c₀) ⟨intStep hs (d · |>.Z),
    intStep hs (d · |>.𝔢), intStep hs (d · |>.𝔰), fun χ => hProdNonneg3 q fun k => (d k).e χ, ρ, g.range, ⟨⟨semisimple_ultraSubspace hq (d · |>.hCompatible13.hSignSq.1),
      semisimple_ultraSubspace hq (d · |>.hCompatible13.hSignSq.2.1), semisimple_ultraSubspace hq (d · |>.hCompatible13.hSignSq.2.2.1), (intStep_mono (d · |>.hCompatible13.hSignSq.2.2.2)).trans ultraSubspace_sup.ge⟩,
      ?_, ?_, (ultraVector_surjective hs).forall.2 fun a => ?_⟩, ⟨.map _ ⟨⟨fun χ => funext fun k => (d k).tor.1.idem χ, fun χ ψ e =>
        funext fun k => (d k).tor.1.ortho e⟩, funext fun k => (Finset.sum_apply k _ _).trans (d k).tor.1.complete⟩,
      fun χ => (congrArg (IsIntegralMatrix2 _) (one_smul K _)).mpr <| integral_ultraMatrix_iff.2 ⟨1, .of_forall fun k => (pow_one (β k)).symm ▸ (d k).tor.2.1 χ⟩, intStep hs 𝔱,
      intStep_mono t1, ?_, ?_⟩, ⟨one_mem _, ?_⟩, ⟨?_, ?_⟩, ?_⟩ (show IsInvariantFamily _ (fun γ : g.range => γ.1.2.1) (ρ '' intStep hs U)
        from fun W => ?_) _ ⟨x, .of_forall x1, rfl⟩ ?_ i
  · rw [ultraSubspace_sup, ultraSubspace_sup]
    constructor <;> rintro _ ⟨a, p, rfl⟩
    exacts [(commutesWith_ultraSubspace_iff hq).2 (p.mono fun k => (d k).hCompatible13.stabilizer_proj_eq_of_cond_indep.1 _), (commutesWith_ultraSubspace_iff hq).2 (p.mono fun k => (d k).hCompatible13.stabilizer_proj_eq_of_cond_indep.2 _)]
  · rintro _ ⟨a, p, rfl⟩
    obtain ⟨c, e⟩ := (p.mono fun k m => f2 k _ ((d k).hCompatible13.int m)).choice
    rw [← (ultraproduct_eq_iff hq (x := ∑ i, (c · i) • (f · i))).2 (e.mono fun k a =>
      (Finset.sum_apply k _ fun i => (c · i) • (f · i)).trans a), map_sum]
    refine sum_mem fun i _ => map_smulₛₗ (u q) _ _ ▸ Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨_, .of_forall fun k => (f1 k i).1, rfl⟩, (congrArg (residualTerm2 c₀) (ad_ultraVector_eq q (f · i))).mpr ?_⟩)
    exact (aeval_ringHom_map (hProdNonneg3 q) (fun k => ad L ℂ (f k i)) (integerRangePoly c₀)).trans ((congrArg (hProdNonneg3 q) (funext fun k =>
      (aeval_ringHom_map (Pi.evalRingHom (fun _ => SquareMatrix n ℂ) k) (fun k => ad L ℂ (f k i)) _).symm.trans (f1 k i).2)).trans (map_zero _))
  · rw [ultraSubspace_sup, ultraSubspace_sup, commutesWith_ultraSubspace_iff hq, commutesWith_ultraSubspace_iff hq]
    exact fun p => p.mono fun k => (d k).hCompatible13.fx _
  · rintro _ ⟨a, p, rfl⟩ c
    exact ⟨a, ((commutesWith_ultraSubspace_iff hq).1 c).mp (p.mono fun k => t2 k _), rfl⟩
  · rw [ultraSubspace_sup]
    rintro _ ⟨a, p, rfl⟩
    obtain ⟨c, e⟩ := (p.mono fun k m => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hEstimate13 k _ m)).choice
    exact (Submodule.mem_span_range_iff_exists_fun K).2 ⟨u q c, (ultraMatrix_sum_smul q c _).trans (((ultraMatrix_eq_iff hq).2 e).trans (ad_ultraVector_eq q a).symm)⟩
  · rintro _ ⟨y, p, rfl⟩ h
    choose a a1 a2 a3 using fun k => exists_maximal_valuation_element (O := O k) LinearMap.id (fun _ h => h) (d k).𝔢
      (dotProductBilin ℂ ℂ (y k) ∘ₗ (killingMatrix2 L ℂ).mulVecLin)
    obtain ⟨j, r⟩ := mem_ring_iff.1 (killing_pairing_ultra q y a ▸ h _ ⟨a, .of_forall a1, rfl⟩ (forall_mem_ring_iff.2 ⟨0, .of_forall (by simpa using a2)⟩))
    exact (congrArg (Support2 _) (one_smul K _)).mpr <| forall_mem_ring_iff.2 ⟨j + 1, p.mp (r.mono fun k v w => s1 k j (y k) ▸ (d k).wittVariables.2 _
      (Submodule.smul_mem _ _ w) fun b m l => smul_dotProduct (β k ^ j) (y k) _ ▸ a3 k _ v b m l)⟩
  · rintro _ ⟨a, p, rfl⟩ _ ⟨b, r, rfl⟩ e
    rw [hρ, hρ, ultraMatrix_eq_iff hq] at e
    exact (ultraproduct_eq_iff hq).2 (e.mp (r.mp (p.mono fun k v w => (d k).rep.1 v w)))
  · rintro _ ⟨y, p, rfl⟩
    rw [one_smul, hρ]
    have v := fun j => p.mono fun k w => (d k).rep.2 _ (Submodule.smul_mem _ (β k ^ j) w)
    simp only [map_smul, s1] at v
    refine ⟨?_, fun h => (forall_mem_ring_iff.1 h).elim fun j r => integral_ultraMatrix_iff.2 ⟨j + 1, r.mp ((v j).mono fun k w => w.2.1)⟩, fun h => ?_⟩
    · rintro _ ⟨b, r, rfl⟩
      rw [Lie.monoElt, ad_mulVec_ultraVector, hρ, hρ, ← map_mul, ← map_mul, ← map_sub, ultraMatrix_eq_iff hq]
      exact r.mp (p.mono fun k w => ((d k).rep.2 _ w).1 _)
    choose A a1 a2 a3 using fun k => exists_maximal_valuation_element (O := O k) (κ := ι × ι) (LinearMap.pi fun p => entryLinearMap ℂ ℂ p.1 p.2)
      (fun _ h => Matrix.ext fun i j => congrFun h (i, j)) ((U k).map (d k).ρ)
      (traceLinearMap ι ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ ((d k).ρ (y k)))
    choose a a1 e using a1
    obtain rfl := funext e
    have := h _ ⟨a, .of_forall a1, rfl⟩
    rw [hρ, trace_ultraMatrix_mul] at this
    obtain ⟨j, r⟩ := mem_ring_iff.1 (this (integral_ultraMatrix_iff.2 ⟨0, .of_forall fun k i j => mul_mem (pow_mem (hβ k) 0) (a2 k (i, j))⟩))
    exact integral_ultraMatrix_iff.2 ⟨j + 1, r.mp ((v j).mono fun k w r => w.2.2 fun b m l => by
      rw [smul_mul_assoc, trace_smul]; exact a3 k _ r _ ⟨b, m, rfl⟩ fun p => l p.1 p.2)⟩
  · rintro _ ⟨γ, rfl⟩
    have v := fun k => (d k).grp _ (γ k).2
    refine ⟨integral_ultraMatrix_iff.2 ⟨0, .of_forall (by simpa using fun k => (v k).1)⟩,
      integral_ultraMatrix_iff.2 ⟨0, .of_forall (by simpa using fun k => (v k).2.1)⟩, ?_⟩
    rintro _ ⟨y, p, rfl⟩
    change hProdNonneg3 q _ *ᵥ _ ∈ _ ∧ (_ → hProdNonneg3 q _ *ᵥ _ ∈ _) ∧ hProdNonneg3 q _ * _ = ρ (hProdNonneg3 q _ *ᵥ _) * hProdNonneg3 q _
    rw [ultraMatrix_mulVec, hρ, hρ, ultraSubspace_sup, mem_intStep_iff hq, mem_intStep_iff hq, mem_intStep_iff hq, ← map_mul, ← map_mul, ultraMatrix_eq_iff hq, ← Ultrafilter.eventually_imp,
      ← eventually_and, ← eventually_and]
    exact p.mono fun k => (v k).2.2 _
  · obtain ⟨e, e1, e2⟩ := hom_isSaturated (ring hs hq (β := 1) fun k => one_mem (O k)) LinearMap.id (fun _ h => h) W
    obtain ⟨E, hE⟩ : ∃ E, hProdNonneg3 q E = (of e)ᵀ := (hs.comp_left.comp_left (of e)ᵀ).elim fun E r =>
      ⟨fun k => of fun i j => E i j k, Matrix.ext (congrFun₂ r)⟩
    have v : ∀ w, hProdNonneg3 q E *ᵥ w = ∑ p, w p • e p := fun w => hE ▸ (mulVec_transpose _ _).trans (vecMul_eq_sum _ _)
    have v1 := fun w => (v w).symm ▸ sum_mem fun p _ => W.smul_mem (w p) (e1 p).1
    have v2 := fun w m => (v w).trans (e2 w m).symm
    obtain ⟨_, hSpec⟩ := (integral_ultraMatrix_iff (hs := hs) (hq := hq) (β := 1) (hβ := fun k => one_mem (O k)) (X := E)).1
      (by rw [hE]; exact fun i j => (e1 j).2 i)
    simp only [Pi.one_apply, one_pow, one_smul] at hSpec
    have k : ∀ X, (1 - hProdNonneg3 q E) * hProdNonneg3 q X * hProdNonneg3 q E = hProdNonneg3 q ((1 - E) * X * E) := fun X => by
      rw [map_mul, map_mul, map_sub, map_one]
    refine ⟨_, integral_ultraMatrix_iff.2 ⟨0, by simpa using hSpec⟩, v1, v2, g.rangeRestrict_surjective.comp_left.forall.2 fun σ a => ?_⟩
    rintro _ ⟨_, ⟨y, p, rfl⟩, rfl⟩ l
    rw [hρ] at l ⊢
    obtain ⟨j, l⟩ := integral_ultraMatrix_iff.1 l
    rw [k]
    refine (strictIntegral_ultraMatrix_iff z).2 fun j' => ?_
    filter_upwards [p, l, hSpec, (ultraMatrix_eq_iff hq (X := E * E)).1 ((map_mul _ _ _).trans (ext_iff_mulVec.2 fun w =>
      (mulVec_mulVec _ _ _).symm.trans (v2 _ (v1 w)))), eventually_forall_of_choice (P := fun k (γ : (d k).Γ) => ∃ i,
        (1 - E k) * ((σ i k)⁻¹ * γ).1.2.1 * E k ∈ scaleChain (O k) (pow_ne_zero (j + 1 + j') (z k)) ∧
        (1 - E k) * (γ⁻¹ * σ i k).1.2.1 * E k ∈ scaleChain (O k) (pow_ne_zero (j + 1 + j') (z k))) fun γ => by
      obtain ⟨i, a⟩ := a (g.rangeRestrict γ)
      simp only [Function.comp, ← map_inv, ← map_mul] at a
      exact (((strictIntegral_ultraMatrix_iff z).1 ((congrArg (EntriesInMaxIdeal _) (k fun k => (((σ i)⁻¹ * γ) k).1.2)).mp a.1) _).and ((strictIntegral_ultraMatrix_iff z).1
        ((congrArg (EntriesInMaxIdeal _) (k fun k => ((γ⁻¹ * σ i) k).1.2)).mp a.2) _)).mono fun k a => ⟨i, a⟩] with k p l hSpec hRepCompat a i j₁
    have := s k _ _ _ hSpec hRepCompat (σ · k) a _ (Submodule.smul_mem _ _ p) (map_smul (d k).ρ _ _ ▸ l) i j₁
    rw [map_smul, s1, mul_smul_comm, smul_mul_assoc, pow_add _ _ j', Matrix.smul_apply, smul_eq_mul, map_mul, map_mul] at this
    exact lt_of_mul_lt_mul_left' this
  rintro _ ⟨a, p, rfl⟩ h
  exact killing_pairing_ultra q x a ▸ mem_ring_iff.2 ((forall_mem_ring_iff.1 h).imp fun j r => r.mp (p.mono fun k v w => by
    simpa [mulVec_smul] using scaled_C_zero_add_beta_le_C_zero_aux k _ (Submodule.smul_mem _ (β k ^ j) v) w))
end
theorem exists_uniform_unitriangular_exponent (hCore14 : ToralNormalizerStability) (hIndexJ : (periodPoints2 L).Nonempty) : ∃ c : ℕ, ∀ (O : ValuationSubring ℂ) β U (d : Loc L ι c₀ O β U), offDiagonalScaled d →
    DualityCondition L O ((c.factorial * β) ^ c) U := by_contra fun h => by
  simp only [not_exists, not_forall] at h
  choose O β U d s h using fun k => h (k + 1)
  refine (exists_lower_unitriangular_index (q := Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)) (hs := Quotient.mk_surjective) (hq := fun _ _ => Germ.coe_eq)
    hCore14 hIndexJ.choose_spec (fun k => up (d k) (natCast_mem _ (k + 1).factorial)) (fun k => (s k).up _) fun r => Nat.hyperfilter_le_atTop
        ((eventually_ge_atTop r.den).mono fun k l => ?_)).elim h
  obtain ⟨m, e⟩ := Nat.dvd_factorial r.den_pos (Nat.le_succ_of_le l)
  rw [e, show ((r.den * m : ℕ) : ℂ) * β k * r = m * β k * r.num by
    rw [← Rat.cast_intCast r.num, ← Rat.mul_den_eq_num]; push_cast; ring]
  exact mul_mem (mul_mem (natCast_mem _ _) (d k).wittVariables.1) (intCast_mem _ _)

theorem BoundedValuationDuality.mono {F G : ℕ → ℕ} (h : BoundedValuationDuality F) (l : F ≤ G) : BoundedValuationDuality G := fun n L ι _ _ c₀ R b h1 h2 h3 h4 hIndexJ =>
  (h n L ι c₀ R b h1 h2 h3 h4 hIndexJ).imp fun _ p => ⟨p.1.trans (l R), p.2⟩
theorem etaleLift_bound_of_genericLift (hCore14 : ToralNormalizerStability) (v2 : PureShimuraBounds2.K.ValuationDenominatorBound) {F : ℕ → ℕ} (lF : id ≤ F) (iterated_bound_of_ground_relation : BoundedGenericLift2 F) : BoundedValuationDuality (A 1 ∘ F) :=
    fun n L ι _ _ c₀ R b h1 h2 h3 h4 hIndexJ => by
  obtain ⟨c, h⟩ := exists_uniform_unitriangular_exponent (ι := ι) (c₀ := c₀) hCore14 hIndexJ
  refine ⟨_, le_rfl, fun O β U d s x p q i => by_contra fun t => t ?_⟩
  exact v2 _ _ O c (b.trans (lF R)) (iterated_bound_of_ground_relation n L ι c₀ R b h1 h2 h3 h4) (fun x y u u' a a' m => adjustedDegree_iff_constrainedValue.2 ((adjustedDegree_iff_constrainedValue.1 m).mul_by_valuation_subring_elements
    ((O.valuation_le_one_iff _).1 a.le) ((O.valuation_le_one_iff _).1 a'.le))) (fun β _ y m => by
      obtain ⟨U, d, s, x, p, q, i, rfl : y = _⟩ := adjustedDegree_iff_constrainedValue.1 m
      exact h O β U _ s x p q i) β d.wittVariables.1 _ (adjustedDegree_iff_constrainedValue.2 ⟨U, d, fun _ z _ => offDiagonal_mem_scaleChain _ (rowSpans_restrict s) z t, x, p, q, i, rfl⟩)
theorem id_le_iterate (k : ℕ) : id ≤ A k := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) k
theorem jacobson_etale_lifts_localize (hCore14 : ToralNormalizerStability) (v2 : PureShimuraBounds2.K.ValuationDenominatorBound) {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) (iterated_bound_of_ground_relation : BoundedGenericLift2 F) : BoundedValuationDuality (hxPolar F) :=
  have lF : id ≤ F := (id_le_iterate 9).trans g.le
  (etaleLift_bound_of_genericLift hCore14 v2 lF iterated_bound_of_ground_relation).mono fun R => ((id_le_iterate 8 _).trans (g.le (F R))).trans ((Function.id_le_iterate_of_id_le lF 97 _).trans_eq
    (Function.iterate_add_apply F 97 2 R).symm)

end PureShimuraBounds2.LocalizedEtaleBounds
