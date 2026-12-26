/- Reading edition
Defines the subring of elements killed by all coordinate derivations, expands derivations
through coordinates on Hausdorff rings, and compares points on idempotent components.
-/

import P.PureShimura.C.ConnectednessAndIdempotentCharts
import P.PureShimura.P.PadicChartAndGaugeBasicLemmas
import P.PureShimura.F.FrobeniusLiftingTransportFacts

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.N
open Matrix LatticeModel LatticeModel.TriBits IsLocalRing
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p} {L : ℕ} {a : LevelStructure2 e L} {A : Type} [CommRing A] {U : LocalChart4 e}

def sets2 (a : LevelStructure2 e L) : Subring a.R where
  carrier := {c | ∀ i, a.d i c = 0}
  mul_mem' h k i := by simp [h i, k i]
  one_mem' i := by simp
  add_mem' h k i := by simp [h i, k i]
  zero_mem' i := map_zero _
  neg_mem' h i := by simp [h i]
theorem filteredWindow {z} (h : z ∈ U.coefficientSpace) : (e.ι.comp z).comp U.j = e.ι := congrArg e.ι.comp h
theorem codeBit_closed (w : boundedFiberWitnesses) : X.consistentBlockSum X.KeyAssumptions := X.codeBit_closed PureShimura2.IsPrimrecBoundedIndex.hasActiveRole PureShimura2.IsPrimrecBoundedIndex.exists_aux_bound_of_ack_estimates PureShimura2.IsPrimrecBoundedIndex.hgZero2 PureShimura2.IsPrimrecBoundedIndex.parameterFiber w
variable (ha : a ∈ e.𝒜 L)
include ha
theorem vanishing_of_lattice_translates (h : IsHausdorff (pIdeal p A) A) (x : a.R →+* A) (δ : right2 A) (f) : δ (x f) = ∑ j, δ (x (a.t j)) * x (a.d j f) :=
  let ⟨_, l⟩ := Witness.exists_frobeniusLift e ha; (PureShimura2.IsPrimrecBoundedIndex.withinBounds_zero (Witness.selectedChart_withinBounds e ha l)).chain_of_normal pm δ f
theorem coe_coeff_ne_zero (x : a.R →+* U.S) {c} (h : ∀ i, a.d i c = 0) (δ : right2 U.S) : δ (x c) = 0 :=
  (vanishing_of_lattice_translates ha U.pad.2.toIsHausdorff x δ c).trans (by simp [h])
theorem eq_on_idempotent_component {n ε z} (h : tailComplementSum U (n := n) ε z) (x : a.R →+* U.S) {i} {y y' : U.S →+* e.w.V} (u : y (ε i) = 1) (u' : y' (ε i) = 1)
    (j : y'.comp U.j = y.comp U.j) {s E} (o : a.On2 (y.comp x) s E) : ∃ s E, a.On2 (y'.comp x) s E :=
  a.ex _ _ s E o fun _ k => (h.at u' (coe_coeff_ne_zero ha x k)).trans (j ▸ (h.at u (coe_coeff_ne_zero ha x k)).symm)
theorem inner_frame_apply_eq_matrix_sum (κ : X.KeyAssumptions e) (e1 : ThetaTruncationEstimates) (inc : ∀ (A : Type) [CommRing A] [IsDomain A] (g : SquareMatrix _ A), (p : A) ∈ (⊥ : Ideal A).jacobson →
    Lie.isAutomorphismMatrix e.H.L g → ∀ (F : Type) [Field F] (f : A →+* F), g.map f ∈ FiniteGrowthAlgebra.G e.H ⊤ (⊤ : Subring F) → isFiberwiseGroupValued e.H g) {φ k} (l : normProduct.Lift a φ)
    (I : inductionData a U φ k) (u) (hGenEq6 : I.c.G = hCofWeight p e.H e.μ U.S * u) : isFiberwiseGroupValued e.H u := by
  obtain ⟨u', a', -, e'⟩ := I.ok.2.2
  obtain rfl := pScaling_mul_left_cancel U.pad.1 (hGenEq6.symm.trans e')
  obtain ⟨hFr, -, -, _, ⟨Y, t, rfl⟩, cm⟩ := I.fr
  obtain ⟨hYSpec, hOneLeY⟩ := κ.transport_weight_and_congr ha (κ.posDef_succ_smul_sub_of_form_le U.pad) t.1 (X.transport_of_local t)
  refine ⟨a'.1, fun F _ f => ?_⟩
  obtain ⟨𝔪, m1, hKerLe⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top f)
  obtain ⟨z, s, rfl⟩ := (e1 p _ _ U (exists_rat_point_near κ.output _)).2.2.1 𝔪 m1
  have hPJacobson : ∀ {A : Type} [CommRing A], TorsionApproximation p A → (p : A) ∈ (⊥ : Ideal A).jacobson := fun h => (h.2.le_jacobson_bot _) pm
  have iY := inc _ _ (hPJacobson κ.hasFrobenius) (map_ringHom2 hYSpec z).1 _ (residue _) (by
    rw [show (Y.map z).map (residue _) = (1 : SquareMatrix _ _).map ((residue _).comp z) from Matrix.ext fun i j =>
      Ideal.Quotient.eq.2 (map_sub z _ _ ▸ κ.maximalIdeal_eq_span_p2.ge (span_natCast_le_comap z pm (hOneLeY i j))), Matrix.map_one _ (map_zero _) (map_one _)]
    exact one_mem _)
  let τ := e.w.V.subtype.comp e.ι
  have hInc := inc _ _ (hPJacobson κ.hasFrobenius) (map_ringHom2 a' z).1 ℂ τ (by
    obtain ⟨g, hg, eg⟩ := e.approxData.inr L a ha φ ((e.ι.comp z).comp I.x) l
    obtain ⟨-, -, g', hg', hRel⟩ := κ.rel ℂ ⊤ τ (fun _ => trivial) _ (hFr.2 ℂ (τ.comp z))
    have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 K.fact_prime.ne_zero
    have v := congrArg (·.map (τ.comp z)) cm
    simp only [hGenEq6, Matrix.map_mul, pScaling_map] at v
    have t : e.H.scale2 e.μ (Units.mk0 _ p0) * hCofWeight p e.H e.μ ℂ = (p : ℂ) • 1 := by
      rw [Transfer4.WeightedLieData.scale2, hCofWeight, diagonal_mul_diagonal, smul_one_eq_diagonal]
      refine congrArg _ (funext fun i => ?_)
      rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (abs_le.1 (abs_weight_dot_le_one2 e.toTaggedSlotIndex i)).2),
        ← zpow_add₀ p0, add_sub_cancel, zpow_one]
    have hT : e.H.scale2 e.μ (Units.mk0 _ p0) ∈ FiniteGrowthAlgebra.G e.H ⊤ (⊤ : Subring ℂ) :=
      Submonoid.mem_sup_left (S := FiniteGrowthAlgebra.T e.H ⊤) (Submonoid.subset_closure ⟨_, _, trivial, trivial, rfl⟩)
    convert mul_mem hT
      (mul_mem (mul_mem (hFr.2 ℂ ((τ.comp z).comp I.c.φ)) (mul_mem (iY.2 ℂ τ) hg)) hg') using 1
    refine smul_right_injective _ p0 ?_
    simp only []
    rw [← mul_smul_comm, ← smul_mul_assoc, ← mul_smul_comm, ← mul_smul_comm, ← eg]
    refine Eq.trans ?_ (congrArg (fun s => _ * (s * g')) v)
    rw [mul_assoc, hRel, mul_one, ← mul_assoc, t, smul_one_mul]
    rfl)
  have := RingHom.ker_isPrime f
  exact (inc (U.S ⧸ RingHom.ker f) _ (Ideal.mem_jacobson_bot.2 fun r => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    simpa using (Ideal.mem_jacobson_bot.1 (hPJacobson U.pad) r).map (mk (RingHom.ker f))) (map_ringHom2 a' (mk (RingHom.ker f))).1 _
    (Ideal.Quotient.lift _ ((residue _).comp z) fun _ v => (residue_eq_zero_iff _).2 (κ.maximalIdeal_eq_span_p2.ge (hKerLe v))) (hInc.2 _ (residue _))).2 F f.kerLift
omit ha

theorem repSubgroupConjAndIndex_of_liftingProperty (output : boundedFiberWitnesses) (el : liftingProperty) (quarterMin : AdmissibleExtension) (eps : EtaleDiagonalIdempotent) (e1 : ThetaTruncationEstimates) (e2 : NormalizedThetaEstimates) (e3 : ChartDerivationBasis) (inc : GroupMembershipDescent) (chart_frobenius_lift_theorem : FrobeniusStructureExistence) (congruence_lifting_assembly : LevelRaisingCoverExists) : RepSubgroupConjAndIndex :=
  ((codeBit_closed output).conj2 ((X.consistent_of_bound inc).conj2 ((X.consistent_of_bound chart_frobenius_lift_theorem).conj2 (X.consistent_of_bound congruence_lifting_assembly)))).mono fun {D _ p _} e ⟨κ, ⟨_, inc⟩, ⟨_, chart_frobenius_lift_theorem⟩, _, congruence_lifting_assembly⟩ M hCoprime19 a ha => by
  classical
  have w := exists_rat_point_near output e.toLoc
  obtain ⟨-, -, hLoc, -, hBij, -, pathValue, -⟩ := output.2 p e.toLoc
  obtain ⟨B, y, hyProp, b⟩ := standardProductBasis (W := e.W) quarterMin w.1 ⟨a.eq_one_of_pow_eq_one_of_reduction, a.torsion_bound_of_projection_inputs⟩ a.intervalProjection2
  obtain ⟨n, ε, z, h⟩ := constantLift w e1 e2 e3 B
  have hRangeMem : ∀ (A : Type) [CommRing A] (j : e.W →+* A) (ξ : a.R →+* A), IsAdicComplete (pIdeal p A) A → natSmulCancels A → ∀ c ∈ sets2 a, ξ c ∈ j.range :=
    fun A _ j ξ c q f k => by
      obtain ⟨v, ⟨rfl, rfl⟩, -⟩ := b A j ξ c
      exact (exists_idempotent_eq_one2 h.1 q v).elim fun i t => ⟨_, (h.at t (coe_coeff_ne_zero ha y k)).symm⟩
  refine ⟨fun c k => ⟨fun x => hRangeMem _ _ x hLoc.2 connected_of_isDomain c k, fun A _ j x P q => hRangeMem A j x P.2 (connected_of_ideal_prime P.2.toIsHausdorff q) c k⟩, ?_,
    fun U x nb => ⟨fun A _ v c q => ?_, fun T hT z s o ho E f on u => ?_, fun φ k l hu => ?_⟩⟩
  · let G := Finset.univ.filter fun i => ∃ s E, a.On2 ((e.ι.comp (z i)).comp y) s E
    obtain ⟨U, π, h1, h2, -, -, h5⟩ := (e1 p _ _ B w).2.2.2.2.1 (∑ i ∈ G, ε i)
    refine ⟨U, π.comp y, ⟨fun i => (congrArg π (hyProp i)).trans (h1.2 i), fun v j => ?_⟩, fun A _ j ξ c ⟨hcMem, s, E, o, k⟩ => ?_⟩
    · obtain ⟨i, m, t⟩ := Finset.exists_ne_zero_of_sum_ne_zero (map_sum (v.comp π) ε G ▸ (h2.map v).ne_zero :)
      obtain ⟨s, E, o⟩ := (Finset.mem_filter.1 m).2
      exact eq_on_idempotent_component ha h y ((congrArg e.ι (h.2 i).2.1).trans (map_one _)) ((connected_of_isDomain.2 _ ((h.1.idem i).map _)).resolve_left t)
        (((h1.comp_j_eq v).trans j).trans (filteredWindow (h.2 i).1).symm) o
    · obtain ⟨v, ⟨rfl, rfl⟩, hvSpec⟩ := b A j ξ c
      obtain ⟨v₀, ⟨rfl, j₀⟩, -⟩ := b _ e.ι hcMem hLoc.2
      obtain ⟨i₀, t⟩ := exists_idempotent_eq_one2 h.1 connected_of_isDomain v₀
      have t : ∀ c ∈ sets2 a, v₀ (y c) = e.ι (z i₀ (y c)) := fun c k => j₀ ▸ h.at t (coe_coeff_ne_zero ha y k)
      obtain ⟨r, q, u⟩ := h5 A v c (by
        rw [map_sum, Finset.sum_subset G.subset_univ fun i m g => ?_, ← map_sum, h.1.complete, map_one]
        · exact isUnit_one
        obtain ⟨c, m, g⟩ : ∃ c ∈ sets2 a, ¬ (p : e.W) ∣ (z i).comp y c - (z i₀).comp y c := by
          by_contra! q
          exact g (Finset.mem_filter.2 ⟨m, a.ex _ _ s E o fun c k => (congrArg e.ι (b.preserves_pairing_of_additivity w
            ((Ideal.Quotient.isDomain_iff_prime _).1 (e.approxData.phi _ a ha).1) κ.lift13 hBij.1 h (sets2 a) (fun _ => coe_coeff_ne_zero ha y)
            (fun c k i => a.eq_one_of_pow_eq_one_of_reduction.1 (by simpa using k i)) q c k)).trans (t c k).symm⟩)
        obtain ⟨r, q, q'⟩ := k c m
        obtain rfl := iota_injective2 _ (q.trans (t c m))
        refine ((isUnit_of_not_p_dvd w.2.1 w.2.2.1 g).map (v.comp B.j)).mul_left_eq_zero.1 ?_
        rw [map_sub, mul_sub, sub_eq_zero]
        exact ((map_mul v _ _).symm.trans (congrArg v ((h.2 i).2.2 _ (coe_coeff_ne_zero ha y m))).symm).trans
          ((map_mul v _ _).trans (congrArg _ q')))
      subst q
      exact ⟨r, ⟨rfl, (h1.comp_j_eq r).symm⟩, fun r' ⟨q, q'⟩ => u _ (hvSpec _ ⟨q, (h1.comp_j_eq _).trans q'⟩)⟩
  · obtain ⟨n, ε, z, h⟩ := constantLift w e1 e2 e3 U
    obtain ⟨i, t⟩ := exists_idempotent_eq_one2 h.1 (connected_of_ideal_prime c q) v
    obtain ⟨s, E, o⟩ := nb.2 _ (filteredWindow (h.2 i).1)
    exact ⟨_, s, E, o, fun c k => ⟨_, rfl, h.at t (coe_coeff_ne_zero ha x k)⟩⟩
  · obtain ⟨π, ⟨rfl, j⟩, -⟩ := b U.S U.j x U.pad.2
    have h0 : harm B U π := ⟨j, fun i => (congrArg π (hyProp i)).symm.trans (nb.1 i)⟩
    obtain ⟨V, ρ, h1, h2, -, -, h5⟩ := (e1 p _ _ U w).2.2.2.2.1 f
    obtain ⟨v, q, -⟩ := h5 _ (e.ι.comp z) hLoc.2 (u.map e.ι)
    obtain ⟨r, hrSpec, k⟩ := up hLoc.2 el eps w e1 e3 (fun c m => (X.exists_pow_span_le _ hLoc.1.ne_zero m).imp fun _ t =>
      t (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self c) _)) (fun c => (pathValue c).imp fun _ => (X.hMax2 _ _).2) (h0.comp h1) v
    obtain ⟨n, c, g, t⟩ := b.gen r
    have t : ∀ ζ : B.S →+* e.w.V, ζ.comp B.j = e.ι → (p : e.w.V) ∣ ζ r - ∑ l, e.ι (c l) * ζ.comp y (g l) := fun ζ j => by
      simpa [← j] using p_dvd_map_of_p_dvd ζ (mem_span_singleton.1 t)
    obtain ⟨α, ξ, E', al, hESpec, u'⟩ := e.approxData.contraction2 M hCoprime19 a ha T hT _ o ho E n (fun l => e.ι (c l)) g on
      (isUnit_of_p_dvd_sub_unit hLoc.2 ((congrArg IsUnit (DFunLike.congr_fun q (π r))).mp hrSpec) (dvd_sub_comm.1 (t ((e.ι.comp z).comp π) ((h0.comp_j_eq _).trans (filteredWindow s)))))
    obtain ⟨ζ, ⟨rfl, j'⟩, -⟩ := b _ e.ι ξ hLoc.2
    obtain ⟨z', rfl⟩ := k ζ j' (isUnit_of_p_dvd_sub_unit hLoc.2 u' (t ζ j'))
    exact ⟨α, E', z'.comp ρ, al, (h0.comp_j_eq _).symm.trans j', hESpec, h2.map z'⟩
  · have ok := Witness.selectedChart_withinBounds e ha l
    obtain ⟨I, rfl⟩ := (chart_frobenius_lift_theorem _ _ _ ok _ rfl _ U w κ.lift13).1 x nb.1 hu
    exact congruence_lifting_assembly _ _ _ ok _ rfl _ U w κ.lift13 I k (inner_frame_apply_eq_matrix_sum ha κ e1 inc l I)

end PureShimura2.FrobeniusChartsAndTransfer.N
