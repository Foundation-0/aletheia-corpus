/- Reading edition
Proves Lie automorphisms transport weight spaces, filtrations and bounded-weight
conditions, and bounds relative indices of filtration-preserving subgroups using
admissible unipotent pairs and a commuting set cardinality input.
-/

import P.PureShimura.R.RootDataFixedRootsCounting
import P.PureShimura.M.ModularImageFiniteIndexAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.IntegralBoundedRelation
open Matrix Instances3 ShiftedBaseIndex
open L (harm ad_mul_vec_antisymm ad_neg)

theorem stepIndex {Γ α : Type} [Group Γ] (P : Subgroup Γ) (φ : Γ → α) {N : ℕ} (h : (Set.range φ).encard ≤ N)
    (q : ∀ g g', φ g = φ g' → g⁻¹ * g' ∈ P) : P.index ≠ 0 ∧ P.index ≤ N := by
  have f : Function.Injective fun x : Γ ⧸ P => (⟨φ x.out, _, rfl⟩ : Set.range φ) := fun x y e => by
    rw [← x.out_eq, ← y.out_eq]; exact QuotientGroup.eq.2 (q _ _ (congrArg Subtype.val e))
  have a := Set.finite_of_encard_le_coe h
  have := a.to_subtype
  have := Finite.of_injective _ f
  rw [← a.cast_ncard_eq, Nat.cast_le, ← Nat.card_coe_set_eq] at h
  exact ⟨Subgroup.index_ne_zero_of_finite, (Nat.card_le_card_of_injective _ f).trans h⟩
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] {v : Val K} {a h x y : Vec2 n K} {i : ℤ} {c : ℕ} {r b : ℝ} {e : SquareMatrix n K}
  {g u u' : GL (Fin n) K} {V : Submodule K (Vec2 n K)}
theorem ad_lo_zero_preserves_lo (p : x ∈ lo L h 0) (q : y ∈ lo L h i) : ad L K x *ᵥ y ∈ lo L h i :=
  lo_le_of_wt_le ((lo L h i).comap (ad L K x).mulVecLin) (fun j l y q => show ad L K x *ᵥ y ∈ lo L h i by
    rw [ad_mul_vec_antisymm]
    exact neg_mem (lo_le_of_wt_le ((lo L h i).comap (ad L K y).mulVecLin) (fun k l' x p => mem_lowerFilt_of_weight_le (by omega) (CellAssignment.ad_mem_weightSpace_add q p)) p)) q
theorem inv_mulVec_mulVec2 (g : GL (Fin n) K) (y : Vec2 n K) : g⁻¹.1 *ᵥ g.1 *ᵥ y = y := by rw [mulVec_mulVec, g.inv_mul, one_mulVec]
theorem mulVec_inv_mulVec2 (g : GL (Fin n) K) (y : Vec2 n K) : g.1 *ᵥ g⁻¹.1 *ᵥ y = y := inv_mulVec_mulVec2 g⁻¹ y
theorem segmentProfile (g u : GL (Fin n) K) (y : Vec2 n K) : (g * u).1 *ᵥ y = g.1 *ᵥ u.1 *ᵥ y := (mulVec_mulVec _ _ _).symm
theorem aut_mem_wt_iff (m : g ∈ G L K) : g.1 *ᵥ y ∈ wt L (g.1 *ᵥ h) i ↔ y ∈ wt L h i :=
  ⟨fun p => by simpa only [inv_mulVec_mulVec2] using CellAssignment.mulVec_mem_weightSpace_of_intertwine ((CellAssignment.mem_G_iff.1 (inv_mem m)).1 _) p, CellAssignment.mulVec_mem_weightSpace_of_intertwine ((CellAssignment.mem_G_iff.1 m).1 h)⟩
theorem aut_mem_lo_iff (m : g ∈ G L K) : g.1 *ᵥ y ∈ lo L (g.1 *ᵥ h) i ↔ y ∈ lo L h i :=
  ⟨fun p => by simpa only [inv_mulVec_mulVec2] using mulVec_mem_lo_of_intertwine ((CellAssignment.mem_G_iff.1 (inv_mem m)).1 _) p, mulVec_mem_lo_of_intertwine ((CellAssignment.mem_G_iff.1 m).1 h)⟩
theorem weightsBounded_aut (m : g ∈ G L K) (z : residualTerm2 L c h) : residualTerm2 L c (g.1 *ᵥ h) := top_unique fun y _ => mulVec_inv_mulVec2 g y ▸
  CellAssignment.weight_induction_of_bounded z (g.1 *ᵥ · ∈ ⨆ i ∈ Set.Icc (-c : ℤ) c, wt L (g.1 *ᵥ h) i) (by simp) (fun x y p q => by
    simpa only [mulVec_add] using add_mem p q) (fun j l y p => le_biSup (wt L _) l ((aut_mem_wt_iff m).2 p)) _
theorem weightsBounded_neg (z : residualTerm2 L c h) : residualTerm2 L c (-h) := top_unique fun y _ => CellAssignment.weight_induction_of_bounded z (· ∈ ⨆ i ∈ Set.Icc (-c : ℤ) c, wt L (-h) i)
  (zero_mem _) (fun _ _ => add_mem) (fun j l y p => le_biSup (wt L _) (show -j ∈ Set.Icc (-c : ℤ) c from ⟨neg_le_neg l.2, neg_le.1 l.1⟩)
    (mem_wt_iff.2 (by rw [ad_neg, neg_mulVec, mem_wt_iff.1 p, Int.cast_neg, neg_smul]))) y
theorem width_mulVec_bounds (p : 0 ≤ r) (m : g ∈ congruenceSubgroup3 L v r) {s : ℝ} (q : 0 ≤ s) (w : logT v s x) : logT v s (g.1 *ᵥ x) ∧ logT v (r * s) (x - g.1 *ᵥ x) := by
  obtain ⟨-, m1, hMemRest⟩ := (ModularImageIndex.mem_width_iff p).1 m
  refine ⟨one_mul s ▸ m1.1.mul_vec_eq_of_cm_fixed_torsion w one_pos.le q, ?_⟩
  have := (ModularImageIndex.neg4 hMemRest).mul_vec_eq_of_cm_fixed_torsion w p q
  rwa [neg_sub, sub_mulVec, one_mulVec] at this
def subspaceStabilizer (L : LieLattice2 n) (V : Submodule K (Vec2 n K)) : Subgroup (GL (Fin n) K) := G L K ⊓ Submonoid.units ⟨⟨{g | ∀ y ∈ V, g *ᵥ y ∈ V},
  fun a b y m => by rw [← mulVec_mulVec]; exact a _ (b y m)⟩, fun y m => by rwa [one_mulVec]⟩
variable [CharZero K]
theorem b1 (ok : withinBounds L v c b) : 1 ≤ b ∧ (killingMatrix2 L K).det ≠ 0 ∧ ∀ k, withinBounds L v c (b ^ (k + 1)) := by
  have p := v.ν.nonneg ((2 * c).factorial * (killingMatrix2 L K).det)
  have : v.ν ((2 * c).factorial * (killingMatrix2 L K).det) ≤ 1 := CellAssignment.nu_le_one_of_isIntegral2 ((isIntegral_natCast _).mul
    (IsIntegral.det fun _ _ => isIntegral_intCast _))
  have o : 1 ≤ b := ok.2.trans (mul_le_of_le_one_right (le_of_not_gt fun w => by nlinarith [ok.2]) this)
  exact ⟨o, fun z => by have := ok.2; rw [z, mul_zero, map_zero, mul_zero] at this; exact this.not_gt one_pos, fun k =>
    ⟨ok.1, ok.2.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ o k.succ_ne_zero) p)⟩⟩
theorem unipotentProduct_preserves_lo (p : UniformResiduesBelowDepth L v c V (-a) r u) (q : ∀ y ∈ V, y ∈ lo L a (-1) → y ∈ lo L h 0) : ∀ y ∈ lo L h i, u.1 *ᵥ y ∈ lo L h i := by
  obtain ⟨s, -, rfl, p⟩ := p
  refine List.prod_induction (fun u : GL (Fin n) K => ∀ y ∈ lo L h i, u.1 *ᵥ y ∈ lo L h i) (fun g u a b y m => by
    rw [segmentProfile]; exact a _ (b y m)) (fun y m => by rwa [Units.val_one, one_mulVec]) fun g m y w => ?_
  obtain ⟨x, m, -, -, e⟩ := p g m
  rw [e, IsNilpotent.exp, sum_mulVec]
  have : ∀ k, (ad L K x ^ k) *ᵥ y ∈ lo L h i := fun k => by
    induction k with
    | zero => rwa [pow_zero, one_mulVec]
    | succ k t => rw [pow_succ', ← mulVec_mulVec]; exact ad_lo_zero_preserves_lo (q x m.1 (neg_neg a ▸ m.2)) t
  exact sum_mem fun k _ => by rw [smul_mulVec]; exact Submodule.smul_of_tower_mem _ _ (this k)

omit [CharZero K] in
theorem ad_conj_mulVec_eq_zero (complexDimension2 : ∀ y ∈ V, y ∈ wt L a 0 → y ∈ wt L h 0) (s : g ∈ subspaceStabilizer L V) (p : y ∈ V) (q : y ∈ wt L (g.1 *ᵥ a) 0) :
    ad L K (g.1 *ᵥ h) *ᵥ y = 0 := by
  rw [← mulVec_inv_mulVec2 g y, aut_mem_wt_iff s.1] at q
  have := mem_wt_iff.1 ((aut_mem_wt_iff s.1).2 (complexDimension2 (g⁻¹.1 *ᵥ y) (s.2.2 y p) q))
  rwa [mulVec_inv_mulVec2, Int.cast_zero, zero_smul] at this
variable (L v V a h r) in
def isAdmissiblePair (u u' : GL (Fin n) K) : Prop := u ∈ congruenceSubgroup3 L v r ∧ u * u' ∈ subspaceStabilizer L V ∧ ∀ m ∈ subspaceStabilizer L V, m.1 *ᵥ a = a →
  ∀ i y, (u' * m).1 *ᵥ y ∈ lo L (m.1 *ᵥ h) i ↔ y ∈ lo L h i
theorem mem_lowerFiltration_conj_iff (complexDimension2 : ∀ y ∈ V, y ∈ lo L a (-1) → y ∈ lo L h 0) (p : UniformResiduesBelowDepth L v c V (-a) b u) (p' : UniformResiduesBelowDepth L v c V (-a) b u⁻¹) (s : g ∈ subspaceStabilizer L V)
    (f : g.1 *ᵥ a = a) : (u * g).1 *ᵥ y ∈ lo L (g.1 *ᵥ h) i ↔ y ∈ lo L h i := by
  have q : ∀ y ∈ V, y ∈ lo L a (-1) → y ∈ lo L (g.1 *ᵥ h) 0 := fun y p q => by
    rw [← mulVec_inv_mulVec2 g y, ← f, aut_mem_lo_iff s.1] at q
    rw [← mulVec_inv_mulVec2 g y, aut_mem_lo_iff s.1]
    exact complexDimension2 _ (s.2.2 y p) q
  rw [segmentProfile, ← aut_mem_lo_iff (y := y) s.1]
  exact ⟨fun w => by simpa only [inv_mulVec_mulVec2] using unipotentProduct_preserves_lo p' q _ w, unipotentProduct_preserves_lo p q _⟩
theorem rel (fin : ProjectiveEmbeddingFromForms) (d : (killingMatrix2 L K).det ≠ 0) (hrZeroCond : 0 < r) (z : residualTerm2 L c h) (hV : h ∈ V) (ha : h ∈ wt L a 0)
    (complexDimension2 : ∀ y ∈ V, y ∈ wt L a 0 → y ∈ wt L h 0) {𝒜 : Subgroup (GL (Fin n) K)} (is : 𝒜 ≤ congruenceSubgroup3 L v 1) (sV : 𝒜 ≤ subspaceStabilizer L V)
    (Q : ∀ g : 𝒜, ∃ u u', isAdmissiblePair L v a h r V u u' ∧ g.1.1 *ᵥ a = (u * u').1 *ᵥ a) :
    (filtrationApproxSubgroup L v h r).relIndex 𝒜 ≠ 0 ∧ (filtrationApproxSubgroup L v h r).relIndex 𝒜 ≤ (2 * c + 1) ^ n := by
  choose w w' p q using Q
  have s : ∀ g : 𝒜, (w g * w' g)⁻¹ * g ∈ subspaceStabilizer L V ∧ ((w g * w' g)⁻¹ * g).1 *ᵥ a = a := fun g =>
    ⟨mul_mem (inv_mem (p g).2.1) (sV g.2), by rw [segmentProfile, q, inv_mulVec_mulVec2]⟩
  have f : ∀ g g' : 𝒜, ((w g * w' g)⁻¹ * g).1 *ᵥ h = ((w g' * w' g')⁻¹ * g').1 *ᵥ h → RationalPeriodMap v 1 (g.1⁻¹ * g').1 ∧ ∀ i, ∀ x ∈ lo L h i,
      ∀ s, 0 ≤ s → logT v s x → ∃ y ∈ lo L h i, logT v s y ∧ logT v (|r| * s) ((g.1⁻¹ * g').1 *ᵥ x - y) := fun g g' e =>
    ⟨(is (g⁻¹ * g').2).2.1.1, fun i x m t t0 l => by
      have a1 := width_mulVec_bounds hrZeroCond.le (mul_mem (p g).1 (inv_mem (p g').1)) t0 (width_mulVec_bounds one_pos.le (is g'.2) t0 l).1
      have a2 := fun y t t0 l => (width_mulVec_bounds (x := y) (s := t) one_pos.le (is (inv_mem g.2)) t0 l).1
      refine ⟨_, ((p g).2.2 _ (s g).1 (s g).2 i _).1 ?_, a2 _ _ t0 a1.1, ?_⟩
      · rw [e, ← segmentProfile, ← segmentProfile, ← segmentProfile, show w' g * ((w g * w' g)⁻¹ * g) * g.1⁻¹ * (w g * (w g')⁻¹) * g' =
          w' g' * ((w g' * w' g')⁻¹ * g') by group]
        exact ((p g').2.2 _ (s g').1 (s g').2 i _).2 m
      · rw [abs_of_pos hrZeroCond, segmentProfile, ← mulVec_sub]
        exact a2 _ _ (by positivity) a1.2⟩
  refine stepIndex _ (fun g : 𝒜 => ((w g * w' g)⁻¹ * g).1 *ᵥ h) (fin n L K c _ d ?_) fun g g' e => ⟨f g g' e, f g' g e.symm⟩
  rintro _ ⟨g, rfl⟩
  refine ⟨weightsBounded_aut (s g).1.1 z, ?_⟩
  rintro _ ⟨g', rfl⟩
  refine ad_conj_mulVec_eq_zero complexDimension2 (s g).1 ((s g').1.2.1 h hV) ?_
  rw [(s g).2]
  exact (congrArg (fun a => _ ∈ wt L a 0) (s g').2).mp ((aut_mem_wt_iff (s g').1.1).2 ha)

theorem right_base_of_compatible_forms (p1 : largeEntryWitnessStatement) (dom : embeddingDomainCorrespondence) (un : UnipotentWordTranslation) (fin : ProjectiveEmbeddingFromForms) (hNormSmul : MainReduction3) (hReduce22 : NilpotentExpEstimates) (structProps : structureProperties) : polynomialClosureProperties := by
  intro n n'
  obtain ⟨c₁, p1⟩ := p1 n n'
  obtain ⟨c₂, dom⟩ := dom n
  obtain ⟨c₃, hNormSmul⟩ := hNormSmul n n'
  refine ⟨c₁ + c₂ + c₃, fun c hc => ?_⟩
  obtain ⟨C₁, p1⟩ := p1 c (by omega)
  obtain ⟨C₃, hNormSmul⟩ := hNormSmul c (by omega)
  obtain ⟨C₄, un⟩ := un c
  obtain ⟨_, hReduce22⟩ := hReduce22 c
  refine ⟨(C₁ + C₃ + 1) * C₄ * c + C₁, fun L L' K _ _ T T' R R' v b e e' ψ pd μ t z o i j l => ?_⟩
  obtain ⟨hOneLeB, d, ok⟩ := b1 pd.ok.1
  have hPowMono : ∀ {k k'}, k ≤ k' → b ^ k ≤ b ^ k' := pow_le_pow_right₀ hOneLeB
  obtain ⟨a, r, sp, hrZeroCond, rc, ⟨a', hAPrimeSpec, Q⟩, hRest⟩ := p1 L L' K T T' R R' v b e e' ψ pd i j ((hPowMono (Nat.le_add_left _ _)).trans_lt l)
  have la := mono45 ((hNormSmul L L' K T T' R R' v b e e' ψ pd).2.2 a sp.1 sp.2.2.2.1) (hPowMono (k' := C₁ + C₃ + 1) (by omega))
  replace un := un n L K v _ (ok (C₁ + C₃)) (LinearMap.range e.mulVecLin)
  replace hReduce22 := (hReduce22 n L K v b pd.ok.1).1
  have hPermFirst := pd.hOrderAux.1.1
  obtain ⟨h, x, E, F, B, hDomSpec, complexDimension2⟩ := dom c (by omega) L K T R e μ a d hPermFirst pd.hOrderAux.2.1 t z o sp.1 sp.2.1 sp.2.2.1 sp.2.2.2.1
  have hy := (structProps n n' L L' K T' R' e e' ψ d (b1 pd.ok.2).2.1 pd.hOrderAux.1 pd.hOrderAux.2.2).2.2
  replace hy : PointCountHypotheses R' e := ⟨hPermFirst, pd.hOrderAux.2.2, ⟨hy.1, fun k => (hy.2 k).1⟩, fun k => (hy.2 k).2.2⟩
  clear p1 hNormSmul dom
  have hRangeIff : ∀ y, y ∈ LinearMap.range e.mulVecLin ↔ e *ᵥ y = y := fun y =>
    ⟨fun ⟨x, m⟩ => by rw [← m, mulVecLin_apply, mulVec_mulVec, hPermFirst.1], fun m => ⟨y, m⟩⟩
  generalize LinearMap.range e.mulVecLin = V at *
  have sub : Lie.Sub L V := fun x p y q => (hRangeIff _).2 (monoElt hPermFirst ((hRangeIff x).1 p) ((hRangeIff y).1 q))
  have hASet := (hRangeIff a).2 sp.2.2.1
  have hV := (hRangeIff h).2 hDomSpec.w.2.1
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (b ^ (C₁ + C₃ + 1)) ^ C₄ * r := ⟨_, rfl⟩
  have hRhoPos : 0 < ρ := by rw [hρ]; positivity
  have hRhoPowBound : ρ ^ c * v.ν (ψ i j) ≤ b ^ ((C₁ + C₃ + 1) * C₄ * c + C₁) := by
    rw [hρ, mul_pow, mul_assoc, pow_add _ _ C₁, pow_mul, pow_mul]; gcongr
  have hRhoLeOne : ρ ≤ 1 := by
    by_contra! w
    exact (hRhoPowBound.trans_lt l).not_ge (le_mul_of_one_le_left (v.ν.nonneg _) (one_le_pow₀ w.le))
  have d0 : ∀ y ∈ V, y ∈ wt L a 0 → y ∈ wt L h 0 := fun y p q => (complexDimension2 0 y q ((hRangeIff y).1 p)).1 rfl
  have d1 : ∀ y ∈ V, y ∈ lo L a (-1) → y ∈ lo L h 0 := fun y p q => (hRangeIff y).1 p ▸ lo_le_of_wt_le ((lo L h 0).comap e.mulVecLin)
    (fun k l y q => (complexDimension2 k _ (CellAssignment.mulVec_mem_weightSpace_of_intertwine (hPermFirst.2.2.1 a sp.2.2.1).symm q) (by rw [mulVec_mulVec, hPermFirst.1])).2 (by omega)) q
  have key : ∀ u u', UniformResiduesBelowDepth L v c V a r u → UniformResiduesBelowDepth L v c V (-a) (b ^ C₁) u' → isAdmissiblePair L v a h ρ V u u' := fun u u' p p' => by
    have U := (un a r sp.2.2.2.1 la sub hASet hrZeroCond.le ((le_mul_of_one_le_left hrZeroCond.le (one_le_pow₀ (one_le_pow₀ hOneLeB))).trans
      (hρ.ge.trans (hRhoLeOne.trans (one_le_pow₀ hOneLeB))))).2
    have U' := (un (-a) _ (weightsBounded_neg sp.2.2.2.1) (fun k => (v.ν.map_neg _).trans_le (la k)) sub (neg_mem hASet) (by positivity)
      (hPowMono (k := C₁) (by omega))).2
    have w : ∀ u, UniformResiduesBelowDepth L v c V a r u → RationalPeriodMap v 1 u.1 := fun u p => by
      simpa using (mono30 (U u p).2.1 (hρ.ge.trans hRhoLeOne)).add entryBound_one
    exact ⟨(ModularImageIndex.mem_width_iff hRhoPos.le).2 ⟨hReduce22 (U u p).1, ⟨w u p, w _ (U u p).2.2.1⟩, hρ ▸ (U u p).2.1⟩, mul_mem ⟨hReduce22 (U u p).1,
      fun y m => (U u p).2.2.2.1.le ⟨y, m, rfl⟩, fun y m => (U _ (U u p).2.2.1).2.2.2.1.le ⟨y, m, rfl⟩⟩ ⟨hReduce22 (U' u' p').1,
      fun y m => (U' u' p').2.2.2.1.le ⟨y, m, rfl⟩, fun y m => (U' _ (U' u' p').2.2.1).2.2.2.1.le ⟨y, m, rfl⟩⟩,
      fun m s f i y => mem_lowerFiltration_conj_iff d1 p' (U' u' p').2.2.1 s f⟩
  clear un
  obtain ⟨u, u', p, p', rfl⟩ := Q
  obtain ⟨hAdjointPairs, hkAddTwo, hLower⟩ := key u u' p p'
  replace hLower := hLower 1 (one_mem _) (one_mulVec a)
  simp only [mul_one, Units.val_one, one_mulVec] at hLower
  have hSetMem := (hRangeIff _).1 (hkAddTwo.2.1 h hV)
  have hLoIff : ∀ i y, u.1 *ᵥ y ∈ lo L ((u * u').1 *ᵥ h) i ↔ y ∈ lo L h i := fun i y => by
    rw [← mulVec_inv_mulVec2 u' y, ← segmentProfile, aut_mem_lo_iff hkAddTwo.1, hLower]
  refine ⟨h, x, E, F, (u * u').1 *ᵥ h, B, ρ, ⟨hDomSpec.ty, hDomSpec.mem, mem_hom_iff_intertwines R' T' (R'.dec _).1 fun k o => (o ?_).elim, hSetMem,
    fun z => hDomSpec.w.2.2.1 (by rw [← inv_mulVec_mulVec2 (u * u') h, z, mulVec_zero]), weightsBounded_aut hkAddTwo.1 hDomSpec.w.2.2.2⟩, hRhoPos, hRhoPowBound, fun i =>
    ⟨fun y m s p q => ⟨_, (hLoIff i _).1 ((mulVec_inv_mulVec2 u y).symm ▸ m), width_mulVec_bounds hRhoPos.le (inv_mem hAdjointPairs) p q⟩,
      fun y m s p q => ⟨_, (hLoIff i y).2 m, width_mulVec_bounds hRhoPos.le hAdjointPairs p q⟩⟩, ⟨a, sp⟩, fun 𝒜 is => ?_⟩
  · have w := hy.mem_roots_map_of_eval_eq_zero hSetMem o
    have := proj_mulVec_ad_mulVec_eq_smul R' (coroot_mem R' k) k ((u * u').1 *ᵥ h)
    rw [ad_mul_vec_antisymm, ad_conj_mulVec_eq_zero (y := R'.c k) d0 hkAddTwo ((hRangeIff _).2 (monoElt hPermFirst w (hy.conjIndex2 k w).1)) (w0 R' hAPrimeSpec (coroot_mem R' k)), neg_zero, mulVec_zero, eq_zero_of_zsmul_eq_zero, eq_comm,
      smul_eq_zero] at this
    exact this.resolve_left two_ne_zero
  have : ∀ g ∈ 𝒜, ∀ y ∈ V, g.1 *ᵥ y ∈ V := fun g m y p => (hRangeIff _).2 (by
    rw [mulVec_mulVec, CellAssignment.mem_centralizer_singleton_iff2.1 (is.1 m).2, ← mulVec_mulVec, (hRangeIff y).1 p])
  exact rel fin d hRhoPos hDomSpec.w.2.2.2 hV (w0 R sp.1 hDomSpec.mem.1) d0 (fun g m => (is.1 m).1) (fun g m => ⟨(is.1 m).1.1, this g m, this _ (inv_mem m)⟩)
    fun g => let ⟨u, u', p, p', q⟩ := hRest 𝒜 is g g.2; ⟨u, u', key u u' p p', q⟩
end PureShimura2.PadicLevelBounds.IntegralBoundedRelation
