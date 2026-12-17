/- Reading edition
Formalizes continuous root subgroup families satisfying Steinberg commutator relations
over ℚ_r, derives inverses, contraction under r-power iteration and word decompositions,
and uses them for approximation by arithmetic elements.
-/

import P.PureShimura.R.RationalPadicCongruenceLemmas
import P.PureShimura.U.UnitaryRepresentationCompletions
import P.PureShimura.A.AlmostOrthogonalSubspaces
import P.PureShimura.P.PadicCongruenceNeighborhoods

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.M
open Matrix Filter Topology PureShimura2.L PureShimura2.E PureShimura2.E.TorsionApproximation RealInnerProductSpace IsUltrametricDist
open W (FrameworkConditions realSquareMatrix)
variable {D : Datum2} {r : ℕ} [hr : Fact r.Prime]

structure firstRadius {G : Type} [Group G] [TopologicalSpace G] (x : Fin 3 → Fin 3 → ℚ_[r] → G) : Prop where
  height_bound_of_offdiag : ∀ i j, i ≠ j → Continuous (x i j) ∧ x i j 0 = 1 ∧ ∀ a b, x i j (a + b) = x i j a * x i j b
  stabilizer_proj_eq_of_cond_indep : ∀ i j k, i ≠ j ∧ k ≠ i ∧ k ≠ j → ∀ a b, x i j a * x j k b = x j k b * x i j a * x i k (a * b) ∧
    Commute (x i k a) (x i j b) ∧ Commute (x i k a) (x j k b)
theorem exists_root_unipotents {Z} (T : hBetaLe5 D Z) (G : Subgroup (GL (Fin D.n) ℚ_[r])) (m : ∀ Y (n : IsNilpotent (ad D.L _ Y)) t, unipotent n t ∈ G) :
    ∃ x : Fin 3 → Fin 3 → ℚ_[r] → G, firstRadius x ∧ ∀ i j (d : i ≠ j) t, (x i j t).1 = unipotent (T.empty2 d) t := by
  obtain ⟨x, h⟩ : ∃ x : Fin 3 → Fin 3 → ℚ_[r] → G, ∀ i j (d : i ≠ j) t, x i j t = ⟨unipotent (T.empty2 d) t, m _ _ t⟩ :=
    ⟨fun i j t => if d : i ≠ j then ⟨unipotent (T.empty2 d) t, m _ _ t⟩ else 1, fun i j d t => dif_pos d⟩
  have c0 : ∀ {A B : Vec2 D.n ℚ_[r]}, ad D.L _ A *ᵥ B = 0 → ∀ a b : ℚ_[r], Commute (ad D.L _ (a • A)) (ad D.L _ (b • B)) := fun e a b =>
    sub_eq_zero.1 (by rw [← ad_bracket_eq_commutator, ad_smul a, smul_mulVec, mulVec_smul, e, smul_zero, smul_zero, ad_zero])
  have c1 : ∀ {i j k l} (d : i ≠ j) (d' : k ≠ l), ad D.L _ (Z i j) *ᵥ Z k l = 0 → ∀ a b, Commute (x i j a) (x k l b) := fun d d' e a b => by
    rw [h _ _ d, h _ _ d']
    exact Subtype.ext (Units.ext (mul_exp_eq_exp_mul_of_intertwine2 (mul_exp_eq_exp_mul_of_intertwine2 (c0 e a b).symm.eq (isNilpotent_ad_smul (T.empty2 d) a) (isNilpotent_ad_smul (T.empty2 d) a)).symm
      (isNilpotent_ad_smul (T.empty2 d') b) (isNilpotent_ad_smul (T.empty2 d') b)))
  refine ⟨x, ⟨fun i j d => ?_, fun i j k ⟨d, p, q⟩ a b => ?_⟩, fun i j d t => by rw [h i j d]⟩
  · rw [funext (h i j d)]
    exact ⟨(continuous_unipotentGL_and_zero (T.empty2 d)).1.subtype_mk _, Subtype.ext (continuous_unipotentGL_and_zero (T.empty2 d)).2, fun a b => Subtype.ext (Units.ext (show adExp D _ = adExp D _ * adExp D _ by
      rw [adExp, add_smul, ad_add]
      exact IsNilpotent.exp_add_of_commute (c0 (ad_mulVec_self _) a b) (isNilpotent_ad_smul (T.empty2 d) a) (isNilpotent_ad_smul (T.empty2 d) b)))⟩
  obtain ⟨-, e1, e2⟩ := (T.rel i k p.symm).2 j d.symm q.symm
  refine ⟨?_, c1 p.symm d e1 a b, c1 p.symm q.symm e2 a b⟩
  rw [h _ _ d, h _ _ q.symm, h _ _ p.symm]
  exact Subtype.ext (Units.ext (exp_mul_exp_heisenberg (isNilpotent_ad_smul (T.empty2 d) a) (isNilpotent_ad_smul (T.empty2 q.symm) b) (by
    rw [← ad_bracket_eq_commutator, ad_smul a, smul_mulVec, mulVec_smul, smul_smul, show ad D.L _ (Z i j) *ᵥ Z j k = _ from ((T.rel i j d).2 k p q).1])
    (c0 e1 _ a) (c0 e2 _ b)))
section
variable {G : Type} [Group G] [TopologicalSpace G] {x : Fin 3 → Fin 3 → ℚ_[r] → G} (h : firstRadius x)
include h
theorem firstRadius.inv2 {i j} (d : i ≠ j) (a) : (x i j a)⁻¹ = x i j (-a) :=
  inv_eq_of_mul_eq_one_right (by rw [← (h.height_bound_of_offdiag i j d).2.2, add_neg_cancel, (h.height_bound_of_offdiag i j d).2.1])
theorem firstRadius.ultralimitFiltration {i j} (d : i ≠ j) (a) : Tendsto (fun m : ℕ => x i j a ^ r ^ m) atTop (𝓝 1) := by
  have : ∀ N : ℕ, x i j (N * a) = x i j a ^ N := fun N => by
    induction N with
    | zero => simp [(h.height_bound_of_offdiag i j d).2.1]
    | succ N ih => rw [Nat.cast_succ, add_one_mul, (h.height_bound_of_offdiag i j d).2.2, ih, pow_succ]
  simp only [← this, Nat.cast_pow, ← (h.height_bound_of_offdiag i j d).2.1]
  exact ((h.height_bound_of_offdiag i j d).1.tendsto 0).comp (zero_mul a ▸ tendsto_pow_prime_zero.mul_const a)
theorem firstRadius.unipotent_decomposition_of_closure {g k : G} (a : g ∈ Subgroup.zpowers (x 2 0 (r : ℚ_[r])⁻¹)) (b : k ∈ Subgroup.closure {x 0 1 1, x 1 2 1}) :
    (∃ t, ‖t‖ ≤ r ∧ g = x 2 0 t) ∧ ∃ a b c, (‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ‖c‖ ≤ 1) ∧ k = x 0 1 a * x 1 2 b * x 0 2 c := by
  have u : ∀ {a b : ℚ_[r]} {c : ℝ}, ‖a‖ ≤ c → ‖b‖ ≤ c → ‖a + b‖ ≤ c := fun a b => (norm_add_le_max _ _).trans (max_le a b)
  have ad := fun i j d => (h.height_bound_of_offdiag i j d).2.2
  refine ⟨(Subgroup.zpowers_le (H := ⟨⟨⟨{g | ∃ t : ℚ_[r], ‖t‖ ≤ r ∧ g = x 2 0 t}, fun ⟨s, a, e⟩ ⟨t, b, f⟩ =>
    ⟨s + t, u a b, by rw [e, f, ad 2 0 (by decide)]⟩⟩, 0, by simp, (h.height_bound_of_offdiag 2 0 (by decide)).2.1.symm⟩, fun ⟨s, a, e⟩ =>
      ⟨-s, by rwa [norm_neg], by rw [e, h.inv2 (by decide)]⟩⟩)).2 ⟨_, by simp, rfl⟩ a, ?_⟩
  have st : ∀ s : ℚ_[r], ‖s‖ ≤ 1 → ∀ g, g = x 0 1 s ∨ g = x 1 2 s → ∀ k, (∃ a b c, (‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ‖c‖ ≤ 1) ∧
      k = x 0 1 a * x 1 2 b * x 0 2 c) → ∃ a b c, (‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ‖c‖ ≤ 1) ∧ g * k = x 0 1 a * x 1 2 b * x 0 2 c := by
    rintro s n _ (rfl | rfl) _ ⟨a, b, c, ⟨p, q, w⟩, rfl⟩
    · exact ⟨s + a, b, c, ⟨u n p, q, w⟩, by simp only [ad 0 1 (by decide), mul_assoc]⟩
    refine ⟨a, s + b, -(a * s) + c, ⟨p, u n q, u (by rw [norm_neg, norm_mul]; exact mul_le_one₀ p (norm_nonneg _) n) w⟩, ?_⟩
    rw [ad 1 2 (by decide), ad 0 2 (by decide), ← h.inv2 (by decide), ← mul_assoc (x 0 1 a), (h.stabilizer_proj_eq_of_cond_indep 0 1 2 (by decide) a s).1,
      mul_assoc _ (x 0 2 _), (h.stabilizer_proj_eq_of_cond_indep 0 1 2 (by decide) _ b).2.2.eq]
    group
  induction b using Subgroup.closure_induction_left with
  | one => exact ⟨0, 0, 0, by simp, by simp [h.height_bound_of_offdiag]⟩
  | mul_left g m k _ ih => exact st 1 (by simp) g m k ih
  | inv_mul_cancel g m k _ ih =>
    exact st (-1) (by simp) _ (m.imp (fun e => e ▸ h.inv2 (by decide) 1) fun e : g = _ => e ▸ h.inv2 (by decide) 1) k ih
end

theorem exists_bounded_approx_element (tau : KernelSquareTorsionApproximation) (derivation_kernel_of_local_constancy : DerivationKernelCondition) (approximate_nilpotent_ad_exp : ArithmeticElementsLiftToSiegel) (sp : W.isIrreducibleDatum D) (hRLe20 : 16 ≤ r) {Z} (T : hBetaLe5 D Z) {ν : SquareMatrix D.n ℚ_[r] → ℝ → Prop} {c : ℝ}
    (n1 : ν 1 1) (neg_one_zpow_mul_self3 : ∀ g a k b, ν g a → ν k b → ν (g * k) (a * b)) (hRoot18 : ∀ i j, i ≠ j → ∀ t : ℚ_[r], ‖t‖ ≤ r → ν (adExp D (t • Z i j)) c)
    {Δ : Type} [Group Δ] (a : Δ →* SquareMatrix D.n ℚ) (ha : ∀ α, α ∈ UniformResiduesBelowDepth D r 3 ↔ ∃ δ, a δ = α) (R : DegreeCompatible Δ)
    (scaleChain : Dense {v | ∃ j, R.Invariant2 {δ | ∃ γ ∈ D.level2 (3 * r ^ j), queryKey γ = a δ} v}) {u v e : R.H} (e1 : R.Invariant2 Set.univ e) (e2 : ‖e‖ = 1)
    (eg : ∀ w j, R.Invariant2 {δ | ∃ γ ∈ D.level2 (3 * r ^ j), queryKey γ = a δ} w → FrameworkConditions D ⊆ closure (realSquareMatrix '' (a '' {δ | R.π δ w = w})) → ⟪w, u⟫ = ⟪w, v⟫)
    {j : ℕ} (lt : ‖u‖ * ‖v‖ < 2 ^ j * ⟪u, e⟫ ^ 2) : ∃ δ g, ⟪R.π δ u, v⟫ ≠ 0 ∧ ν g ((c ^ 4) ^ (j + 1)) ∧ ‖toPadicSquareMatrix (a δ) - g‖ < 1 := by
  have hThreeLtR : 3 < r := by omega
  obtain ⟨p, hp⟩ : ∃ p : Δ →* GL (Fin D.n) ℚ_[r], ∀ δ, (p δ).1 = toPadicSquareMatrix (a δ) := ⟨((ratMatrixCastHom ℚ_[r]).toMonoidHom.comp a).toHomUnits, fun _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Subgroup (GL (Fin D.n) ℚ_[r]), (G : Set _) = closure (Set.range p) := ⟨p.range.topologicalClosure, rfl⟩
  have cG : IsClosed (G : Set (GL (Fin D.n) ℚ_[r])) := hG ▸ isClosed_closure
  have hExpMem : ∀ Y (n : IsNilpotent (ad D.L _ Y)) t, unipotent n t ∈ G := fun Y n t => hG.ge
    ((Units.isOpenEmbedding_val.isInducing.closure_eq_preimage_closure_image _).ge (Metric.mem_closure_iff.2 fun ε e => by
      obtain ⟨α, m, d⟩ := approximate_nilpotent_ad_exp D r 3 _ (PadicLevelBounds.AdelicCongruence.hNormHeight2 sp) three_pos ((Nat.coprime_primes Nat.prime_three hr.1).2 hThreeLtR.ne) (isNilpotent_ad_smul n t) ε e
      obtain ⟨δ, rfl⟩ := (ha α).1 m
      exact ⟨_, ⟨_, ⟨δ, rfl⟩, hp δ⟩, by rw [dist_comm, dist_eq_norm]; exact (norm_lt_iff_entries e).2 d⟩))
  obtain ⟨q, hq⟩ : ∃ q : Δ →* G, ∀ δ, (q δ).1 = p δ := ⟨p.codRestrict G fun δ => hG.ge (subset_closure ⟨δ, rfl⟩), fun _ => rfl⟩
  have dq : DenseRange q := Subtype.dense_iff.2 (hG.le.trans (closure_mono (by rintro _ ⟨δ, rfl⟩; exact ⟨_, ⟨δ, rfl⟩, hq δ⟩)))
  have hValCont : Continuous fun g : G => g.1.1 := Units.continuous_val.comp continuous_subtype_val
  replace scaleChain : Dense {v | ∃ O, IsOpen O ∧ 1 ∈ O ∧ R.Invariant2 (q ⁻¹' O) v} := scaleChain.mono fun w h => h.elim fun j f =>
    ⟨_, isOpen_lt (hValCont.sub continuous_const).norm continuous_const, show ‖(1 : SquareMatrix D.n ℚ_[r]) - 1‖ < ‖(r : ℚ_[r])‖ ^ j by
      rw [sub_self, norm_zero]; exact pow_pos hrZeroCond j, fun δ m => f δ (exists_congruence_preimage_of_close hThreeLtR ((ha _).2 ⟨δ, rfl⟩) (by rw [← hp, ← hq]; exact m))⟩
  obtain ⟨π, p1, p2⟩ := extended_group_law_consequences Δ G q R dq (scaleChain.mono fun w h => h.imp fun O o => ⟨o.1.mem_nhds o.2.1, o.2.2⟩)
  obtain ⟨x, hx, ex⟩ := exists_root_unipotents T G hExpMem
  obtain ⟨y, hy⟩ : ∃ y, y = ![x 0 1 1, x 1 2 1, x 2 0 (r : ℚ_[r])⁻¹] := ⟨_, rfl⟩
  obtain ⟨u₀, hFixed, hOrthogonal⟩ : ∃ u₀, (∀ i, π (y i) u₀ = u₀) ∧ ∀ w, (∀ i, π (y i) w = w) → ⟪w, u - u₀⟫ = 0 := by
    obtain ⟨P, hP⟩ := W.split ⟨⟨⟨{w | ∀ i, π (y i) w = w}, fun a b i => by rw [map_add, a i, b i]⟩, fun i => map_zero _⟩,
      fun c w a i => by rw [map_smul, a i]⟩ (show IsClosed {w | ∀ i, π (y i) w = w} from
        Set.setOf_forall _ ▸ isClosed_iInter fun i => isClosed_eq (π (y i)).continuous continuous_id)
    exact ⟨P u, hP u⟩
  obtain ⟨S, hS⟩ : ∃ S : Subgroup G, ∀ g, g ∈ S ↔ π g u₀ = u₀ :=
    ⟨⟨⟨⟨{g | π g u₀ = u₀}, fun {g _} a b => by rw [Set.mem_setOf_eq, map_mul]; exact (congrArg (π g) b).trans a⟩, by simp⟩,
      fun {g} a => by rw [Set.mem_setOf_eq, map_inv]; exact (π g).symm_apply_eq.2 (Eq.symm a)⟩, fun _ => Iff.rfl⟩
  have cS : IsClosed (S : Set G) := Set.ext hS ▸ isClosed_eq (p2 u₀).1 continuous_const
  have hFixU : ∀ δ, (∃ g ∈ S.map G.subtype, g.1 = toPadicSquareMatrix (a δ)) → R.π δ u₀ = u₀ := by
    rintro δ ⟨_, ⟨g, m, rfl⟩, e⟩
    rw [← p1, show q δ = g from Subtype.ext (Units.ext (by rw [hq, hp]; exact e.symm))]
    exact (hS g).1 m
  have hGenMem : ∀ i j t, i ≠ j → x i j t ∈ S := (gen G r).1 x S cS (fun i j d => ⟨(hx.height_bound_of_offdiag i j d).1, fun a b => ⟨(hx.height_bound_of_offdiag i j d).2.2 a b,
    fun k p q => by
      have c := hx.stabilizer_proj_eq_of_cond_indep i j k ⟨d, p, q⟩
      rw [(c a b).1, ← ((c _ b).2.2.mul_right (c _ a).2.1).eq]; group⟩⟩)
    ((hS _).2 (by subst hy; exact hFixed 0)) ((hS _).2 (by subst hy; exact hFixed 1)) ((hS _).2 (by subst hy; exact hFixed 2))
  obtain ⟨⟨i, g1⟩, g2⟩ := closed_subgroup_contains_congruence_and_dense tau derivation_kernel_of_local_constancy D r (S.map G.subtype) sp hThreeLtR T (cG.isClosedEmbedding_subtypeVal.isClosedMap _ cS)
    (fun i j d t => ⟨_, hGenMem i j t d, ex i j d t⟩) (by
      rintro _ ⟨s, m, rfl⟩ Y n t
      exact ⟨⟨_, hExpMem Y n 1⟩, (hS _).2 ((gen G r).2 ⟨R.H, π⟩ u₀ s _ (p2 u₀).1 ((hS s).1 m) (tendsto_subtype_rng.2 t)), rfl⟩)
  have hInnerEq : ⟪u₀, u⟫ = ⟪u₀, v⟫ := eg u₀ i (fun δ h => h.elim fun γ m => hFixU δ (m.2 ▸ g1 γ m.1)) (g2.trans (closure_mono (Set.image_mono
    fun α m => ((ha α).1 m.1).elim fun δ e => ⟨δ, hFixU δ (by rw [e]; exact m.2), e⟩)))
  have hSqLe : ⟪u, e⟫ ^ 2 ≤ |⟪u₀, v⟫| := by
    have a := hOrthogonal u₀ hFixed
    have b := hOrthogonal e fun i => (p2 e).2 _ isOpen_univ e1 _ trivial
    rw [inner_sub_right, sub_eq_zero] at a b
    rw [← hInnerEq, a, real_inner_comm, b, real_inner_self_eq_norm_sq, abs_pow]
    exact sq_le_sq.2 (by simpa [e2] using abs_real_inner_le_norm e u₀)
  have hDense : ∀ i j t, i ≠ j → Dense {w | ∃ m, π (x i j t ^ r ^ m) w = w} := fun i j t d => scaleChain.mono fun w h => h.elim fun O o =>
    ((hx.ultralimitFiltration d t).eventually (o.1.mem_nhds o.2.1)).exists.imp fun _ => (p2 w).2 O o.1 o.2.2 _
  have hRel := fun i j k d a b => And.intro (hx.stabilizer_proj_eq_of_cond_indep i j k d a b).1 (And.intro (hx.stabilizer_proj_eq_of_cond_indep i j k d (a * b) a).2.1
    (And.intro (hx.stabilizer_proj_eq_of_cond_indep i j k d (a * b) b).2.2 (hDense i k (a * b) d.2.1.symm)))
  obtain ⟨s, s1, s2, hS2⟩ := invariant_projection_statement G ⟨R.H, π⟩ y ![x 0 2 (1 * 1), x 1 0 (1 * (r : ℚ_[r])⁻¹), x 2 1 ((r : ℚ_[r])⁻¹ * 1)] r j u v u₀ hr.1 hRLe20
    (fun i => by
      subst hy
      fin_cases i
      exacts [hRel 0 1 2 (by decide) _ _, hRel 1 2 0 (by decide) _ _, hRel 2 0 1 (by decide) _ _])
    (Set.forall_mem_range.2 hFixed) (fun w f => (real_inner_comm _ _).trans (hOrthogonal w (Set.forall_mem_range.1 f)))
    (lt.trans_le (mul_le_mul_of_nonneg_left hSqLe (by positivity)))
  have sz : ν (s.map fun p : G × G => p.1 * p.2).prod.1.1 ((c ^ 4) ^ s.length) := by
    clear s1 hS2
    subst hy
    have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr.1.pos
    have hNormBound : ∀ i j, i ≠ j → ∀ t : ℚ_[r], ‖t‖ ≤ r → ν (x i j t).1.1 c := fun i j d t m => by rw [ex i j d]; exact hRoot18 i j d t m
    induction s with
    | nil => exact n1
    | cons b s ih =>
      obtain ⟨⟨m1, hRhoInv⟩, hRest⟩ := List.forall_mem_cons.1 s2
      obtain ⟨⟨t, a1, a2⟩, a, b', c', ⟨hScaledLe, hTagCapacity, hFirstIndexCard⟩, hConstructionCost⟩ := hx.unipotent_decomposition_of_closure m1 hRhoInv
      rw [List.map_cons, List.prod_cons, List.length_cons, a2, hConstructionCost, show (c ^ 4) ^ (s.length + 1) = c * (c * c * c) * (c ^ 4) ^ s.length by ring]
      exact neg_one_zpow_mul_self3 _ _ _ _ (neg_one_zpow_mul_self3 _ _ _ _ (hNormBound 2 0 (by decide) t a1) (neg_one_zpow_mul_self3 _ _ _ _ (neg_one_zpow_mul_self3 _ _ _ _ (hNormBound 0 1 (by decide) a (hScaledLe.trans r1))
        (hNormBound 1 2 (by decide) b' (hTagCapacity.trans r1))) (hNormBound 0 2 (by decide) c' (hFirstIndexCard.trans r1)))) (ih hRest)
  generalize (s.map fun p : G × G => p.1 * p.2).prod = w at hS2 sz
  obtain ⟨δ, d1, d2⟩ := dq.exists_mem_open ((isOpen_ne_fun ((p2 u).1.inner (continuous_const (y := v))) (continuous_const (y := 0))).inter
    (isOpen_lt (hValCont.sub (continuous_const (y := w.1.1))).norm (continuous_const (y := 1)))) ⟨w, hS2, by simp⟩
  exact ⟨δ, _, p1 δ ▸ d1, s1 ▸ sz, by rw [← hp, ← hq]; exact d2⟩

end PureShimura2.SubdataAndModularForms.M
