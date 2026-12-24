/- Reading edition
Builds bounded commuting subgroups from families with bounded power denominators, uses
pigeonhole to find close pairs among many separable powers, and bounds lattice class
counts by a power of Np.
-/

import P.SpecialPoints.P.PadicMatrixPowerNormalization

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.Reduction16
open Matrix Datum2
open L (harm)
open Transfer4 (logT queryKey Lower2)
open PureShimuraBounds2.PadicQuantitativeReduction (mul_supported)
section
variable {n p : ℕ}
theorem scaled_bound_of_dvd {q : PrimesAwayFromP p} {N M : ℕ} {a : SquareMatrix n (HasBoundedProjectiveCoords p)} (d : N ∣ M) (h : densityProperty q 1 ((N : HasBoundedProjectiveCoords p) • a)) : densityProperty q 1 ((M : HasBoundedProjectiveCoords p) • a) := fun i j =>
  ((norm_mul (M : ℚ_[q.1.1]) _).trans_le (mul_le_mul_of_nonneg_right (norm_natCast_le_of_dvd q d) (norm_nonneg _))).trans
    ((norm_mul (N : ℚ_[q.1.1]) _).symm.trans_le (h i j))
theorem commute_conj_of_commute {G : Type} [Group G] {w η t : G} (h : Commute (w⁻¹ * η * w) t) : Commute η (w * t * w⁻¹) := by
  have := h.map (MulAut.conj w)
  rwa [show MulAut.conj w (w⁻¹ * η * w) = η by rw [MulAut.conj_apply]; group] at this
theorem exists_bounded_commuting_subgroup {ι : Type} (t : ι → U n p) (Z : U n p → Prop) (s : Finset ι)
    (h : ∀ i ∈ s, (∃ M, ∀ k : ℕ, LevelBounded M (t i ^ k)) ∧ Z (t i) ∧ ∀ η, Z η → Commute η (t i)) :
    ∃ (T : Subgroup (U n p)) (N : ℕ), (∀ i ∈ s, t i ∈ T) ∧ ∀ a ∈ T, LevelBounded N a ∧ ∀ η, Z η → Commute η a := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨⊥, 1, by simp, by
      rintro _ rfl
      exact ⟨denominator_one_iff_local_bounds.2 fun _ => ⟨one_entries_norm_le_one, one_entries_norm_le_one⟩, fun _ _ => .one_right _⟩⟩
  | cons i s m ih =>
    obtain ⟨T, N, a, b⟩ := ih fun j k => h j (Finset.mem_cons_of_mem k)
    obtain ⟨⟨M, c⟩, z, d⟩ := h i (Finset.mem_cons_self _ _)
    refine ⟨⟨⟨⟨{x | ∃ a ∈ T, ∃ k : ℤ, x = a * t i ^ k}, ?_⟩, 1, one_mem _, 0, by simp⟩, ?_⟩, N * M,
      (Finset.forall_mem_cons _ _).2 ⟨⟨1, one_mem _, 1, by simp⟩, fun j k => ⟨_, a j k, 0, by simp⟩⟩, ?_⟩
    · rintro _ _ ⟨x, u, k, rfl⟩ ⟨y, v, l, rfl⟩
      exact ⟨_, mul_mem u v, k + l, by rw [_root_.zpow_add, (((b y v).2 _ z).zpow_left k).mul_mul_mul_comm]⟩
    · rintro _ ⟨x, u, k, rfl⟩
      exact ⟨_, inv_mem u, -k, by rw [← (((b x u).2 _ z).zpow_left k).eq, _root_.mul_inv_rev, _root_.zpow_neg]⟩
    · rintro _ ⟨x, u, k, rfl⟩
      refine ⟨(b x u).1.mul ?_, fun η e => ((b x u).2 η e).mul_right ((d η e).zpow_right k)⟩
      obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
      exacts [(c k).of_dist_le2 (_root_.zpow_natCast _ _).symm, (c k).inv2.of_dist_le2 (by rw [_root_.zpow_neg, _root_.zpow_natCast])]
end
variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ}
theorem absHeight_of_lower {x : (SquareMatrix D.n ℚ)ˣ} {d : ℕ} (h : D.Hom D x.1) (d0 : 0 < d) (a : ∃ A, queryKey A = (d : ℚ) • x.1) (b : ∃ A, queryKey A = (d : ℚ) • x⁻¹.1) :
    normProduct.IsBoundedIsogeny D D d x.1 := K.absoluteHeight_iff.2 ⟨d0, coe_units_inv x ▸ x.mul_inv, h, B.hom_inv h ((isUnit_iff_isUnit_det _).1 x.isUnit).ne_zero, a,
  coe_units_inv x ▸ b⟩

theorem small_point_gap_and_counting3 : PureShimuraBounds2.PadicQuantitativeReduction.SmallPointGapAndCounting := fun D C p hp e h3 c1 c2 finiteness_branch_of_auxiliary_results exponent25 slotData grp red rat hPairExists bounded_index_of_group_inputs P γ θ g N N₁ N₂ T ⟨⟨b, bs⟩, exceptionRateNNReal, hg⟩ hMemSubgroup2 hT ι s t ht l =>
    by_contra fun no => by
  classical
  replace no : ∀ i ∈ s, ∀ j ∈ s, LevelBounded 1 (g⁻¹ * ((t i)⁻¹ * t j) * g) → i = j := fun i a j b c => by_contra fun d => no ⟨i, a, j, b, d, c⟩
  obtain ⟨gp, ga, -⟩ := grp
  obtain ⟨g1, gi⟩ := gp _ (.inl (.inr rfl))
  have r2 := fun P Q => (red.2.1 P Q).2
  have hGroupCond := conj_denominator_one_of_bounded hp.out hg.2.1 (integral_of_mem_level_three bs.2.2.2.1) hg.2.2.1
  have hGammaRelation : scaledOrbitSet e γ θ γ := ⟨mem_good_of_mem_levelSet bs.2.2.2.1, .refl _, exceptionRateNNReal.2.2⟩
  let S : Submonoid (U D.n p) :=
    { carrier := {η | scaledOrbitSet e γ θ η ∧ IntegralChangeOfBasis P (P.rightMulA η.1) ∧ ∃ t ∈ T, LevelBounded 1 (g⁻¹ * (t * η) * g)}
      mul_mem' := fun ⟨a, b, t, c, d⟩ ⟨a', b', t', c', d'⟩ => ⟨⟨(gi _ a.1).2.2 _ a'.1, a.2.1.mul_left a'.2.1, a.2.2.mul_left a'.2.2⟩,
        (r2 _ _ b').2.1 _ (.inl (mulRight_mulRight (P := P) _ _ ▸ (r2 _ _ b).2.2 _ (ga a'.1))), _, T.mul_mem c c',
        (d.mul d').of_dist_le2 (conj_mul_of_commute ((hT _ c').2 _ (.inr a)) _ _ _)⟩
      one_mem' := ⟨⟨g1, .one_left _, .one_left _⟩, (mulRight_one (P := P)).symm ▸ (r2 _ _ exceptionRateNNReal.2.1).2.1 _ (.inl (r2 _ _ exceptionRateNNReal.2.1).1), 1, T.one_mem,
        (hGroupCond.pow 0).of_dist_le2 (by group)⟩ }
  have hS := bounded_index_of_group_inputs P b γ (S.map (Units.coeHom _)) (N₂ * (N₁ * 1 * N₁)) bs (by
    rintro _ ⟨η, ⟨a, b, t, c, d⟩, rfl⟩
    exact ⟨a.1, b, congrArg Units.val a.2.1, ((hT t c).1.inv2.mul ((hg.2.1.mul d).mul hg.2.1.inv2)).of_dist_le2 (y := η) (by group)⟩)
  rw [Submonoid.coe_map, Units.coeHom_injective.encard_image, ← Nat.cast_pow] at hS
  have := PureShimura2.Reduction16.card_le_of_bounded_degree_relation s (fun i j => ∃ η ∈ S, LevelBounded 1 (g⁻¹ * ((t i)⁻¹ * η * t j) * g)) (B := (3 * N * p) ^ exponent25) (fun s' hSSub l => ?_) fun j _ =>
    ⟨(encard_le_of_injective_rel _ (fun i m => m.2) fun i a i' b η c d => no i a.1 i' b.1 ((c.mul d.inv2).of_dist_le2 (by group))).trans hS,
      (encard_le_of_injective_rel _ (fun i m => m.2) fun i a i' b η c d => no i a.1 i' b.1 ((c.inv2.mul d).of_dist_le2 (by group))).trans hS⟩
  · have x1 : p ≤ N * p := Nat.le_mul_of_pos_left _ hg.2.2.2.1
    have scaled_C_zero_add_beta_le_C_zero_aux : 3 * N * p ≤ N * p * (N * p) := by rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    have hFactorBound8 : 2 * p ^ slotData + 1 ≤ N * p * (N * p) ^ slotData := (show _ ≤ 3 * p ^ slotData by have := pow_pos hp.out.pos slotData; omega).trans
      (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left x1 _))
    exact l.not_ge (this.trans ((Nat.mul_le_mul (Nat.pow_le_pow_left scaled_C_zero_add_beta_le_C_zero_aux _) hFactorBound8).trans_eq (by generalize N * p = X; ring)))
  have hTProp := fun i (m : i ∈ s') => (ht i (hSSub m)).1
  have key : ∀ i x M, Commute x (t i) → LevelBounded M (g⁻¹ * x * g) → hasDenominatorBound M ((t i * g).1⁻¹ * x.1 * (t i * g).1) :=
    fun i x M c d => coe_units_inv (t i * g) ▸ d.of_dist_le2 (y := (t i * g)⁻¹ * x * (t i * g)) (by
      conv_lhs => rw [← c.symm.inv_mul_cancel]
      group) rfl
  obtain ⟨i, hiMem, j, hjMem7, ne, κ, hKappa, h⟩ := hPairExists _ _ γ θ ι _ (fun _ => P) (fun i => (t i * g).1) ⟨three_pos, dvd_rfl, K.finiteness_branch_of_auxiliary_results h3⟩
    l exceptionRateNNReal.1 fun i m => ⟨(rat P b γ bs).1, exceptionRateNNReal.2.1, K.gen_mul_mem (ht i (hSSub m)).2 hMemSubgroup2, key i γ 1 ((hT _ (hTProp i m)).2 _ (.inr hGammaRelation)) hGroupCond,
      key i θ N ((hT _ (hTProp i m)).2 _ (.inl rfl)) hg.2.2.2⟩
  obtain ⟨⟨κ, rfl⟩, -⟩ := (gp _ (.inr ⟨_, rfl⟩)).2 κ hKappa
  simp only [← coe_units_inv, ← Units.val_mul, Units.val_inj] at h
  have d : LevelBounded 1 (g⁻¹ * ((t i)⁻¹ * (t i * g * κ * (t j * g)⁻¹) * t j) * g) := (integral_of_mem_level_three hKappa).of_dist_le2 (by group)
  have z : scaledOrbitSet e γ θ _ := ⟨h.1, h.2.1, h.2.2.1⟩
  exact ⟨i, hiMem, j, hjMem7, ne, _, ⟨z, (r2 _ _ h.2.2.2).1, _, T.mul_mem (T.inv_mem (hTProp i hiMem)) (hTProp j hjMem7),
    d.of_dist_le2 (by rw [mul_assoc (t i)⁻¹, ((hT _ (hTProp j hjMem7)).2 _ (.inr z)).eq, mul_assoc (t i)⁻¹])⟩, d⟩

section
variable [hp : Fact p.Prime] (approximate_nilpotent_ad_exp : E.ArithmeticElementsLiftToSiegel) (hModelBound7 : E.SourceSlot D) (h3 : 3 < p)
include approximate_nilpotent_ad_exp hModelBound7 h3
theorem exists_int_lift_of_reduction {x : (SquareMatrix D.n ℚ)ˣ} {F N₁ : ℕ} (hx : D.Hom D x.1) (sp : (minpoly ℚ x.1).Separable) (hFirstFamily : 0 < F) (n0 : 0 < N₁)
    {𝒪 : Submonoid (SquareMatrix D.n ℚ)} (b : ∀ o ∈ 𝒪, ∃ A, queryKey A = (N₁ : ℚ) • o) (o : (F : ℚ) • x.1 ∈ 𝒪 ∧ (F : ℚ) • x⁻¹.1 ∈ 𝒪) :
    ∃ t : U D.n p, t.1 ∈ LinearGroup D p ∧ (∀ q : PrimesAwayFromP p, ¬ q.1.1 ∣ F → ev q t = ev q (toAdelicUnits p (x ^ mul_supported D.n))) ∧
      (∀ η, Commute η (toAdelicUnits p x) → Commute η t) ∧ ∃ M, ∀ k : ℕ, LevelBounded M (t ^ k) := by
  classical
  choose τ t1 t2 j hEstimate13 using fun q : PrimesAwayFromP p => PureShimuraBounds2.PadicQuantitativeReduction.exists_bounded_power_correction _ D.L q.1.1 (ev q (toAdelicUnits p x)) (L.killing_det_ne_zero D.mem) (isHom_intMatrixToReal _ (isHom_intMatrixToReal _ hx.1))
    ⟨_, sp.map (f := algebraMap ℚ _), by
      rw [Polynomial.aeval_map_algebraMap]
      exact (Polynomial.aeval_algHom_apply (Algebra.ofId ℚ ℚ_[q.1.1]).mapMatrix x.1 _).trans (by rw [minpoly.aeval, map_zero])⟩
  have ind : ∀ S : Finset (PrimesAwayFromP p), ∃ σ : U D.n p, σ.1 ∈ LinearGroup D p ∧ ∀ q, ev q σ = if q ∈ S then τ q else 1 := fun S => by
    induction S using Finset.cons_induction with
    | empty => exact ⟨1, K.mem_gen_of_mem_closure K.one_mem6, by simp⟩
    | cons q S m ih =>
      obtain ⟨σ, a, c⟩ := ih
      obtain ⟨ρ, r1, r2⟩ := B.exists_generator_lift h3 approximate_nilpotent_ad_exp hModelBound7 (t1 q)
      obtain ⟨ρ, rfl⟩ := (B.isAutomorphism_of_mem_generators h3 r1).1
      refine ⟨σ * ρ, K.gen_mul_mem a r1, fun q' => ?_⟩
      rw [map_mul, c]
      obtain rfl | ne := eq_or_ne q' q
      · rw [if_neg m, if_pos (Finset.mem_cons_self _ _), one_mul]; exact Units.ext r2.1
      · rw [show ev q' ρ = 1 from Units.ext (r2.2 q' ne), mul_one]; simp [ne]
  obtain ⟨S, hS⟩ : ∃ S : Finset (PrimesAwayFromP p), ∀ q, q ∈ S ↔ q.1.1 ∣ F := ⟨F.divisors.preimage (·.1.1) fun _ _ _ _ e => Subtype.ext (Subtype.ext e),
    fun q => Finset.mem_preimage.trans (Nat.mem_divisors.trans (and_iff_left hFirstFamily.ne'))⟩
  obtain ⟨σ, a, c⟩ := ind S
  have e1 : ∀ q : PrimesAwayFromP p, ¬ q.1.1 ∣ F → ev q (toAdelicUnits p x ^ mul_supported D.n * σ) = ev q (toAdelicUnits p (x ^ mul_supported D.n)) := fun q m => by
    rw [map_mul, c, if_neg (mt (hS q).1 m), mul_one, map_pow (toAdelicUnits p)]
  refine ⟨toAdelicUnits p x ^ mul_supported D.n * σ, K.gen_mul_mem (B.pow_mem7 (K.mem_gen_of_admissible (absHeight_of_lower hx (mul_pos n0 hFirstFamily) (by rw [Nat.cast_mul, mul_smul]; exact b _ o.1)
    (by rw [Nat.cast_mul, mul_smul]; exact b _ o.2))) _) a, e1, fun η k => (k.pow_right _).mul_right (Units.ext (ext_of_forall fun q =>
      congrArg Units.val (show ev q _ = ev q _ from ?_))), N₁ * ∏ q ∈ S, q.1.1 ^ j q, fun k => levelBounded_iff.2 ⟨mul_pos n0 (Finset.prod_pos fun q _ =>
        pow_pos q.1.2.pos _), fun q => ?_⟩⟩
  · rw [map_mul, map_mul, c]
    split_ifs
    exacts [t2 q _ (k.map (ev q)), Commute.one_right _]
  by_cases m : q.1.1 ∣ F
  · have e2 : ev q ((toAdelicUnits p x ^ mul_supported D.n * σ) ^ k) = (ev q (toAdelicUnits p x) ^ mul_supported D.n * τ q) ^ k := by
      rw [map_pow, map_mul, c, if_pos ((hS q).2 m), map_pow]
    have : ∀ y : U D.n p, (∀ u v, ‖(ev q y).1 u v‖ ≤ q.1.1 ^ j q) → densityProperty q 1 (((N₁ * ∏ q ∈ S, q.1.1 ^ j q : ℕ) : HasBoundedProjectiveCoords p) • y.1) := fun y r =>
      scaled_bound_of_dvd ((Finset.dvd_prod_of_mem (fun q : PrimesAwayFromP p => q.1.1 ^ j q) ((hS q).2 m)).mul_left _) fun u v =>
        ((norm_mul ((q.1.1 ^ j q : ℕ) : ℚ_[q.1.1]) _).trans_le (mul_le_mul_of_nonneg_left (r u v) (norm_nonneg _))).trans_eq (by
          rw [Nat.cast_pow, norm_pow, Padic.norm_p, ← mul_pow, inv_mul_cancel₀ (Nat.cast_ne_zero.2 q.1.2.ne_zero), one_pow])
    exact ⟨this _ fun u v => e2 ▸ (hEstimate13 q k u v).1, this _ fun u v => by rw [map_inv, e2]; exact (hEstimate13 q k u v).2⟩
  have : ∀ (y : (SquareMatrix D.n ℚ)ˣ) t, (F : ℚ) • y.1 ∈ 𝒪 → ev q (toAdelicUnits p (y ^ (mul_supported D.n * k))) = ev q t →
      densityProperty q 1 (((N₁ * ∏ q ∈ S, q.1.1 ^ j q : ℕ) : HasBoundedProjectiveCoords p) • t.1) := fun y t r e => scaled_bound_of_dvd (dvd_mul_right _ _) (scaled_bound_of_ev_eq e
    (scaled_bound_of_integral_multiple (F := F ^ (mul_supported D.n * k)) (fun d => m (q.1.2.dvd_of_dvd_pow d)) (b _ (by
      rw [Nat.cast_pow, Units.val_pow_eq_pow_val, ← smul_pow]; exact pow_mem r _))))
  have e2 : ev q (toAdelicUnits p (x ^ (mul_supported D.n * k))) = ev q ((toAdelicUnits p x ^ mul_supported D.n * σ) ^ k) := by rw [map_pow _ _ k, e1 q m, pow_mul, map_pow _ _ k, map_pow _ _ k]
  exact ⟨this x _ o.1 e2, this x⁻¹ _ o.2 (by rw [inv_pow, map_inv, map_inv, map_inv, e2])⟩

variable {e : Environment D C p} {P : CoordinateFamily e} {γ θ g w : U D.n p} {c N N₁ : ℕ} (h : PureShimuraBounds2.PadicQuantitativeReduction.natSmulCancels e c) (hw : w.1 ∈ LinearGroup D p) (hPairs2 : LevelBounded 1 w)
include h hw hPairs2
theorem exists_close_pair_of_separable_powers (d : CommutingPairData e P γ θ g N N₁) (hMemSubgroup2 : g.1 ∈ LinearGroup D p) (𝒪 : Submonoid (SquareMatrix D.n ℚ)) (b : ∀ o ∈ 𝒪, ∃ A, queryKey A = (N₁ : ℚ) • o) {ι : Type}
    (s : Finset ι) (x : ι → (SquareMatrix D.n ℚ)ˣ) (F : ι → ℕ) (hx : ∀ i ∈ s, (D.Hom D (x i).1 ∧ (minpoly ℚ (x i).1).Separable ∧ 0 < F i ∧
      ∀ j ∈ s, Commute (toAdelicUnits p (x j)) (toAdelicUnits p (x i))) ∧ (∀ η, η = θ ∨ scaledOrbitSet e γ θ η → Commute (w⁻¹ * η * w) (toAdelicUnits p (x i))) ∧
      (F i : ℚ) • (x i).1 ∈ 𝒪 ∧ (F i : ℚ) • (x i)⁻¹.1 ∈ 𝒪) (l : (N * p) ^ c < s.card) : ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧
      ∀ q : PrimesAwayFromP p, ¬ q.1.1 ∣ F i * F j → densityProperty q 1 (g⁻¹ * (w * toAdelicUnits p ((x i ^ mul_supported D.n)⁻¹ * x j ^ mul_supported D.n) * w⁻¹) * g).1 ∧
        densityProperty q 1 (g⁻¹ * (w * toAdelicUnits p ((x j ^ mul_supported D.n)⁻¹ * x i ^ mul_supported D.n) * w⁻¹) * g).1 := by
  choose! t t1 t2 hEstimate13 M zilber_pink_of_orthogonal_to_both using fun i m => exists_int_lift_of_reduction approximate_nilpotent_ad_exp hModelBound7 h3 (hx i m).1.1 (hx i m).1.2.1 (hx i m).1.2.2.1 d.hg.2.1.1 b (hx i m).2.2
  obtain ⟨T, N₂, T1, hTSpec⟩ := exists_bounded_commuting_subgroup (fun i => w * t i * w⁻¹) (fun η => (η = θ ∨ scaledOrbitSet e γ θ η) ∨ ∃ j ∈ s, η = w * t j * w⁻¹) s fun i m =>
    ⟨⟨M i, fun k => ((hPairs2.mul (zilber_pink_of_orthogonal_to_both i m k)).mul hPairs2.inv2).of_dist_le2 conj_pow.symm⟩, .inr ⟨i, m, rfl⟩, fun η a => commute_conj_of_commute (hEstimate13 i m _ (a.elim
      ((hx i m).2.1 η) fun ⟨j, m', a⟩ => by
        rw [a, show w⁻¹ * (w * t j * w⁻¹) * w = t j by group]
        exact (hEstimate13 j m' _ ((hx j m').1.2.2.2 i m)).symm))⟩
  obtain ⟨i, hiMem, j, hjMem7, ne, r⟩ := h P γ θ g N N₁ N₂ T d hMemSubgroup2 (fun t m => ⟨(hTSpec t m).1, fun η a => (hTSpec t m).2 η (.inl a)⟩) ι s _
    (fun i m => ⟨T1 i m, K.gen_mul_mem (K.gen_mul_mem hw (t1 i m)) (coe_units_inv w ▸ (K.gen_mul_inv_and_inv_mem h3 hw).2)⟩) l
  refine ⟨i, hiMem, j, hjMem7, ne, fun q a => ?_⟩
  have a1 := t2 i hiMem q fun b => a (b.mul_right _)
  have a2 := t2 j hjMem7 q fun b => a (b.mul_left _)
  have : ∀ i j, ev q (t i) = ev q (toAdelicUnits p (x i ^ mul_supported D.n)) → ev q (t j) = ev q (toAdelicUnits p (x j ^ mul_supported D.n)) →
      LevelBounded 1 (g⁻¹ * (w * ((t i)⁻¹ * t j) * w⁻¹) * g) → densityProperty q 1 (g⁻¹ * (w * toAdelicUnits p ((x i ^ mul_supported D.n)⁻¹ * x j ^ mul_supported D.n) * w⁻¹) * g).1 :=
    fun i j a b r u v => entry_eq_of_ev_eq (show ev q (g⁻¹ * (w * ((t i)⁻¹ * t j) * w⁻¹) * g) =
      ev q (g⁻¹ * (w * toAdelicUnits p ((x i ^ mul_supported D.n)⁻¹ * x j ^ mul_supported D.n) * w⁻¹) * g) by simp only [map_mul, map_inv, a, b]) u v ▸ (denominator_one_iff_local_bounds.1 r q).1 u v
  exact ⟨this i j a1 a2 (r.of_dist_le2 (by group)), this j i a2 a1 (r.inv2.of_dist_le2 (by group))⟩
theorem card_lattice_classes_le_power {b u} {W : ℕ → IntGL D.n} (bs : ExpansionTermIndex P b γ.1) (exceptionRateNNReal : θ.1 ∈ LinearGroup D p ∧ IntegralChangeOfBasis P (P.rightMulA θ.1) ∧ Commute γ θ) (hPairs3 : LevelBounded N θ) (hTagLimit : HasTaggedMatrixLimit u γ.1)
    (lw : ∀ M, logT p M → congruentModAwayFromP M (auxWidth p (queryKey (W M).1)) w.1) (Q : SquareMatrix D.n ℚ → Prop) (hQ : ∀ s : (SquareMatrix D.n ℚ)ˣ, D.Hom D s.1 → Q s.1 →
      ((minpoly ℚ s.1).Separable ∧ ∀ s' : (SquareMatrix D.n ℚ)ˣ, D.Hom D s'.1 → Q s'.1 → Commute (toAdelicUnits p s') (toAdelicUnits p s)) ∧ ∀ η, η = θ ∨ scaledOrbitSet e γ θ η → Commute (w⁻¹ * η * w) (toAdelicUnits p s)) {g : SquareMatrix D.n ℚ} (lv : logT p N₁) (hg : D.Hom D g)
    (cg : auxWidth p g * θ.1 = θ.1 * auxWidth p g) (dg : Lower2 N₁ g) (hCommute25 : ∃ A, queryKey (u (N₁ ^ 2)) * g = g * queryKey A) :
    Set.encard {Λ : Set (SquareMatrix D.n ℚ) | ∃ (s : SquareMatrix D.n ℚ) (d : ℕ), D.Hom D s ∧ Q s ∧ d.Coprime N₁ ∧ Lower2 d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : SquareMatrix D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = s ^ mul_supported D.n * queryKey (W (N₁ ^ 2))⁻¹.1 * g * queryKey A}} ≤ ((N * p) ^ c : ℕ) := by
  obtain ⟨g, rfl⟩ := Lower2.scaleParameter dg
  obtain ⟨A, hCommute25⟩ := hCommute25
  have hNSqAdmissible : logT p (N₁ ^ 2) := ⟨pow_pos lv.1 2, dvd_pow lv.2.1 two_ne_zero, lv.2.2.pow_left 2⟩
  have hDgCond := denominator_bound_of_rat (p := p) dg
  replace lw := congruentMod_iff_entry_bounds.1 (lw _ hNSqAdmissible)
  generalize W (N₁ ^ 2) = W at lw
  let V := segmentProfile (Int.castRingHom ℚ) W
  have sub : ∀ x y : (SquareMatrix D.n ℚ)ˣ, (∀ q : PrimesAwayFromP p, q.1.1 ∣ N₁ → densityProperty q 1 ((toAdelicUnits p g)⁻¹ * (w * toAdelicUnits p (x⁻¹ * y) * w⁻¹) * toAdelicUnits p g).1) → ∀ B,
      (∃ (d' : ℕ) (A : SquareMatrix D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = y.1 * V⁻¹.1 * g * queryKey A) →
      ∃ (d' : ℕ) (A : SquareMatrix D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = x.1 * V⁻¹.1 * g * queryKey A := fun x y k B ⟨d, A, a, b⟩ => by
    obtain ⟨d', A', -, a', b'⟩ := exists_int_matrix_of_local_bound {q : PrimesAwayFromP p | q.1.1 ∣ N₁} one_pos (α := (g⁻¹ * V * x⁻¹ * (y * V⁻¹ * g)).1) fun q m => by
      have := ((density_conj_of_levelBounded (x := toAdelicUnits p V * w⁻¹) hDgCond (congruentMod_iff_entry_bounds.2 fun q => ?_) q).densityOne_mul (k q m)).densityOne_mul (density_conj_of_levelBounded (x := w * toAdelicUnits p V⁻¹) hDgCond (congruentMod_iff_entry_bounds.2 fun q => ?_) q)
      · rw [← Units.val_mul, ← Units.val_mul, show _ * _ = toAdelicUnits p (g⁻¹ * V * x⁻¹ * (y * V⁻¹ * g)) by simp only [map_mul, map_inv]; group] at this
        rwa [Nat.cast_one, norm_one]
      · have := (lw q).mul (denominator_one_iff_local_bounds.1 hPairs2 q).2 (norm_nonneg _) one_pos.le
        rwa [mul_one, sub_mul, w.mul_inv] at this
      · have := (lw q).symm.mul (int_matrix_entries_norm_le_one W⁻¹.1) (norm_nonneg _) one_pos.le
        rwa [mul_one, sub_mul, ← adelic_map_mul, ← castIntMatrix_mul, W.mul_inv, K.castIntMatrix_one, adelic_map_one] at this
    refine ⟨d' * d, A' * A, (Nat.coprime_of_dvd fun l hl c c' => a' ⟨⟨l, hl⟩, fun e => ?_⟩ c' c).mul_left a, ?_⟩
    · exact hp.out.coprime_iff_not_dvd.1 lv.2.2.symm (e ▸ c')
    rw [Nat.cast_one, one_smul] at b'
    rw [Nat.cast_mul, mul_smul, b, castIntMatrix_mul, ← b', smul_mul_assoc, mul_smul_comm, ← mul_assoc]
    simp only [← Units.val_mul]
    congr 3
    group
  refine PureShimura2.Reduction16.encard_le_of_finset_card_le2 fun s hs => not_lt.1 fun l => ?_
  have : ∀ Λ ∈ s, ∃ (x : (SquareMatrix D.n ℚ)ˣ) (d : ℕ), D.Hom D x.1 ∧ Q x.1 ∧ d.Coprime N₁ ∧ Lower2 d x.1 ∧
      Λ = {B | ∃ (d' : ℕ) (A : SquareMatrix D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = (x ^ mul_supported D.n).1 * V⁻¹.1 * g * queryKey A} := fun Λ m => by
    obtain ⟨x, d, k⟩ := hs m
    obtain ⟨x, rfl⟩ := Lower2.scaleParameter k.2.2.2.1
    exact ⟨x, d, k⟩
  choose! x F x1 scaled_C_zero_add_beta_le_C_zero_aux hFactorBound8 hUnitData n_pos using this
  obtain ⟨i, hiMem, j, hjMem7, ne, r⟩ := exists_close_pair_of_separable_powers approximate_nilpotent_ad_exp hModelBound7 h3 h hw hPairs2 (g := toAdelicUnits p g) ⟨⟨b, bs⟩, exceptionRateNNReal, isHom_intMatrixToReal _ hg.1, hDgCond, fun q => conj_bound_of_close hDgCond
    (congruentMod_iff_entry_bounds.1 (hTagLimit _ hNSqAdmissible.1 hNSqAdmissible.2.2) q).symm (local_bound_of_eq ((mul_assoc _ _ _).trans ((congrArg (_ * ·) ((adelic_map_mul _ _).symm.trans
      ((congrArg _ hCommute25).trans (adelic_map_mul _ _)))).trans ((toAdelicUnits p g).inv_mul_cancel_left _))) (int_matrix_entries_norm_le_one A)), hPairs3.of_dist_le2 (by rw [mul_assoc, ← show toAdelicUnits p g * θ = θ * toAdelicUnits p g from Units.ext cg, inv_mul_cancel_left])⟩
    (K.mem_gen_of_admissible (absHeight_of_lower hg dg.1 (dg.2.2.imp fun _ a => a.elim fun _ => And.left) (coe_units_inv g ▸ dg.2.2.elim fun _ a => a.imp fun _ => And.right))) (MonoidHom.mrange (Int.castRingHom ℚ).mapMatrix) (by rintro _ ⟨A, rfl⟩; exact ⟨_, castIntMatrix_natCast_smul N₁ A⟩) s x F (fun i m =>
      let ⟨hAtZero3, _, A, B, a, b⟩ := hUnitData i m; let k := hQ _ (x1 i m) (scaled_C_zero_add_beta_le_C_zero_aux i m)
      ⟨⟨x1 i m, k.1.1, hAtZero3, fun j m' => k.1.2 _ (x1 j m') (scaled_C_zero_add_beta_le_C_zero_aux j m')⟩, k.2, ⟨A, a⟩, B, coe_units_inv (x i) ▸ b⟩) l
  replace r := fun (q : PrimesAwayFromP p) (m : q.1.1 ∣ N₁) => r q fun k => q.1.2.not_dvd_one (((hFactorBound8 i hiMem).mul_left (hFactorBound8 j hjMem7)).gcd_eq_one ▸ Nat.dvd_gcd k m)
  exact ne ((n_pos i hiMem).trans ((Set.ext fun B => ⟨sub _ _ (fun q m => (r q m).2) B, sub _ _ (fun q m => (r q m).1) B⟩).trans (n_pos j hjMem7).symm))

end
theorem reduction_from_subgroup_counting (approximate_nilpotent_ad_exp : E.ArithmeticElementsLiftToSiegel) (aut : hasTranslationInvariantSize.FixingEndomorphismProperties) (hRat2 : StabilizerFixesCentralizerModLevel) (reduction_from_matrix_bound : AdjointGenerated) : PureShimuraBounds2.PadicQuantitativeReduction.ReductionFromSubgroupCounting := fun D C p hp e h3 exponent25 c1 c2 finiteness_branch_of_auxiliary_results hModelBound7 left_independent_input_proof grp red one_le_Co inner_frame_apply_eq_matrix_sum
    P b γ u t θ N W w 𝔱 V x bs mk hTagLimit cN exceptionRateNNReal hTorsion17 lw ⟨wK, ⟨x₀, hBase60⟩, tg⟩ hx tV hw c' hc => by
  have ga := grp.2.1
  obtain ⟨r1, r2, -⟩ := red
  replace inner_frame_apply_eq_matrix_sum := inner_frame_apply_eq_matrix_sum.2
  obtain ⟨w, rfl⟩ := isUnit_nonsing_inv_iff.1 (inner_frame_apply_eq_matrix_sum _ wK.1).1.1
  have hGammaMem := (inner_frame_apply_eq_matrix_sum _ bs.2.2.2.1.1).1
  obtain ⟨γ, rfl⟩ := hGammaMem.1
  obtain ⟨θ, rfl⟩ := Lower2.scaleParameter (denominatorBound_of_heightData exceptionRateNNReal.1)
  simp only [FixesCombinedOffsets, ← coe_units_inv, inv_inv] at wK tg
  have hPairs2 : LevelBounded 1 w := (integral_of_mem_level_three wK).inv2
  have hHomogRep : harm D.L w.1 := harm.inv2 (inner_frame_apply_eq_matrix_sum _ wK.1).1.2 w.inv_mul
  have hCommGamma : Commute γ (toAdelicUnits p θ) := Units.ext (commute_of_fixes_offset exceptionRateNNReal.2.1 hGammaMem (limit_fixes_of_congruence hp.out h3 hTagLimit (hRat2 D C _ _ _ mk t hTorsion17)))
  have hCommW : Commute w (toAdelicUnits p θ) := Units.ext (commute_of_fixes_offset exceptionRateNNReal.2.1 ⟨w.isUnit, hHomogRep⟩ (by
    have := padic_kernel_of_rational hp.out h3 (Φ := 1) (z := matrixCentralizer t) (a := w.1 - 1) fun M l => ⟨queryKey (W M).1 - 1, congruentMod_iff_entry_bounds.2 fun q => by
      rw [adelic_map_sub, adelic_map_one, sub_sub_sub_cancel_right]; exact congruentMod_iff_entry_bounds.1 (lw M l.1 l.2.2) q, by
      rw [one_mul, sub_mulVec, one_mulVec, sub_eq_zero]; exact (PrimeFiltrationFamily.int_cast_mulVec_rat _ _).symm.trans (congrArg matrixCentralizer (hw M l).1)⟩
    rwa [adelic_map_one, one_mul, sub_mulVec, one_mulVec, sub_eq_zero] at this))
  have hKProp := K.mem_gen_of_admissible (p := p) exceptionRateNNReal.1
  have fx : ∀ η, scaledOrbitSet e γ (toAdelicUnits p θ) η → ∀ z ∈ 𝔱, (w⁻¹ * η * w).1 *ᵥ alpha_coroot p z = alpha_coroot p z := fun η a z m =>
    (mulVec_mulVec _ _ _).symm.trans ((tg _ a.1).1.1 ⟨congrArg Units.val a.2.1, congrArg Units.val a.2.2⟩ z m)
  have hWMem : w.1 ∈ LinearGroup D p := by simpa only [← coe_units_inv, inv_inv] using (K.gen_mul_inv_and_inv_mem h3 wK.1).2
  have dt := fun s : (SquareMatrix D.n ℚ)ˣ => ((isUnit_iff_isUnit_det _).1 s.isUnit).ne_zero
  refine And.symm ⟨⟨hx, fun z m => by_contra fun k => ?_, hw, trivial⟩, mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _),
    fun N₁ g lv hg gt dg hCommute25 => (card_lattice_classes_le_power approximate_nilpotent_ad_exp hModelBound7 h3 (θ := toAdelicUnits p θ) left_independent_input_proof hWMem hPairs2 bs ⟨hKProp, ?_, hCommGamma⟩
    (denominator_bound_of_rat (denominatorBound_of_heightData exceptionRateNNReal.1)) hTagLimit (fun M l => lw M l.1 l.2.2) _ (fun s a b => ⟨⟨(aut D x₀ hBase60.1.1 _ a.1 (dt s) (translate_eq_self_of_fixes_span hBase60.1.2.2 b)).2.1,
      fun s' a' b' => let ⟨_, m, k⟩ := reduction_from_matrix_bound D 𝔱 x₀ s hBase60 ⟨a, dt s, b⟩
        Units.ext (commute_of_fixes_offset k ⟨(toAdelicUnits p s').isUnit, isHom_intMatrixToReal (diagonalRatCastHom p) a'.1⟩ ((adelic_map_mulVec _ _).trans (congrArg _ (b' _ m))))⟩, fun η c => ?_⟩) lv hg (commute_of_fixes_offset exceptionRateNNReal.2.1
      ⟨(Lower2.scaleParameter dg).map (diagonalRatCastHom p).mapMatrix, isHom_intMatrixToReal (diagonalRatCastHom p) hg.1⟩ (by rw [adelic_map_mulVec, gt])) dg hCommute25).trans
    (Nat.cast_le.2 (Nat.pow_le_pow_right (mul_pos exceptionRateNNReal.1.1 hp.out.pos) hc))⟩
  · obtain ⟨φ, a, b⟩ := V.exists_dual_map_eq_bot_of_notMem k inferInstance
    have := (Submodule.span_le (p := LinearMap.ker (auxWidth p (LinearMap.toMatrix' (φ.smulRight z)) * w⁻¹.1).mulVecLin)).2 (by
      rintro _ ⟨v, mv, rfl⟩
      refine padic_kernel_of_rational hp.out h3 fun M l => ⟨queryKey (W M)⁻¹.1, congruentMod_iff_entry_bounds.2 fun q => K.entry_bound_inv_sub (congruentMod_iff_entry_bounds.1 (lw M l.1 l.2.2) q) (norm_nonneg _)
        (toAdelicUnits p (segmentProfile (Int.castRingHom ℚ) (W M))).inv_mul w.mul_inv (int_matrix_entries_norm_le_one _) (denominator_one_iff_local_bounds.1 hPairs2 q).2, ?_⟩
      have i : ∀ v, queryKey (W M)⁻¹.1 *ᵥ queryKey (W M).1 *ᵥ v = v := fun v => by
        rw [mulVec_mulVec, ← castIntMatrix_mul, Units.inv_mul, K.castIntMatrix_one, one_mulVec]
      obtain ⟨v', e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective ((queryKey (W M).1).mulVecLin.restrict (hw M l).2) from
        fun _ _ e => Subtype.ext ((i _).symm.trans ((congrArg (_ *ᵥ ·.1) e).trans (i _)))) ⟨v, mv⟩
      rw [← mulVec_mulVec, ← show queryKey (W M).1 *ᵥ v'.1 = v from congrArg Subtype.val e, i, LinearMap.toMatrix'_mulVec,
        LinearMap.smulRight_apply, show φ v' = 0 from b.le ⟨_, v'.2, rfl⟩, zero_smul]) (tV z m)
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, Units.inv_mul_cancel_right, adelic_map_mulVec, LinearMap.toMatrix'_mulVec] at this
    exact smul_ne_zero a (fun e : z = 0 => k (e ▸ V.zero_mem)) (adelic_vec_injective (this.trans (funext fun _ => funext fun _ => Rat.cast_zero.symm)))
  · obtain ⟨a1, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
    exact (((r2 _ _).2 (r1 P ok).1).2.1 ⟨P.y, P.a * auxWidth p θ, P.E * normProduct.ratMatrixToComplex θ⁻¹.1⟩ (.inr ⟨N, cN, θ, exceptionRateNNReal.1, (theta_fixes_kernel_vector exceptionRateNNReal hTorsion17).symm,
      by rw [a1, one_mul, mul_one], by rw [Matrix.mul_assoc, ← rat_cast_int_matrix_mulVec, θ.inv_mul, rat_cast_single_one, Matrix.mul_one]⟩)).eventual_base_mem _
  obtain ⟨t₀, m, k⟩ := reduction_from_matrix_bound D 𝔱 x₀ s hBase60 ⟨a, ((isUnit_iff_isUnit_det _).1 s.isUnit).ne_zero, b⟩
  refine Units.ext (commute_of_fixes_offset k ⟨Units.isUnit _, ((hHomogRep.inv2 w.mul_inv).mul (inner_frame_apply_eq_matrix_sum _ (c.elim (· ▸ hKProp) (ga ·.1))).1.2).mul hHomogRep⟩
    (c.elim (fun c => ?_) (fx _ · _ m)))
  have := fx (toAdelicUnits p θ ^ finiteness_branch_of_auxiliary_results) ⟨(inner_frame_apply_eq_matrix_sum _ hKProp).2, hCommGamma.symm.pow_left _, .pow_self _ _⟩ _ m
  rw [(hCommW.pow_right _).inv_mul_cancel, ← map_pow] at this
  rw [c, hCommW.inv_mul_cancel]
  exact (adelic_map_mulVec _ _).trans (congrArg _ ((pow_one θ.1 ▸ (exceptionRateNNReal.2.2 1 one_pos).2 _).2 (((exceptionRateNNReal.2.2 _ one_le_Co).2 _).1 (adelic_vec_injective ((adelic_map_mulVec _ _).symm.trans this)))))

end PureShimura2.LatticeModel.Reduction16
