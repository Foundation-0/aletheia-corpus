/- Reading edition
Provides group conjugation identities for commuting elements, compares components of
adelic matrices with equal local evaluations, and sets up data for counting commuting
elements with bounded denominators.
-/

import P.PureShimura.L.LieTensorBlockAndAdelicIntegrality

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.Reduction16
open Matrix Datum2
open L (harm)
open Transfer4 (logT queryKey Lower2)
theorem conj_identity_of_commute {G : Type} [Group G] {t x : G} (c : Commute x t) (g A B : G) :
    B * (((t * g)⁻¹ * (A * B))⁻¹ * (g⁻¹ * x * g) * ((t * g)⁻¹ * (A * B))) * B⁻¹ = A⁻¹ * x * A := by
  conv_rhs => rw [← c.symm.mul_inv_cancel]
  group
theorem conj_mul_of_commute {G : Type} [Group G] {t x : G} (c : Commute x t) (g s y : G) :
    g⁻¹ * (s * x) * g * (g⁻¹ * (t * y) * g) = g⁻¹ * (s * t * (x * y)) * g := by
  rw [mul_assoc s t, ← mul_assoc t, ← c.eq]; group
theorem encard_le_of_injective_rel {ι β : Type} {A : Set ι} {S : Set β} (R : ι → β → Prop) (h : ∀ i ∈ A, ∃ η ∈ S, R i η)
    (u : ∀ i ∈ A, ∀ j ∈ A, ∀ η, R i η → R j η → i = j) : A.encard ≤ S.encard := by
  choose f a b using h
  exact Function.Embedding.encard_le ⟨fun i => ⟨f i i.2, a _ _⟩, fun i j e => Subtype.ext (u _ i.2 _ j.2 _ (b _ _)
    ((show f i i.2 = f j j.2 from congrArg Subtype.val e) ▸ b j j.2))⟩
variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [hp : Fact p.Prime] (e : Environment D C p)
def scaledOrbitSet (γ θ η : U D.n p) : Prop := η.1 ∈ e.hImageMem4 ∧ Commute η γ ∧ Commute η θ
structure CommutingPairData (P : CoordinateFamily e) (γ θ g : U D.n p) (N N₁ : ℕ) : Prop where
  bs : ∃ b, ExpansionTermIndex P b γ.1
  exceptionRateNNReal : θ.1 ∈ LinearGroup D p ∧ IntegralChangeOfBasis P (P.rightMulA θ.1) ∧ Commute γ θ
  hg : harm D.L g.1 ∧ LevelBounded N₁ g ∧ (∀ q, densityProperty q 1 (g⁻¹ * γ * g).1) ∧ LevelBounded N (g⁻¹ * θ * g)
def natSmulCancels (c : ℕ) : Prop := ∀ P γ θ g N N₁ (T : Subgroup (U D.n p)), CommutingPairData e P γ θ g N N₁ →
  (∀ t ∈ T, harm D.L t.1 ∧ LevelBounded N₁ t ∧ ∀ η, η = θ ∨ scaledOrbitSet e γ θ η → Commute η t) → ∀ (ι : Type) (s : Finset ι) (t : ι → U D.n p),
    (∀ i ∈ s, t i ∈ T) → (N * p) ^ c < s.card → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ LevelBounded 1 (g⁻¹ * ((t i)⁻¹ * t j) * g)
theorem integral_of_mem_level_three {k : U D.n p} (h : k.1 ∈ levelCongruenceSet D p 3) : LevelBounded 1 k := denominator_one_iff_local_bounds.2 fun q => coe_units_inv k ▸ entry_bound_one_of_mem_levelSet h q
omit hp in
theorem natSmulCancels_of_components (grp : compatibleLevelsExist) (red : AdaptedPolynomialBasis) (rat : RationalImageAndCanonicalHeightBound) (mem_ideal_of_weightedHomogeneous : UniformPigeonholeCollision) (bounded_index_of_group_inputs : BoundedStabilizerCard) (gen : FiniteRationalRepresentatives) : forAllLargePrimeData fun e c => natSmulCancels e c := fun D C g₀ hBaseCond => by
  obtain ⟨N₀, 𝒮, n0, gen⟩ := gen D
  obtain ⟨c1, -, grp⟩ := grp D C g₀ hBaseCond
  obtain ⟨c2, -, red⟩ := red D C g₀ hBaseCond
  obtain ⟨ratBound, -, rat⟩ := rat D C g₀ hBaseCond
  obtain ⟨translateBound, -, mem_ideal_of_weightedHomogeneous⟩ := mem_ideal_of_weightedHomogeneous (N₀ * 1 * N₀) D C g₀ hBaseCond
  obtain ⟨auxBound, -, bounded_index_of_group_inputs⟩ := bounded_index_of_group_inputs D C g₀ hBaseCond
  refine ⟨c1 + c2 + ratBound + 2 * translateBound + auxBound + 𝒮.card + 3 * N₀ ^ 4 + 3 * N₀ ^ 2 + 3, by omega,
    fun p hp e eg hc P γ θ g N N₁ T ⟨⟨b, bs⟩, exceptionRateNNReal, hg⟩ hT ι s t ht l => by_contra fun no => ?_⟩
  classical
  replace no : ∀ i ∈ s, ∀ j ∈ s, LevelBounded 1 (g⁻¹ * ((t i)⁻¹ * t j) * g) → i = j := fun i a j b c => by_contra fun d => no ⟨i, a, j, b, d, c⟩
  obtain ⟨gp, ga, -⟩ := grp p e eg (by omega)
  obtain ⟨g1, gi⟩ := gp _ (.inl (.inr rfl))
  have r2 := fun P Q => ((red p e eg (by omega)).2.1 P Q).2
  have hGroupCond := conj_denominator_one_of_bounded hp.out hg.2.1 (integral_of_mem_level_three bs.2.2.2.1) hg.2.2.1
  have hGammaRelation : scaledOrbitSet e γ θ γ := ⟨mem_good_of_mem_levelSet bs.2.2.2.1, .refl _, exceptionRateNNReal.2.2⟩
  let S : Submonoid (U D.n p) :=
    { carrier := {η | scaledOrbitSet e γ θ η ∧ IntegralChangeOfBasis P (P.rightMulA η.1) ∧ ∃ t ∈ T, LevelBounded 1 (g⁻¹ * (t * η) * g)}
      mul_mem' := fun ⟨a, b, t, c, d⟩ ⟨a', b', t', c', d'⟩ => ⟨⟨(gi _ a.1).2.2 _ a'.1, a.2.1.mul_left a'.2.1, a.2.2.mul_left a'.2.2⟩,
        (r2 _ _ b').2.1 _ (.inl (mulRight_mulRight (P := P) _ _ ▸ (r2 _ _ b).2.2 _ (ga a'.1))), _, T.mul_mem c c',
        (d.mul d').of_dist_le2 (conj_mul_of_commute ((hT _ c').2.2 _ (.inr a)) _ _ _)⟩
      one_mem' := ⟨⟨g1, .one_left _, .one_left _⟩, (mulRight_one (P := P)).symm ▸ (r2 _ _ exceptionRateNNReal.2.1).2.1 _ (.inl (r2 _ _ exceptionRateNNReal.2.1).1), 1, T.one_mem,
        (hGroupCond.pow 0).of_dist_le2 (by group)⟩ }
  have hS := bounded_index_of_group_inputs p e eg (by omega) P b γ (S.map (Units.coeHom _)) (N₁ * (N₁ * 1 * N₁)) bs (by
    rintro _ ⟨η, ⟨a, b, t, c, d⟩, rfl⟩
    exact ⟨a.1, b, congrArg Units.val a.2.1, ((hT t c).2.1.inv2.mul ((hg.2.1.mul d).mul hg.2.1.inv2)).of_dist_le2 (y := η) (by group)⟩)
  rw [Submonoid.coe_map, Units.coeHom_injective.encard_image, ← Nat.cast_pow] at hS
  have : ∀ i ∈ s, ∃ B ∈ 𝒮, ∃ A : U D.n p, A.1 ∈ LinearGroup D p ∧ ∀ B' : (SquareMatrix D.n ℚ)ˣ, B'.1 = B → LevelBounded 1 ((t i * g)⁻¹ * (A * toAdelicUnits p B')) := fun i m => by
    obtain ⟨B, a, d, α, k, h⟩ := gen p _ (t i * g).1 hp.out ⟨Units.isUnit _, (hT _ (ht i m)).1.mul hg.1⟩ ((hT _ (ht i m)).2.1.mul hg.2.1)
    refine ⟨B, a, ⟨_, _, K.padic_mul_inv_of_admissible k, K.padic_inv_mul_of_admissible k⟩, K.mem_gen_of_admissible k, ?_⟩
    rintro B rfl
    rwa [← coe_units_inv, adelic_map_mul] at h
  choose! f f1 A a1 a2 using this
  have := PureShimura2.Reduction16.card_le_of_bounded_degree_relation s (fun i j => ∃ η ∈ S, LevelBounded 1 (g⁻¹ * ((t i)⁻¹ * η * t j) * g))
    (B := 𝒮.card * (3 * N₀ ^ 2 * (N₀ * N * N₀) * p) ^ translateBound) (fun s' hSubset l => ?_) fun j _ =>
    ⟨(encard_le_of_injective_rel _ (fun i m => m.2) fun i a i' b η c d => no i a.1 i' b.1 ((c.mul d.inv2).of_dist_le2 (by group))).trans hS,
      (encard_le_of_injective_rel _ (fun i m => m.2) fun i a i' b η c d => no i a.1 i' b.1 ((c.inv2.mul d).of_dist_le2 (by group))).trans hS⟩
  · have x1 : p ≤ N * p := Nat.le_mul_of_pos_left _ hg.2.2.2.1
    have scaled_C_zero_add_beta_le_C_zero_aux : 3 * N₀ ^ 2 * (N₀ * N * N₀) * p ≤ N * p * (N * p) := by
      rw [show 3 * N₀ ^ 2 * (N₀ * N * N₀) * p = 3 * N₀ ^ 4 * (N * p) by ring]; exact Nat.mul_le_mul_right _ (by omega)
    have hFactorBound8 : 2 * p ^ auxBound + 1 ≤ N * p * (N * p) ^ auxBound := (show _ ≤ 3 * p ^ auxBound by have := pow_pos hp.out.pos auxBound; omega).trans
      (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left x1 _))
    refine l.not_ge (this.trans ((Nat.mul_le_mul (Nat.mul_le_mul (show _ ≤ N * p by omega) (Nat.pow_le_pow_left scaled_C_zero_add_beta_le_C_zero_aux _)) hFactorBound8).trans ?_))
    generalize N * p = X at *
    exact (show _ = X ^ (2 * translateBound + auxBound + 2) by ring).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨B, m, l⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (fun i m => f1 i (hSubset m)) l
  obtain ⟨B, rfl⟩ := Lower2.scaleParameter (n0 B m)
  have hFilteredCond := denominator_bound_of_rat (p := p) (n0 _ m)
  have k := fun i (m : i ∈ s'.filter (f · = B.1)) => a2 i (hSubset (Finset.mem_filter.1 m).1) B (Finset.mem_filter.1 m).2.symm
  have hFilteredHt := fun i (m : i ∈ s'.filter (f · = B.1)) => ht i (hSubset (Finset.mem_filter.1 m).1)
  have key : ∀ i ∈ s'.filter (f · = B.1), ∀ x M, Commute x (t i) → LevelBounded M (g⁻¹ * x * g) → hasDenominatorBound (N₀ * M * N₀) ((A i).1⁻¹ * x.1 * (A i).1) :=
    fun i m x M c d => coe_units_inv (A i) ▸ ((hFilteredCond.mul (((k i m).inv2.mul d).mul (k i m))).mul hFilteredCond.inv2).of_dist_le2 (conj_identity_of_commute c _ _ _)
  obtain ⟨i, hiMem, j, hjMem7, ne, κ, hKappa, h⟩ := mem_ideal_of_weightedHomogeneous p e eg (by omega) _ _ γ θ ι _ (fun _ => P) (fun i => (A i).1)
    ⟨mul_pos three_pos (pow_pos hFilteredCond.1 2), dvd_mul_right _ _, (Nat.coprime_of_lt_prime (mul_pos three_pos (pow_pos hFilteredCond.1 2)).ne' (by omega) hp.out).symm⟩
    l exceptionRateNNReal.1 fun i m => ⟨(rat p e eg (by omega) P b γ bs).1, exceptionRateNNReal.2.1, a1 i (hSubset (Finset.mem_filter.1 m).1), fun n =>
      key i m (γ ^ n) 1 (((hT _ (hFilteredHt i m)).2.2 _ (.inr hGammaRelation)).pow_left n) ((hGroupCond.pow n).of_dist_le2 (pow7 _ _ _)),
      key i m θ N ((hT _ (hFilteredHt i m)).2.2 _ (.inl rfl)) hg.2.2.2⟩
  obtain ⟨⟨κ, rfl⟩, hKappaSpec4, -⟩ := (gp _ (.inr ⟨_, rfl⟩)).2 κ hKappa
  simp only [← coe_units_inv, ← Units.val_mul, Units.val_inj] at h hKappaSpec4
  have c : ∀ x : U D.n p, x.1 ∈ levelCongruenceSet D p (3 * N₀ ^ 2) → ∀ q, densityProperty q 1 ((toAdelicUnits p B)⁻¹ * x * toAdelicUnits p B).1 := fun x m =>
    density_conj_of_levelBounded hFilteredCond (congruentMod_iff_entry_bounds.2 fun q => (congruentMod_iff_entry_bounds.1 m.2.1 q).mono (norm_natCast_le_of_dvd q (dvd_mul_left _ _)))
  have d : LevelBounded 1 (g⁻¹ * ((t i)⁻¹ * (A i * κ * (A j)⁻¹) * t j) * g) := (((k i hiMem).mul (denominator_one_iff_local_bounds.2 fun q => ⟨c κ hKappa q,
    (by group : (toAdelicUnits p B)⁻¹ * κ⁻¹ * toAdelicUnits p B = ((toAdelicUnits p B)⁻¹ * κ * toAdelicUnits p B)⁻¹) ▸ c _ hKappaSpec4 q⟩)).mul (k j hjMem7).inv2).of_dist_le2 (by group)
  have z : scaledOrbitSet e γ θ _ := ⟨h.1, h.2.1, h.2.2.1⟩
  exact ⟨i, (Finset.mem_filter.1 hiMem).1, j, (Finset.mem_filter.1 hjMem7).1, ne, _, ⟨z, (r2 _ _ h.2.2.2).1, _,
    T.mul_mem (T.inv_mem (hFilteredHt i hiMem)) (hFilteredHt j hjMem7), d.of_dist_le2 (by rw [mul_assoc (t i)⁻¹, ((hT _ (hFilteredHt j hjMem7)).2.2 _ (.inr z)).eq, mul_assoc (t i)⁻¹])⟩, d⟩

omit hp
variable {n : ℕ} {x y : U n p} {q : PrimesAwayFromP p}
def ev (q : PrimesAwayFromP p) : U n p →* (SquareMatrix n ℚ_[q.1.1])ˣ := segmentProfile (Pi.evalRingHom (fun q : PrimesAwayFromP p => ℚ_[q.1.1]) q)
theorem entry_eq_of_ev_eq (h : ev q x = ev q y) (i j) : x.1 i j q = y.1 i j q := congrArg (·.1 i j) h
theorem scaled_bound_of_ev_eq {N : ℕ} (h : ev q x = ev q y) (c : densityProperty q 1 ((N : HasBoundedProjectiveCoords p) • x.1)) : densityProperty q 1 ((N : HasBoundedProjectiveCoords p) • y.1) := fun i j =>
  (congrArg (‖(N : ℚ_[q.1.1]) * ·‖) (entry_eq_of_ev_eq h i j)).symm.trans_le (c i j)
theorem ext_of_forall {κ κ' : Type} {a b : Matrix κ κ' (HasBoundedProjectiveCoords p)} (h : ∀ q, a.map (Pi.evalRingHom (fun q : PrimesAwayFromP p => ℚ_[q.1.1]) q) =
    b.map (Pi.evalRingHom (fun q : PrimesAwayFromP p => ℚ_[q.1.1]) q)) : a = b := Matrix.ext fun i j => funext fun q => congrFun₂ (h q) i j
theorem exists_pow_eval_lower_bound (f : ∀ q : PrimesAwayFromP p, (SquareMatrix n ℚ_[q.1.1])ˣ) : ∃ t : U n p, ∀ q, ev q t = f q :=
  have : (of fun i j q => (f q).1 i j : SquareMatrix n (HasBoundedProjectiveCoords p)) * (of fun i j q => (f q)⁻¹.1 i j : SquareMatrix n (HasBoundedProjectiveCoords p)) = 1 := ext_of_forall fun q =>
    Matrix.map_mul.trans ((f q).mul_inv.trans (Matrix.map_one _ (map_zero _) (map_one _)).symm)
  ⟨⟨_, _, this, mul_eq_one_comm.1 this⟩, fun _ => Units.ext rfl⟩
theorem of_forall_eval {Λ : LieLattice2 n} (h : ∀ q, harm Λ (ev q x).1) : harm Λ x.1 := R.isHom_iff_structureMatrix.2 (ext_of_forall fun q => by
  rw [Matrix.map_mul, Matrix.map_mul]; exact R.isHom_iff_structureMatrix.1 (h q))
theorem scaled_bound_of_integral_multiple {N F : ℕ} {s : SquareMatrix n ℚ} (a : ¬ q.1.1 ∣ F) (h : ∃ A, queryKey A = (N : ℚ) • (F : ℚ) • s) : densityProperty q 1 ((N : HasBoundedProjectiveCoords p) • auxWidth p s) := by
  have := scaled_bound_of_int_multiple (q := q) h
  rwa [complexify_natCast_smul, smul_comm, ← mul_one (1 : ℝ), ← congrArg (· * 1) (Padic.norm_natCast_eq_one_iff.2 ((q.1.2.coprime_iff_not_dvd).2 a)),
    natSmul_iff (Nat.pos_of_ne_zero fun e : F = 0 => a (e ▸ dvd_zero _))] at this
include hp
variable {e} {P : CoordinateFamily e} {γ θ g w : U D.n p} {c N N₁ : ℕ} (h : natSmulCancels e c) (hw : harm D.L w.1) (hPairs2 : LevelBounded 1 w)
include h hw hPairs2
theorem conj_congruence_of_pair (d : CommutingPairData e P γ θ g N N₁) (𝒪 : Submonoid (SquareMatrix D.n ℚ)) (b : ∀ o ∈ 𝒪, ∃ A, queryKey A = (N₁ : ℚ) • o) {ι : Type} (s : Finset ι)
    (x : ι → (SquareMatrix D.n ℚ)ˣ) (F : ι → ℕ) (hx : ∀ i ∈ s, harm D.L (x i).1 ∧ (∀ η, η = θ ∨ scaledOrbitSet e γ θ η → Commute (w⁻¹ * η * w) (toAdelicUnits p (x i))) ∧
      (F i : ℚ) • (x i).1 ∈ 𝒪 ∧ (F i : ℚ) • (x i)⁻¹.1 ∈ 𝒪) (l : (N * p) ^ c < s.card) : ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧
      ∀ q : PrimesAwayFromP p, ¬ q.1.1 ∣ F i * F j → densityProperty q 1 (g⁻¹ * (w * toAdelicUnits p ((x i)⁻¹ * x j) * w⁻¹) * g).1 ∧
        densityProperty q 1 (g⁻¹ * (w * toAdelicUnits p ((x j)⁻¹ * x i) * w⁻¹) * g).1 := by
  classical
  let φ := (MulAut.conj w).toMonoidHom.comp (toAdelicUnits p)
  let T : PrimesAwayFromP p → Subgroup (SquareMatrix D.n ℚ)ˣ := fun q =>
    { carrier := {s | harm D.L s.1 ∧ (∀ η, η = θ ∨ scaledOrbitSet e γ θ η → Commute (w⁻¹ * η * w) (toAdelicUnits p s)) ∧
        ∃ F : ℕ, ¬ q.1.1 ∣ F ∧ (F : ℚ) • s.1 ∈ 𝒪 ∧ (F : ℚ) • s⁻¹.1 ∈ 𝒪}
      mul_mem' := fun ⟨a, b, F, c, d⟩ ⟨a', b', F', c', d'⟩ => ⟨a.mul a', fun η m => map_mul (toAdelicUnits p) _ _ ▸ (b η m).mul_right (b' η m),
        F * F', q.1.2.not_dvd_mul c c', by rw [Nat.cast_mul, Units.val_mul, ← smul_mul_smul_comm]; exact mul_mem d.1 d'.1, by
          rw [_root_.mul_inv_rev, mul_comm F, Nat.cast_mul, Units.val_mul, ← smul_mul_smul_comm]; exact mul_mem d'.2 d.2⟩
      one_mem' := ⟨fun _ => by simp, fun η m => map_one (toAdelicUnits p) ▸ .one_right _, 1, q.1.2.not_dvd_one, by simp [one_mem]⟩
      inv_mem' := fun ⟨a, b, F, c, d⟩ => ⟨a.inv2 (Units.mul_inv _), fun η m => map_inv (toAdelicUnits p) _ ▸ (b η m).inv_right, F, c, d.symm⟩ }
  choose t ht using fun i => exists_pow_eval_lower_bound fun q : PrimesAwayFromP p => ev q (φ (if q.1.1 ∣ F i then 1 else x i))
  have k : ∀ q, ∀ s ∈ T q, ∀ t, ev q (φ s) = ev q t → densityProperty q 1 ((N₁ : HasBoundedProjectiveCoords p) • t.1) := fun q s ⟨_, _, F, a, o, _⟩ t e => scaled_bound_of_ev_eq e (by
    have := ((denominator_one_iff_local_bounds.1 hPairs2 q).1.densityOne_mul (scaled_bound_of_integral_multiple a (b _ o))).densityOne_mul (denominator_one_iff_local_bounds.1 hPairs2 q).2
    rwa [mul_smul_comm, smul_mul_assoc] at this)
  obtain ⟨i, hiMem, j, hjMem7, ne, r⟩ := h P γ θ g N N₁ (⨅ q, ((T q).map ((ev q).comp φ)).comap (ev q)) d (fun t m => by
    choose s m e using Subgroup.mem_iInf.1 m
    refine ⟨of_forall_eval fun q => e q ▸ isHom_intMatrixToReal _ ((hw.mul (isHom_intMatrixToReal _ (m q).1)).mul (hw.inv2 w.mul_inv)), levelBounded_iff.2 ⟨d.hg.2.1.1, fun q => ⟨k q _ (m q) _ (e q),
      k q _ ((T q).inv_mem (m q)) _ (by rw [map_inv, map_inv, map_inv]; exact congrArg _ (e q))⟩⟩, fun η a => Units.ext (ext_of_forall fun q =>
        congrArg Units.val (show ev q _ = ev q _ from ?_))⟩
    have := (((m q).2.1 η a).map (MulAut.conj w)).map (ev q)
    rw [show MulAut.conj w (w⁻¹ * η * w) = η by rw [MulAut.conj_apply]; group] at this
    rw [map_mul, map_mul, ← e q]
    exact this) ι s t (fun i m => Subgroup.mem_iInf.2 fun q => ⟨_, by
      split_ifs with a; exacts [one_mem _, ⟨(hx i m).1, (hx i m).2.1, _, a, (hx i m).2.2⟩], (ht i q).symm⟩) l
  refine ⟨i, hiMem, j, hjMem7, ne, fun q a => ?_⟩
  have a1 := ht i q
  have a2 := ht j q
  rw [if_neg fun b => a (b.mul_right _)] at a1
  rw [if_neg fun b => a (b.mul_left _)] at a2
  have : ∀ i j, ev q (t i) = ev q (φ (x i)) → ev q (t j) = ev q (φ (x j)) → LevelBounded 1 (g⁻¹ * ((t i)⁻¹ * t j) * g) →
      densityProperty q 1 (g⁻¹ * φ ((x i)⁻¹ * x j) * g).1 := fun i j a b r u v =>
    entry_eq_of_ev_eq (show ev q (g⁻¹ * ((t i)⁻¹ * t j) * g) = ev q (g⁻¹ * φ ((x i)⁻¹ * x j) * g) by simp only [map_mul, map_inv, a, b]) u v ▸
      (denominator_one_iff_local_bounds.1 r q).1 u v
  exact ⟨this i j a1 a2 r, this j i a2 a1 (r.inv2.of_dist_le2 (by group))⟩
theorem relfinrank_bounds_of_orbit_card {b u} {W : ℕ → IntGL D.n} (bs : ExpansionTermIndex P b γ.1) (exceptionRateNNReal : θ.1 ∈ LinearGroup D p ∧ IntegralChangeOfBasis P (P.rightMulA θ.1) ∧ Commute γ θ) (hPairs3 : LevelBounded N θ) (hTagLimit : HasTaggedMatrixLimit u γ.1)
    (lw : ∀ M, logT p M → congruentModAwayFromP M (auxWidth p (queryKey (W M).1)) w.1) (Q : SquareMatrix D.n ℚ → Prop) (hQ : ∀ s : (SquareMatrix D.n ℚ)ˣ, D.Hom D s.1 → Q s.1 →
      ∀ η, η = θ ∨ scaledOrbitSet e γ θ η → Commute (w⁻¹ * η * w) (toAdelicUnits p s)) {g : SquareMatrix D.n ℚ} (lv : logT p N₁) (hg : D.Hom D g)
    (cg : auxWidth p g * θ.1 = θ.1 * auxWidth p g) (dg : Lower2 N₁ g) (hCommute25 : ∃ A, queryKey (u (N₁ ^ 2)) * g = g * queryKey A) :
    Set.encard {Λ : Set (SquareMatrix D.n ℚ) | ∃ (s : SquareMatrix D.n ℚ) (d : ℕ), D.Hom D s ∧ Q s ∧ d.Coprime N₁ ∧ Lower2 d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : SquareMatrix D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = s * queryKey (W (N₁ ^ 2))⁻¹.1 * g * queryKey A}} ≤ ((N * p) ^ c : ℕ) := by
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
      Λ = {B | ∃ (d' : ℕ) (A : SquareMatrix D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = x.1 * V⁻¹.1 * g * queryKey A} := fun Λ m => by
    obtain ⟨x, d, k⟩ := hs m
    obtain ⟨x, rfl⟩ := Lower2.scaleParameter k.2.2.2.1
    exact ⟨x, d, k⟩
  choose! x F x1 scaled_C_zero_add_beta_le_C_zero_aux hFactorBound8 hUnitData n_pos using this
  obtain ⟨i, hiMem, j, hjMem7, ne, r⟩ := conj_congruence_of_pair h hw hPairs2 (g := toAdelicUnits p g) ⟨⟨b, bs⟩, exceptionRateNNReal, isHom_intMatrixToReal _ hg.1, hDgCond, fun q => conj_bound_of_close hDgCond
    (congruentMod_iff_entry_bounds.1 (hTagLimit _ hNSqAdmissible.1 hNSqAdmissible.2.2) q).symm (local_bound_of_eq ((mul_assoc _ _ _).trans ((congrArg (_ * ·) ((adelic_map_mul _ _).symm.trans
      ((congrArg _ hCommute25).trans (adelic_map_mul _ _)))).trans ((toAdelicUnits p g).inv_mul_cancel_left _))) (int_matrix_entries_norm_le_one A)), hPairs3.of_dist_le2 (by rw [mul_assoc, ← show toAdelicUnits p g * θ = θ * toAdelicUnits p g from Units.ext cg, inv_mul_cancel_left])⟩
    (MonoidHom.mrange (Int.castRingHom ℚ).mapMatrix) (by rintro _ ⟨A, rfl⟩; exact ⟨_, castIntMatrix_natCast_smul N₁ A⟩) s x F (fun i m =>
      let ⟨_, _, A, B, a, b⟩ := hUnitData i m; ⟨(x1 i m).1, hQ _ (x1 i m) (scaled_C_zero_add_beta_le_C_zero_aux i m), ⟨A, a⟩, B, coe_units_inv (x i) ▸ b⟩) l
  replace r := fun (q : PrimesAwayFromP p) (m : q.1.1 ∣ N₁) => r q fun k => q.1.2.not_dvd_one (((hFactorBound8 i hiMem).mul_left (hFactorBound8 j hjMem7)).gcd_eq_one ▸ Nat.dvd_gcd k m)
  exact ne ((n_pos i hiMem).trans ((Set.ext fun B => ⟨sub _ _ (fun q m => (r q m).2) B, sub _ _ (fun q m => (r q m).1) B⟩).trans (n_pos j hjMem7).symm))

end PureShimura2.LatticeModel.Reduction16
