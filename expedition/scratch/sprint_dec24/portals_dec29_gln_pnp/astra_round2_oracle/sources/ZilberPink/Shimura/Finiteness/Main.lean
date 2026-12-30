import ZilberPink.Shimura.Finiteness.GroupAction
import ZilberPink.Shimura.Structure.Statements

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink
open Matrix Complex MvPolynomial
open SiegelZilberPink (Par Lev RkLe ent ex)
namespace SubvarietyGenericStructure
open ShimuraZilberPink.L
variable {n : ℕ} {D : LieLatticeDatum} {U : RationalSubspace₃ D.n} {x y : CoordVector D.n ℝ}

theorem fin_box {ι κ : Type} [Finite ι] [Finite κ] (B : ℝ) : {v : ι → κ → ℤ | ∀ i j, |(v i j : ℝ)| ≤ B}.Finite :=
  (Set.Finite.pi' fun _ : ι => Set.Finite.pi' fun _ : κ => Set.finite_Icc (-⌈B⌉) ⌈B⌉).subset fun v h i j =>
    abs_le.1 (by exact_mod_cast (h i j).trans (Int.le_ceil B))
theorem all_of_int {W : RationalSubspace₃ n} (h : ∀ a, cz a ∈ W) (a : CoordVector n ℚ) : a ∈ W := by
  rw [pi_eq_sum_univ' a]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  convert h (Pi.single i 1) using 1
  funext j; simp [cz, Pi.single_apply]
theorem find (ls : BoundedIntegralMatrixOfReduced) : F.FiniteBoundedDenominatorSubspaces := by
  intro D P c N c0
  obtain ⟨C, hC⟩ := ls D P c c0
  refine ((fin_box (C * N ^ 2)).image fun v : SquareMatrix₁₁ D.n ℤ =>
    LinearMap.range (v.map (Int.cast : ℤ → ℚ)).mulVecLin).subset ?_
  rintro U ⟨d, y, r, o⟩
  obtain ⟨v, b, h⟩ := hC U y N r o d
  have m : ∀ a, v.map (Int.cast : ℤ → ℚ) *ᵥ a ∈ U := all_of_int (W := U.comap (v.map (Int.cast : ℤ → ℚ)).mulVecLin)
    fun a => by rw [Submodule.mem_comap, mulVecLin_apply, ← intCast_mulVec₂]; exact (h a).1
  refine ⟨v, b, le_antisymm (by rintro _ ⟨a, rfl⟩; exact m a) fun a ha => ⟨(N : ℚ)⁻¹ • a, ?_⟩⟩
  have z := nondeg o (sub_mem (U.smul_mem (N : ℚ) ha) (m a)) fun w hw => by
    have := all_of_int (W := LinearMap.ker ((Matrix.toLinearMap₂' ℚ (killingFormMatrix D.L ℚ)).flip w ∘ₗ
      ((N : ℚ) • LinearMap.id - (v.map (Int.cast : ℤ → ℚ)).mulVecLin))) (fun a => by
        have := (h a).2 w hw
        rw [intCast_mulVec₂] at this
        exact (Matrix.toLinearMap₂'_apply' _ _ _).trans this) a
    exact (Matrix.toLinearMap₂'_apply' _ _ _).symm.trans this
  rw [map_smul, mulVecLin_apply, ← sub_eq_zero.1 z, inv_smul_smul₀ (Nat.cast_ne_zero.2 d.1.ne')]

theorem cauchy {Q : SquareMatrix₁₁ n ℝ} (h : Q.PosDef) (u v : CoordVector n ℝ) : (u ⬝ᵥ Q *ᵥ v) ^ 2 ≤ (u ⬝ᵥ Q *ᵥ u) * (v ⬝ᵥ Q *ᵥ v) := by
  have s : v ⬝ᵥ Q *ᵥ u = u ⬝ᵥ Q *ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, ← conjTranspose_eq_transpose_of_trivial, h.1.eq, dotProduct_comm]
  have := discrim_le_zero (a := u ⬝ᵥ Q *ᵥ u) (b := 2 * (u ⬝ᵥ Q *ᵥ v)) (c := v ⬝ᵥ Q *ᵥ v) fun t => by
    have := h.posSemidef.dotProduct_mulVec_nonneg (t • u + v)
    simp only [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, s] at this
    linarith
  rw [discrim] at this; linarith
theorem killingForm_sq_le_majorant_mul (h : x ∈ D.X) (u v : CoordVector D.n ℝ) :
    (u ⬝ᵥ killingFormMatrix D.L ℝ *ᵥ v) ^ 2 ≤ (u ⬝ᵥ D.maj x *ᵥ u) * (v ⬝ᵥ D.maj x *ᵥ v) := by
  have := cauchy (maj_posDef_of_mem_X h) u (tht D.L x *ᵥ v)
  rwa [maj_eq_neg_killingForm_involution u (_ *ᵥ v), maj_eq_neg_killingForm_involution (_ *ᵥ v), mulVec_mulVec v (tht D.L x), involution_mul_involution_eq_one (mem_pts_of_mem_domain h).1, one_mulVec, neg_sq,
    killingMatrix_dotProduct_comm (_ *ᵥ v), ← maj_eq_neg_killingForm_involution v] at this
def zr (a : CoordVector n ℤ) : CoordVector n ℝ := cq (cz a)
theorem zr_mulVec_eq_gm_mulVec (γ : IntegralGL₃ n) (a : CoordVector n ℤ) : zr (γ.1 *ᵥ a) = gm ℝ γ *ᵥ zr a := by
  funext i; simp [zr, cq, cz, mulVec, dotProduct]
theorem basis_coords_bounded (s2 : SiegelZilberPink.S2) (P : IntegralGL₃ D.n) {c : ℝ} (c0 : 0 < c) {ν : ℝ} (n0 : 0 ≤ ν) : ∃ B : ℝ, ∀ x, D.Red P c x →
    ∀ (ι : Type) (b : ι → CoordVector D.n ℤ), (∀ l, zr (b l) ⬝ᵥ D.maj x *ᵥ zr (b l) ≤ ν) →
      (∀ l, tht D.L x *ᵥ zr (b l) ∈ Submodule.span ℝ (Set.range fun l => zr (b l))) →
        ∀ l j, |((P⁻¹.1 *ᵥ b l) j : ℝ)| ≤ B := by
  obtain ⟨C, hC⟩ := s2 (Fin D.n) c c0
  refine ⟨√(C * ν * ((ν + 1) / c)), ?_⟩
  rintro x ⟨hx, χ, w⟩ ι b hb st l j
  have e : gm ℝ P *ᵥ zr (P⁻¹.1 *ᵥ b l) = zr (b l) := by rw [zr_mulVec_eq_gm_mulVec, mulVec_mulVec, (gm_inv P).1, one_mulVec]
  have q : ∀ u v, u ⬝ᵥ ((gm ℝ P)ᵀ * D.maj x * gm ℝ P) *ᵥ v = (gm ℝ P *ᵥ u) ⬝ᵥ D.maj x *ᵥ gm ℝ P *ᵥ v := fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose]
  have := hC _ χ (zr (P⁻¹.1 *ᵥ b l)) ((ν + 1) / c) ν w (by positivity) (by rw [q, e]; exact hb l) (fun i hi => by
    have s1 : zr (Pi.single i 1 : CoordVector D.n ℤ) = Pi.single i 1 := by
      funext j; simp only [zr, cq, cz, Pi.single_apply]; split_ifs <;> simp
    refine ((one_mul _).symm.trans (single_dotProduct _ 1 i).symm).trans ?_
    rw [q, e, maj_eq_neg_killingForm_involution, neg_eq_zero]
    refine (Matrix.toLinearMap₂'_apply' _ _ _).symm.trans ((Submodule.span_le (p := LinearMap.ker
      (Matrix.toLinearMap₂' ℝ (killingFormMatrix D.L ℝ) (gm ℝ P *ᵥ Pi.single i 1)))).2 ?_ (st l))
    rintro _ ⟨m, rfl⟩
    refine (Matrix.toLinearMap₂'_apply' _ _ _).trans ?_
    have a := killingForm_sq_le_majorant_mul hx (gm ℝ P *ᵥ Pi.single i 1) (zr (b m))
    have a1 : c * ((gm ℝ P *ᵥ Pi.single i 1) ⬝ᵥ D.maj x *ᵥ gm ℝ P *ᵥ Pi.single i 1) ≤ χ i := by
      rw [← q]
      exact le_trans (mul_le_mul_of_nonneg_left (by simpa using le_abs_self _) c0.le) (w.2.2.1 i i)
    have a2 := (maj_posDef_of_mem_X hx).posSemidef.dotProduct_mulVec_nonneg (gm ℝ P *ᵥ Pi.single i 1)
    rw [star_trivial] at a2
    obtain ⟨z, hz⟩ : ∃ z : ℤ, (gm ℝ P *ᵥ Pi.single i 1) ⬝ᵥ killingFormMatrix D.L ℝ *ᵥ zr (b m) = z :=
      ⟨(P.1 *ᵥ Pi.single i 1) ⬝ᵥ killingFormMatrix D.L ℤ *ᵥ b m, by
        rw [← s1, ← zr_mulVec_eq_gm_mulVec]; simp [zr, cq, cz, killingFormMatrix, dotProduct, mulVec]⟩
    rw [hz] at a ⊢
    rw [div_mul_eq_mul_div, div_lt_one c0] at hi
    have a3 : (z : ℝ) ^ 2 < 1 := lt_of_mul_lt_mul_left (a := c) (by
      nlinarith [mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left (hb m) a2)) c0.le,
        mul_le_mul_of_nonneg_right a1 n0, w.2.1 i]) c0.le
    have a4 : z ^ 2 < 1 := by exact_mod_cast a3
    exact_mod_cast (by nlinarith : z = 0)) j
  exact Real.abs_le_sqrt (by simpa [zr, cq, cz] using this)
theorem exists_int_spanning_family (V : RationalSubspace₃ n) : ∃ (s : ℕ) (z : Fin s → CoordVector n ℤ), (∀ i, cz (z i) ∈ V) ∧
    rs V ≤ Submodule.span ℝ (Set.range fun i => zr (z i)) := by
  obtain ⟨s, t, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian V)
  choose d hd using fun i => IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) (t i)
  choose z hz using hd
  have e : ∀ i, cz (z i) = ((d i : ℤ) : ℚ) • t i := fun i => funext fun j => by simpa [cz] using hz i j
  refine ⟨s, z, fun i => e i ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), Submodule.span_le.2 ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 ha
  refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨fun i => (r i : ℝ) / ((d i : ℤ) : ℝ), funext fun j => ?_⟩
  simp only [zr, e, cq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ((d i : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero (d i))
  field_simp
theorem cen_ad {a z : CoordVector D.n ℝ} (ha : a ∈ rs U) (hz : z ∈ rs (D.cen U)) : ad D.L ℝ a *ᵥ z = 0 := by
  rw [ad_alt, neg_eq_zero]
  refine map_mem_of_mem_realSpan₂ (ad D.L ℝ z).mulVecLin ⊥ (fun b hb => ?_) ha
  rw [Submodule.mem_bot, mulVecLin_apply, ad_alt, neg_eq_zero]
  refine map_mem_of_mem_realSpan₂ (ad D.L ℝ (cq b)).mulVecLin ⊥ (fun w hw => ?_) hz
  have : ad D.L ℚ b *ᵥ w = 0 := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hw b) hb
  rw [Submodule.mem_bot, mulVecLin_apply, ad_ratCast, ← ratCast_mulVec, this]
  funext i; simp [cq]
theorem involution_mulVec_eq_on_cen (o : D.Nor (D.cen U) y) (h : x - y ∈ rs U) {z : CoordVector D.n ℝ} (hz : z ∈ rs (D.cen U)) :
    tht D.L x *ᵥ z = tht D.L y *ᵥ z := by
  have e : ∀ z ∈ rs (D.cen U), ad D.L ℝ x *ᵥ z = ad D.L ℝ y *ᵥ z := fun z hz => by
    rw [← sub_eq_zero, ← sub_mulVec, ← ad_sub]; exact cen_ad h hz
  simp only [tht, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  rw [e z hz, e _ (ad_mulVec_mem_realSpan_of_normalises o hz)]

theorem finiteMeetsReducedSet_of_denominator (s2 : SiegelZilberPink.S2) (lv : F.LevelCharacterisation) (l5 : F.L5) (l9 : F.L9) (l12 : F.WeaklySpecialIsoInvariance) (fd : F.FiniteBoundedDenominatorSubspaces) : F.FiniteMeetsReducedSet := by
  intro D P c U y c0 o
  obtain ⟨⟨N, d⟩, -, ⟨a, ha, hz⟩, oc, -⟩ := l5 D U y o
  obtain ⟨s, z, zm, sp⟩ := exists_int_spanning_family (D.cen U)
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (sp hz)
  obtain ⟨B, hB⟩ := basis_coords_bounded s2 P c0 (ν := ∑ i, |zr (z i) ⬝ᵥ D.maj y *ᵥ zr (z i)|) (by positivity)
  refine ((fd D P c N c0).image2 (fun U' (w : Fin s → CoordVector D.n ℤ) => D.ws U' (∑ i, r i • zr (P.1 *ᵥ w i)))
    (fin_box B)).subset ?_
  rintro _ ⟨⟨γ, h, rfl⟩, _, ⟨x, hx, rfl⟩, rd⟩
  have hm : PreservesBracket₂ D.L (gm ℝ γ) := aut_ad h
  have th : ∀ i, tht D.L (act γ x) *ᵥ zr (γ.1 *ᵥ z i) = gm ℝ γ *ᵥ tht D.L y *ᵥ zr (z i) := fun i => by
    rw [zr_mulVec_eq_gm_mulVec, show act γ x = gm ℝ γ *ᵥ x from rfl, hm.tht (gm_inv γ).1, mulVec_mulVec, mul_assoc, (gm_inv γ).2, mul_one,
      ← mulVec_mulVec, zr, involution_mulVec_eq_on_cen oc hx.2 (ratCast_mem_realSpan (zm i))]
  refine ⟨_, ⟨den_map h d, _, rd, (tr lv l12 h ((l9 D U y o).1 x hx).1).1⟩, fun i => P⁻¹.1 *ᵥ γ.1 *ᵥ z i,
    hB _ rd _ _ (fun i => ?_) fun i => ?_, ?_⟩
  · rw [maj_eq_neg_killingForm_involution, th, zr_mulVec_eq_gm_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec _ (gm ℝ γ)ᵀ,
      mulVec_mulVec _ (_ * _) (gm ℝ γ), killingMatrix_aut_invariant h, ← maj_eq_neg_killingForm_involution]
    exact (le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |zr (z i) ⬝ᵥ D.maj y *ᵥ zr (z i)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  · rw [th]
    refine (Submodule.span_le (p := Submodule.comap (gm ℝ γ).mulVecLin
      (Submodule.span ℝ (Set.range fun l => zr (γ.1 *ᵥ z l))))).2 ?_ (sp (involution_mulVec_mem_realSpan oc (ratCast_mem_realSpan (zm i))))
    rintro _ ⟨l, rfl⟩
    exact Submodule.subset_span ⟨l, zr_mulVec_eq_gm_mulVec _ _⟩
  · rw [(tr lv l12 h o).2.1]
    refine (weaklySpecial_eq_of_sub_mem_realSpan ?_).symm
    have : ∑ i, r i • zr (P.1 *ᵥ P⁻¹.1 *ᵥ γ.1 *ᵥ z i) = gm ℝ γ *ᵥ (y - a) := by
      rw [← hr, mulVec_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mulVec_mulVec _ P.1, Units.mul_inv, one_mulVec, zr_mulVec_eq_gm_mulVec, mulVec_smul]
    rw [this, mulVec_sub, show act γ y = gm ℝ γ *ᵥ y from rfl, sub_sub_cancel]
    exact act_mem_realSpan_map ha

theorem red_cpt {K : Set (CoordVector D.n ℝ)} (kX : K ⊆ D.X) (kc : IsCompact K) : ∃ c, 0 < c ∧ ∀ x ∈ K, D.Red 1 c x := by
  have ca : Continuous fun x : CoordVector D.n ℝ => ad D.L ℝ x := (adL D.L ℝ).continuous_of_finiteDimensional
  have cm : Continuous D.maj := (continuous_const.mul (continuous_const.add ((ca.pow 2).const_smul (2 : ℝ)))).neg
  obtain ⟨a, a0, ha⟩ := (kc.prod (isCompact_sphere (0 : CoordVector D.n ℝ) 1)).exists_forall_le'
    (f := fun p => p.2 ⬝ᵥ D.maj p.1 *ᵥ p.2) (a := 0)
    (continuous_snd.dotProduct ((cm.comp continuous_fst).matrix_mulVec continuous_snd)).continuousOn fun p hp =>
      (maj_posDef_of_mem_X (kX hp.1)).dotProduct_mulVec_pos (ne_zero_of_mem_sphere one_ne_zero ⟨p.2, hp.2⟩)
  obtain ⟨B, hB⟩ := kc.exists_bound_of_continuousOn (f := fun x i j => D.maj x i j) cm.continuousOn
  refine ⟨min (a / (D.n + 1)) (|B| + 1)⁻¹, by positivity, fun x hx => ⟨kX hx, fun _ => 1, ?_⟩⟩
  rw [show (1 : IntegralGL₃ D.n).1.map (Int.cast : ℤ → ℝ) = 1 from gm_one, transpose_one, one_mul, mul_one]
  refine ⟨(conjTranspose_eq_transpose_of_trivial _).symm.trans (maj_posDef_of_mem_X (kX hx)).1, fun _ => one_pos, fun i j => ?_,
    fun m => ?_⟩
  · have : |D.maj x i j| ≤ |B| + 1 := (((norm_le_pi_norm _ j).trans (norm_le_pi_norm (fun i j => D.maj x i j) i)).trans
      ((hB x hx).trans (le_abs_self B))).trans (lt_add_one _).le
    exact (mul_le_mul (min_le_right _ _) this (abs_nonneg _) (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))
  · by_cases m0 : m = 0
    · simp [m0]
    have p := norm_pos_iff.2 m0
    have := ha (x, ‖m‖⁻¹ • m) ⟨hx, by simp [norm_smul, p.ne']⟩
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at this
    rw [← mul_assoc, ← mul_inv, le_inv_mul_iff₀ (mul_pos p p)] at this
    have s : ∑ i, 1 * m i ^ 2 ≤ (D.n + 1) * (‖m‖ * ‖m‖) :=
      (Finset.sum_le_card_nsmul _ _ (‖m‖ * ‖m‖) fun i _ => by
        rw [one_mul, ← sq_abs, sq]; exact mul_self_le_mul_self (abs_nonneg _) (norm_le_pi_norm m i)).trans (by
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; nlinarith)
    refine (mul_le_mul (min_le_left _ _) s (by positivity) (by positivity)).trans (le_trans (le_of_eq ?_) this)
    field_simp
theorem cov (lv : F.LevelCharacterisation) (l9 : F.L9) (l12 : F.WeaklySpecialIsoInvariance) (ch : ShimuraVarietyStructure.ChartBoundedHomeomorphism) (o : D.Nor U y)
    (f : ∀ K ⊆ D.X, IsCompact K → (D.meets (D.ws U y) K).Finite) {U' : RationalSubspace₃ D.n} (o' : D.Nor U' x) {O : Set (CoordVector D.n ℝ)}
    (op : IsOpen O) (xO : x ∈ O) (p : IntegralGL₃ D.n → Prop) (a : ∀ γ, p γ → IsAut D.L D.y₀ γ)
    (h : ∀ v ∈ O ∩ D.ws U' x, ∃ γ, p γ ∧ v ∈ act γ '' D.ws U y) : ∃ γ, p γ ∧ D.ws U' x ⊆ act γ '' D.ws U y := by
  obtain ⟨_, ⟨-, γ, b, rfl⟩, c⟩ := (l9 D U' x o').2.2 _ _ (op.inter Metric.isOpen_ball) ⟨xO, Metric.mem_ball_self one_pos⟩
    ((f _ Set.inter_subset_right ((isCompact_closedBall x 1).inter_right (ch D).2.2.1)).subset
      (Set.sep_subset _ fun Z => ∃ γ, p γ ∧ Z = act γ '' D.ws U y))
    (by rintro _ ⟨-, γ, b, rfl⟩; exact ⟨_, _, (tr lv l12 (a γ b) o).1, (tr lv l12 (a γ b) o).2.1⟩) fun v hv => by
      obtain ⟨γ, b, c⟩ := h v ⟨hv.1.1, hv.2⟩
      exact ⟨_, ⟨⟨⟨γ, a γ b, rfl⟩, v, c, Metric.ball_subset_closedBall hv.1.2, hv.2.1⟩, γ, b, rfl⟩, c⟩
  exact ⟨γ, b, c⟩
theorem finiteMeetsCompact_of_reducedSet (lv : F.LevelCharacterisation) (l9 : F.L9) (l12 : F.WeaklySpecialIsoInvariance) (ch : ShimuraVarietyStructure.ChartBoundedHomeomorphism) (fw : F.FiniteMeetsReducedSet) : F.FiniteMeetsCompact := by
  intro D U y o
  have f : ∀ K ⊆ D.X, IsCompact K → (D.meets (D.ws U y) K).Finite := fun K a b =>
    let ⟨c, c0, h⟩ := red_cpt a b
    (fw D 1 c U y c0 o).subset fun _ m => ⟨m.1, m.2.mono (Set.inter_subset_inter_right _ h)⟩
  exact ⟨f, fun M U' y' o' s => cov lv l9 l12 ch o f o' isOpen_univ trivial (· ∈ D.lev M)
    (fun γ h => (((lv D M).1 γ).1 h).1) fun v hv => let ⟨γ, a, w, b, e⟩ := s hv.2; ⟨γ, a, w, b, e.symm⟩⟩
theorem existsGenericPointInOpen_of_compact (lv : F.LevelCharacterisation) (l9 : F.L9) (l12 : F.WeaklySpecialIsoInvariance) (ch : ShimuraVarietyStructure.ChartBoundedHomeomorphism) (fk : F.FiniteMeetsCompact) : F.ExistsGenericPointInOpen := by
  rintro D U y O o op ⟨x, xO, hx⟩
  by_contra ne
  have au : ∀ γ ∈ D.lev 3, IsAut D.L D.y₀ γ := fun γ h => (((lv D 3).1 γ).1 h).1
  obtain ⟨o', em⟩ := (l9 D U y o).1 x hx
  obtain ⟨γ, ⟨a, b⟩, c⟩ := cov lv l9 l12 ch o (fk D U y o).1 o' op xO
    (fun γ => γ ∈ D.lev 3 ∧ act γ '' D.ws U y ≠ D.ws U y) (fun γ h => au γ h.1) fun v hv => by
      rw [weaklySpecial_eq_of_sub_mem_realSpan hx.2] at hv
      by_contra z
      refine ne ⟨v, hv.1, hv.2, fun γ a m => by_contra fun e => z ⟨γ⁻¹, ⟨inv_mem a, fun e' => e ?_⟩, _, m, ?_⟩⟩
      · conv_lhs => rw [← e', Set.image_image]
        simp only [← act_mul, mul_inv_cancel, act_one, Set.image_id']
      · rw [← act_mul, inv_mul_cancel, act_one]
  obtain ⟨t1, t2, t3⟩ := tr lv l12 (au γ a) o
  rw [t2] at b c
  have m := c (self_mem_ws_of_mem_X hx.1)
  obtain ⟨o2, e2⟩ := (l9 D _ _ t1).1 x m
  rw [← weaklySpecial_eq_of_sub_mem_realSpan m.2] at b c
  exact b ((((l9 D U x o').2.1 _ o2 c).2 (by rw [e2, t3, em])).symm.trans (weaklySpecial_eq_of_sub_mem_realSpan hx.2))
end SubvarietyGenericStructure

end ShimuraZilberPink
