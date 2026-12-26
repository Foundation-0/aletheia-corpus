/- Reading edition
Derives the model transition bounds from the integral entry bound, subdatum reduction,
Frobenius filtration, analytic continuation, arithmetic group, lifting and cell counting
inputs.
-/

import P.PureShimura.M.ModelTransitionBoundsAssembly
import P.PureShimura.Q.QuantitativeAlgebraicGroupStatements

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds2.X
set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.ModelTransition
open Matrix Finset LevelBoundAlgebraic LiftedCellExistence ModularImageIndex HeightsFromUniform PureShimura2.L
open SubdataAndModularForms (hMem8 hPolar)
open W (reindexRat realSquareMatrix)
open Transfer4 (Lower2)
variable {D D' : Datum2} {i : Support2 D D'} {c q c₁ C C' q₁ : ℕ} {s : BoundedReductionData i c q} {τ : SeparationBoundData s} (κ : LiftedCellData τ c₁ C C' q₁)
set_option maxHeartbeats 800000 in
theorem modelTransitionBounds_holds [PureShimuraBounds2.T.Sc] (haStep : PureShimura2.PadicLevelBounds.T.BlockAnnihilationCriterion) (hbStep : PureShimura2.PadicLevelBounds.T.BoundedSubdatumReduction) (sc : PureShimura2.PadicLevelBounds.T.FrobeniusProjectiveFiltration) (hFiltrationAux3 : PureShimura2.PadicLevelBounds.T.ThetaAnalyticContinuation) (arithmetic_group_properties_hold : arithmeticGroupFacts) (ex : ResiduePowerLifting) (local_spec_transfer : cellCountingStatement) : PureShimura2.PadicLevelBounds.T.ModelTransitionBounds := by
  intro c c₁
  obtain ⟨a₁, haStep⟩ := haStep c c₁
  obtain ⟨a₂, hbStep⟩ := hbStep c c₁
  obtain ⟨a₃, sc⟩ := sc c c₁
  obtain ⟨cm, hFiltrationAux3⟩ := hFiltrationAux3 (c₁ + 1)
  refine ⟨a₁ + a₂ + a₃, fun C C' hC => ?_⟩
  obtain ⟨baseExp, haStep⟩ := haStep C C' (by omega)
  obtain ⟨divisorExp, hbStep⟩ := hbStep C C' (by omega)
  obtain ⟨powerExp, sc⟩ := sc C C' (by omega)
  obtain ⟨e₁, h₁⟩ : ∃ x, x = 1 + (C' + 2) + 1 := ⟨_, rfl⟩
  have hT := PureShimuraBounds2.T.FieldInequalityAt.bound_of_le h₁.le
  refine ⟨(e₁ + cm + 1) * baseExp + (e₁ * powerExp + 1 + 1 + 1 + 1) * cm + ((1 + ((C' + 2) * 2 + 4)) * divisorExp + 0 + 1),
    fun D D' i q s τ q₁ κ hf E Z r R R' r1 ⟨r2, hImageEq⟩ hHundredLeLam hScale hr g hg => ?_⟩
  replace haStep := haStep D D' i q s τ q₁ κ hf
  replace hFiltrationAux3 := hFiltrationAux3 κ.D₁ (by have := κ.num.2.1; omega)
  obtain ⟨-, -, -, pp, hPrimeQ, -, -, -, ⟨hNPos, -⟩, -⟩ := s.hy
  have q0 := κ.b.quarterMin.2.1
  have M0 := κ.g.pos.2.1
  have hEPos : 0 < E := let ⟨_, _, h, _⟩ := hg 0; (pow_pos pp.pos _).trans_le h
  have hTwoLe : 2 ≤ q₁ + E := by omega
  obtain ⟨P, hP⟩ : ∃ x, x = i.p ^ Nat.log i.p E * i.p' ^ Nat.log i.p' E := ⟨_, rfl⟩
  have P0 : 0 < P := hP ▸ mul_pos (pow_pos pp.pos _) (pow_pos hPrimeQ.pos _)
  have b₂ : q₁ ^ C' * P ≤ (q₁ + E) ^ (C' + 2) := by
    rw [pow_add, hP, sq]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.mul_le_mul ((Nat.pow_log_le_self _ hEPos.ne').trans (by omega))
      ((Nat.pow_log_le_self _ hEPos.ne').trans (by omega)))
  have b₁ : q₁ ≤ (q₁ + E) ^ 1 := by rw [pow_one]; omega
  have b₃ := h₁ ▸ add_le_pow_succ3 hTwoLe b₁ b₂
  choose g₁ g1 g2 hComp10 using fun a : FiniteGrowthAlgebra κ.D₁.n => let ⟨x, y, hx, hy, h, d, e⟩ := hg (a⁻¹.1 * height_mul2 ℚ κ.b.ι)
    height_properties_of_number_field_eq κ arithmetic_group_properties_hold ex h (lower_mono_of_dvd d ((mul_dvd_mul (pow_dvd_pow _ (Nat.le_log_of_pow_le pp.one_lt hx))
      (pow_dvd_pow _ (Nat.le_log_of_pow_le hPrimeQ.one_lt hy))).trans hP.symm.dvd) P0) e fun l h => ((Nat.Prime.dvd_mul l.2).1 (hP ▸ h)).elim
        (fun h => (l.2.dvd_of_dvd_pow h).mul_right _) fun h => (l.2.dvd_of_dvd_pow h).mul_left _
  obtain ⟨A, hA⟩ : ∃ A : FiniteGrowthAlgebra κ.D₁.n → IntGL κ.D₁.n → FiniteGrowthAlgebra κ.D₁.n, ∀ a γ, A a γ = (g₁ a)⁻¹ * a * std_properties γ := ⟨_, fun _ _ => rfl⟩
  have lv := fun γ (m : γ ∈ κ.g.Γ) => (((arithmetic_group_properties_hold κ.D₁).2.1 3 _ three_pos).2 dvd_rfl).1 ⟨γ, m.1, rfl⟩
  have hAMemQ : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, A a γ ∈ Q κ.D₁ := fun a m γ k => hA a γ ▸ mul_mem (mul_mem (inv_mem (g1 a)) (r2 m).1) (lv γ k).1
  have Ab : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, ∀ l : pairConsistencyIndicator, Control (padicVal l) ‖((P * κ.M : ℕ) : ℚ_[l])‖⁻¹ (shiftedCoordEval l (A a γ)) := fun a m γ k l => by
    rw [hA, map_mul, map_mul, map_inv, Nat.cast_mul, norm_mul, mul_inv, ← mul_one (_ * _ : ℝ)]
    exact mul26 (mul26 ⟨(hComp10 a l).1.2, (hComp10 a l).1.1⟩ (((arithmetic_group_properties_hold _).2.1 _ a M0).1.2 ((local_spec_transfer _ _ _ _ κ.g).2.1 a (r2 m)) l) (by positivity)
      (by positivity)) ((mem_width_iff (norm_nonneg _)).1 ((lv γ k).2 l)).2.1 (by positivity) one_pos.le
  have hALocal : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, ∀ l : pairConsistencyIndicator, ¬ l.1 ∣ i.p * i.p' → (shiftedCoordEval l a)⁻¹ * shiftedCoordEval l (A a γ) ∈ κ.g.K' l := fun a m γ k l o => by
    obtain ⟨x, x1, hRepLocal⟩ := (r2 m).2 l
    simpa [hA, mul_assoc] using mul_mem (mul_mem (mul_mem (inv_mem hRepLocal) (conj_mem_level_subgroup κ.g l x1 (inv_mem ((hComp10 a l).2 o)))) hRepLocal)
      (show shiftedCoordEval l (std_properties γ) ∈ _ from Subgroup.mem_iInf.1 k.2 l)
  have hAGood : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, κ.HasLocalCellControl (q₁ ^ C' * P) (A a γ) := fun a m γ k => ⟨hAMemQ a m γ k, by positivity, fun l => ⟨fun o =>
    isLinearApproach_mono2 (Ab a m γ k l) (by
      rw [Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul, mul_inv, mul_inv, mul_comm, norm2 l M0, Nat.cast_pow, norm_pow, norm2 l q0,
        inv_pow, inv_inv, inv_inv, ← pow_mul']
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_prime l).le (level_factorization_le_outside κ o)) (by positivity)), fun o =>
    let ⟨x, x1, hRepLocal⟩ := (r2 m).2 l; ⟨x, x1, by simpa [mul_assoc] using mul_mem hRepLocal (hALocal a m γ k l (τ.pl l o).1)⟩⟩⟩
  have hOneMem := one_mem κ.g.Γ
  have pa : ∀ a ∈ R', ∀ a' ∈ R', ∀ γ ∈ κ.g.Γ, weightedProductSum κ.D₁ κ.x' (A a γ * (A a' 1)⁻¹) ≤ cm → κ.AnnihilatesBlocks (A a γ * (A a' 1)⁻¹).1 :=
    fun a m a' m' γ k h => haStep _ cm _ _ (hAGood a m γ k) (hAGood a' m' 1 hOneMem) h (((pow_le_pow_mul3 (add_le_pow_succ3 hTwoLe b₃ (abs_le_bound hTwoLe cm)) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))).trans_lt hHundredLeLam)
  have hXPrimeMem : κ.x' ∈ κ.D₁.X := κ.b.quarterMin.2.2.1.2.2.2.1 _ s.mem_roots_map_of_eval_eq_zero.2.1.pt.1.1
  have hom := fun a (m : a ∈ Q κ.D₁) => (((arithmetic_group_properties_hold _).1 a m.1).2.1.1 m).2.2
  have hMonoBound : ∀ (Y : ℕ) (x : ℝ), Y ≤ Z → Z * x < 1 → Y * x < 1 := fun Y x h k => (le_total 0 x).elim (fun p =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) p).trans_lt k) fun p => (mul_nonpos_of_nonneg_of_nonpos Y.cast_nonneg p).trans_lt one_pos
  have nb : ∀ a ∈ R', ∀ a' ∈ R', ∀ γ ∈ κ.g.Γ, Z * hPolar _ (reindexRat (A a 1)⁻¹.1 κ.x') (act2 γ (reindexRat (A a' 1)⁻¹.1 κ.x') - reindexRat (A a 1)⁻¹.1 κ.x') < 1 →
      ∀ j ≤ c₁ + 1, weightedProductSum κ.D₁ κ.x' ((A a γ * (A a' 1)⁻¹) ^ j) ≤ cm := fun a m a' m' γ k h =>
    (hFiltrationAux3 _ hXPrimeMem _ (hom _ (mul_mem (hAMemQ a m γ k) (inv_mem (hAMemQ a' m' 1 hOneMem))))).1 (by
      have := (hMonoBound 1 _ ((Nat.one_le_pow _ _ (by omega)).trans hScale) h).le
      rwa [← pairMatrix_invariant_under_group (hAMemQ a m 1 hOneMem).1, reindexRat_mul_inv, Nat.cast_one, one_mul, show reindexRat _ (_ - _) = reindexRat _ _ - reindexRat _ _ from mulVec_sub _ _ _,
        reindexRat_mul_inv, ← reindexRat_eq_arithmeticAction, ← reindexRat_mul, ← reindexRat_mul, ← Units.val_mul, ← Units.val_mul, show A a 1 * std_properties γ = A a γ by simp [hA]] at this)
  obtain ⟨T, t1, t2, hTSep⟩ := exists_independent_subset_card R' (fun a a' => ∃ γ ∈ κ.g.Γ, weightedProductSum κ.D₁ κ.x' (A a γ * (A a' 1)⁻¹) ≤ cm) (fun a a' ⟨γ, k, h⟩ =>
    ⟨γ⁻¹, inv_mem k, by
      rwa [show A a' γ⁻¹ * (A a 1)⁻¹ = (A a γ * (A a' 1)⁻¹)⁻¹ by simp [hA, mul_assoc], weightedProductSum, inv_inv, mul_assoc (_ * _), trace_mul_comm,
        ← mul_assoc]⟩) (Δ := (2 * (P * κ.M * (P * κ.M)).divisors.card) ^ divisorExp) fun a' m' T hTMem h => by
    choose! γ hGammaMem9 hGammaBound21 using h
    refine Nat.cast_le.1 ((Set.encard_coe_eq_coe_finsetCard T).ge.trans ((hbStep D D' i q s τ q₁ κ _ (by positivity)).trans'
      (Set.encard_le_encard_of_injOn
      (f := fun a => hMem8 (A a (γ a) * (A a' 1)⁻¹)⁻¹.1 * κ.b.J * i.e) (fun a m => ⟨_, mul_mem (hAMemQ a (hTMem m) _ (hGammaMem9 a m))
        (inv_mem (hAMemQ a' m' 1 hOneMem)), ((arithmetic_group_properties_hold _).2.1 _ _ (by positivity)).1.1 fun l => ?_, pa a (hTMem m) a' m' _ (hGammaMem9 a m) (hGammaBound21 a m), rfl⟩)
      fun a m b k e => hImageEq a (hTMem m) b (hTMem k) fun l hl => ?_)))
    · rw [map_mul, map_inv, Nat.cast_mul, norm_mul, mul_inv]
      exact mul26 (Ab a (hTMem m) _ (hGammaMem9 a m) l) ⟨(Ab a' m' 1 hOneMem l).2, (Ab a' m' 1 hOneMem l).1⟩ (by positivity) (by positivity)
    have o : ¬ l.1 ∣ i.p * i.p' := fun o => l.2.ne_one (Nat.eq_one_of_dvd_coprimes κ.num.2.2.2.1 ((κ.g.pos.2.2.2 l).1 hl) o)
    refine ⟨shiftedCoordEval l (A b (γ b) * (A a (γ a))⁻¹), ((arithmetic_group_properties_hold _).1 _ (mul_mem (hAMemQ b (hTMem k) _ (hGammaMem9 b k)) (inv_mem (hAMemQ a (hTMem m) _ (hGammaMem9 a m)))).1).1 l,
      padic_mul_e_eq_of_fixes κ ?_ l, (κ.g.lo l).level2.1 (by
        simpa [mul_assoc] using mul_mem (hALocal b (hTMem k) _ (hGammaMem9 b k) l o) (inv_mem (hALocal a (hTMem m) _ (hGammaMem9 a m) l o)))⟩
    have := congrArg (hMem8 (A b (γ b) * (A a' 1)⁻¹).1 * ·) e
    simp only [← Matrix.mul_assoc, ← complexMatrix_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, complexMatrix_one, Matrix.one_mul] at this
    rwa [_root_.mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel_right] at this
  have eq : ∀ a ∈ T, ∀ a' ∈ T, ∀ γ ∈ κ.g.Γ, _ → a = a' := fun a m a' m' γ k h =>
    hTSep a m a' m' ⟨γ, k, pow_one (A a γ * _) ▸ nb a (t1 m) a' (t1 m') γ k h 1 (by omega)⟩
  classical
  refine ⟨T.image fun a => reindexRat (A a 1)⁻¹.1 κ.x', ?_, forall_mem_image.2 fun a m => ⟨(hom _ (inv_mem (hAMemQ a (t1 m) 1 hOneMem))).2 _ hXPrimeMem,
    forall_mem_image.2 fun a' m' γ k h => ?_⟩, forall_mem_image.2 fun a m => ⟨_, mem_image_of_mem _ (r1 (t1 m)), by
      rw [Matrix.mul_assoc, ← g2, ← Matrix.mul_assoc, reindexRat_mul, ← Units.val_mul, hA]; simp [LiftedCellData.x']⟩⟩
  · rw [card_image_of_injOn fun a m a' m' e => eq a m a' m' 1 hOneMem (by
      rw [show reindexRat (A a' 1)⁻¹.1 κ.x' = _ from e.symm]; simp [act2, hPolar])]
    have hCardPos : 0 < i.N.divisors.card := card_pos.2 ⟨1, Nat.one_mem_divisors.2 hNPos.ne'⟩
    have u1 := Nat.le_mul_of_pos_right (q₁ + E) hCardPos
    have hLeChain := hTwoLe.trans u1
    refine Nat.le_of_mul_le_mul_right (hr.trans (t2.trans (Nat.mul_le_mul_left _ ((add_le_pow_succ3 hLeChain (pow_le_pow_mul3 (a := 1 + ((C' + 2) * 2 + 4)) ?_ _)
      (pow_zero _).ge).trans (Nat.pow_le_pow_right (by omega) (by omega)))))) (by positivity)
    have hDvdMul := mul_dvd_mul_left P (κ.num.2.2.2.2.trans (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd
      (prod_pow_dvd _ _ fun l m => (τ.pl l m).2.2.1) 2)))
    have := card_divisors_mul_le i.N i.N
    rw [pow_add, pow_one, pow_add]
    refine Nat.mul_le_mul hLeChain ((card_le_card (Nat.divisors_subset_of_dvd (n := (q₁ ^ C' * P) ^ 2 * (i.N * i.N * (i.N * i.N)))
      (by positivity) ((mul_dvd_mul hDvdMul hDvdMul).trans (dvd_of_eq (by ring))))).trans ((card_divisors_mul_le _ _).trans (Nat.mul_le_mul
        ((Nat.card_divisors_le_self _).trans (pow_le_pow_mul3 (b₂.trans (Nat.pow_le_pow_left u1 _)) 2)) ((card_divisors_mul_le _ _).trans
          ((Nat.mul_le_mul this this).trans (le_trans (le_of_eq (by ring))
            (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by omega)) 4)))))))
  obtain rfl := eq a m a' m' γ k h
  have aQ := hAMemQ a (t1 m) 1 hOneMem
  obtain ⟨v, v1, v2, v3, hvBound⟩ := (hFiltrationAux3 (reindexRat (A a 1)⁻¹.1 κ.x') ((hom _ (inv_mem aQ)).2 _ hXPrimeMem) _ (hom _ (lv γ k).1)).2 ((q₁ + q₁ ^ C' * P) ^ powerExp) ⟨γ, k.1, rfl⟩ (by
    rw [reindexRat_eq_arithmeticAction]
    exact_mod_cast hMonoBound _ _ (((pow_le_pow_mul3 (add_le_pow_succ3 hTwoLe (add_le_pow_succ3 hTwoLe (pow_le_pow_mul3 b₃ powerExp) ((Nat.le_of_dvd q0 (Int.natAbs_dvd_natAbs.2
      κ.b.quarterMin.2.2.2.1)).trans b₁)) (hTwoLe.trans_eq (pow_one _).symm)) cm).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans hScale) h)
  have ae := harm.ad_mulVec_eq_conj (show harm κ.D₁.L (A a 1).1 from aQ.1.1.1) (A a 1).mul_inv (matrixCentralizer v)
  refine ⟨Units.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) ((congrArg Units.val (hvBound (sc D D' i q s τ q₁ κ _ _ v _
    (hAGood a (t1 m) 1 hOneMem) rfl (v1.imp fun j e => by rw [ae, Units.conj_pow, e, mul_zero, zero_mul]) ?_ (by
      rw [← pairMatrix_invariant_under_group aQ.1, reindexRat_mul_inv] at v3
      rw [← realMatrix_mulVec_cast]; exact_mod_cast v3)))).trans (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)), rfl⟩
  rw [ae]
  refine Submodule.span_induction (p := fun X _ => κ.AnnihilatesBlocks ((A a 1).1 * X * (A a 1)⁻¹.1)) ?_ (fun j _ b _ => by simp [hMem8])
    (fun X Y _ _ p p' j o b u => ?_) (fun z X _ p j o b u => ?_) v2
  · rintro _ ⟨j, hj, rfl⟩
    have e : A a (γ ^ j) = A a 1 * std_properties γ ^ j := by simp [hA]
    have := pa a (t1 m) a (t1 m) _ (pow_mem k j) (by
      rw [e, ← conj_pow, show A a 1 * std_properties γ = A a γ by simp [hA]]; exact nb a (t1 m) a (t1 m) γ k h j hj)
    rwa [e] at this
  · rw [mul_add, add_mul, show hMem8 (_ + _) = hMem8 _ + hMem8 _ from Matrix.map_add _ Rat.cast_add _ _, Matrix.mul_add, Matrix.add_mul,
      add_mulVec, p j o b u, p' j o b u, add_zero]
  · rw [mul_smul_comm, smul_mul_assoc, show hMem8 (z • _) = (z : ℂ) • hMem8 _ from ext fun _ _ => Rat.cast_mul _ _, Matrix.mul_smul,
      Matrix.smul_mul, smul_mulVec, p j o b u, smul_zero]
end PureShimura2.PadicLevelBounds.ModelTransition
