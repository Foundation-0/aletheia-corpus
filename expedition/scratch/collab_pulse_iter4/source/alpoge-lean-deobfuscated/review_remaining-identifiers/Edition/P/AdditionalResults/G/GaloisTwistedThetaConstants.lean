/- Reading edition
Twists the second half of characteristics by an integer multiplier and expands the twisted
theta constants as series. Shows they satisfy the defining relations, stay nonvanishing
and scale the symplectic pairing.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.I.IntegerMatrixPairAction
import P.AdditionalResults.P.PadicUnitPredicate
import P.AdditionalResults.A.AlmostAllPrimesIntegral
import P.AdditionalResults.F.FiniteOrbitImpliesAlgebraic
import P.AdditionalResults.R.ResidueMapsOfAlgebraicNumbers
import P.AdditionalResults.L.LevelSquareThetaAdditionLaw
import P.AdditionalResults.A.AlgebraicNumberValuedFamily
import P.AdditionalResults.R.RationalLatticeAndPadicValueGroup
import P.AdditionalResults.C.ComplexThetaAdditionIdentity
import P.AdditionalResults.E.EtaleIdentityChartsAndDimension
import P.AdditionalResults.G.GaloisEquivarianceOfThetaCoordinates
import P.AdditionalResults.L.LevelTwoThetaNondegeneracy

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Module Matrix Transcendence.K Torsion5 AbelianVarietyArithmetic
noncomputable section
namespace diagonalEqualizer.K.IsFormulaDefinable

def scaleSecond {n : Type} (k : ℤ) : RatCharSpace n →ₗ[ℚ] RatCharSpace n := LinearMap.prodMap .id ((k : ℚ) • .id)

theorem hasSum_congr_pointwise2 {α : Type} {f f' : α → ℂ} {a : ℂ} (h : HasSum f a) (e : ∀ b, f' b = f b) : HasSum f' a :=
  (funext e : f' = f) ▸ h

theorem hasSum_fin_product {α : Type} {l : ℕ} {a : Fin l → α → ℂ} {s : Fin l → ℂ} (h : ∀ j, HasSum (a j) (s j)) :
    HasSum (fun f : Fin l → α => ∏ j, a j (f j)) (∏ j, s j) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have k := ih fun j => h j.succ
    rw [← (Fin.consEquiv fun _ => α).hasSum_iff, Fin.prod_univ_succ]
    have u := summable_mul_of_summable_norm (h 0).summable.norm k.summable.norm
    have := (h 0).mul k u
    refine hasSum_congr_pointwise2 this fun p => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]

theorem hasSum_twisted_theta_torsion {g r : ℕ} (z : r ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω) (k : ℤ) (b : LayeredIndex (Fin g) r) :
    HasSum (fun f : Fin g → ℤ => ex (k / r ^ 2) ^ (∑ i, (b.1 i + 2 * r * f i) * b.2 i : ℤ) *
      ex ((∑ i, ∑ i', ((r * f i + b.1 i) * (r * f i' + b.1 i') : ℤ) * Ω i i') / r ^ 2)) (thetaChar Ω (withTensor (scaleSecond k (hpq2 b)))) := by
  obtain ⟨c, c₀, hc⟩ := exists_posDef_l1_lower_bound h.2
  have r₀ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  have s := Summable.of_norm_bounded (summable_exp_neg_abs.mul_left _) fun l => norm_thetaTerm_le (Ω := Ω)
    (Y := Ω.map Complex.im) (half_pos c₀) (fun x => by rw [mul_div_cancel₀ _ two_ne_zero]; exact hc x)
    (fun i j => by simpa using (half_pos c₀).le) (z := remaining_condition Ω (withTensor (scaleSecond k (hpq2 b))))
    (fun i => (Complex.abs_im_le_norm _).trans (norm_le_pi_norm _ i)) l
  refine hasSum_congr_pointwise2 (s.hasSum.mul_left (ex (hcLe2 (withTensor (scaleSecond k (hpq2 b))).1 ⬝ᵥ remaining_condition Ω (withTensor (scaleSecond k (hpq2 b)))))) fun f => ?_
  have p : ∀ (t : ℂ) (k : ℤ), ex t ^ k = ex (k * t) := fun t k => by
    rw [ex, ex, ← Complex.exp_int_mul, mul_left_comm]
  rw [p, ← ex_add2, ← ex_add2]
  congr 1
  have e₁ : hcLe2 (withTensor (scaleSecond k (hpq2 b))).1 = (r : ℂ)⁻¹ • fun i => (b.1 i : ℂ) := funext fun i => by
    simp [hcLe2, withTensor, hpq2, scaleSecond, div_eq_inv_mul, mul_assoc]
  have e₂ : hcLe2 (withTensor (scaleSecond k (hpq2 b))).2 = (k * (r : ℂ)⁻¹) • fun i => (b.2 i : ℂ) := funext fun i => by
    simp [hcLe2, withTensor, hpq2, scaleSecond, div_eq_inv_mul, mul_assoc]
  have e₃ : (∑ i, ∑ i', ((r * f i + b.1 i) * (r * f i' + b.1 i') : ℤ) * Ω i i') =
      ((r : ℂ) • (fun i => (f i : ℂ)) + fun i => (b.1 i : ℂ)) ⬝ᵥ Ω *ᵥ
        ((r : ℂ) • (fun i => (f i : ℂ)) + fun i => (b.1 i : ℂ)) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    push_cast
    ring
  have e₄ : ((∑ i, (b.1 i + 2 * r * f i) * b.2 i : ℤ) : ℂ) =
      ((fun i => (b.1 i : ℂ)) + (2 * r : ℂ) • fun i => (f i : ℂ)) ⬝ᵥ fun i => (b.2 i : ℂ) := by
    simp [dotProduct]
  rw [remaining_condition, e₁, e₂, e₃, e₄]
  generalize (fun i => (b.1 i : ℂ)) = u
  generalize (fun i => (b.2 i : ℂ)) = v
  generalize (fun i => (f i : ℂ)) = w
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    dotProduct_mulVec_symm h.1 u w, two_smul]
  field_simp
  ring

theorem hasSum_twisted_theta_product {g r l : ℕ} (z : r ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω) (k : ℤ) (m : Fin l → LayeredIndex (Fin g) r) :
    HasSum (fun M : Fin g → Fin g → ℤ => row m (ex (k / r ^ 2)) M * ex ((∑ i, ∑ i', M i i' * Ω i i') / r ^ 2))
      (∏ j, thetaChar Ω (withTensor (scaleSecond k (hpq2 (m j))))) := by
  refine hasSum_congr_pointwise2 ((hasSum_fin_product fun j => hasSum_twisted_theta_torsion z h k (m j)).tsum_fiberwise (shiftedGramEntry m)) fun M => ?_
  have e : shiftedGramEntry m ⁻¹' {M} = ↑{f ∈ Fintype.piFinset fun _ : Fin l => Fintype.piFinset fun _ : Fin g =>
      Finset.Icc (-∑ i, M i i) (∑ i, M i i) | shiftedGramEntry m f = M} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_filter, Set.mem_ofPred_eq, iff_and_self,
      Fintype.mem_piFinset, Finset.mem_Icc, ← abs_le]
    rintro rfl j i
    have a : (r * f j i + (m j).1 i) * (r * f j i + (m j).1 i) ≤ ∑ i, shiftedGramEntry m f i i :=
      (Finset.single_le_sum (f := fun j => (r * f j i + (m j).1 i) * (r * f j i + (m j).1 i))
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => shiftedGramEntry m f i i)
        (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))
    refine le_trans ?_ ((Int.le_self_sq |r * f j i + (m j).1 i|).trans (by rwa [sq_abs, sq]))
    have c : (((m j).1 i : ℕ) : ℤ) < r := by exact_mod_cast ((m j).1 i).2
    have c' : (0 : ℤ) ≤ ((m j).1 i : ℕ) := by positivity
    rcases le_or_gt 0 (f j i) with d | d
    · rw [abs_of_nonneg d]
      refine le_trans ?_ (le_abs_self _)
      nlinarith
    · rw [abs_of_neg d]
      refine le_trans ?_ (neg_le_abs _)
      nlinarith
  have t : ∀ (F : (Fin l → Fin g → ℤ) → ℂ) {S : Set _} {T : Finset _},
      S = T → ∑' b : S, F b.1 = ∑ b ∈ T, F b := by
    rintro F _ T rfl
    exact T.tsum_subtype' F
  refine Eq.trans ?_ (t (fun f => ∏ j, (ex (k / r ^ 2) ^ (∑ i, ((m j).1 i + 2 * r * f j i) * (m j).2 i : ℤ) *
    ex ((∑ i, ∑ i', ((r * f j i + (m j).1 i) * (r * f j i' + (m j).1 i') : ℤ) * Ω i i') / r ^ 2))) e).symm
  rw [row, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f q => ?_
  rw [← (Finset.mem_filter.1 q).2, Finset.prod_mul_distrib, ← ex_sum, ← Finset.sum_div]
  congr 1
  · generalize (Finset.univ : Finset (Fin l)) = S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S n ih => rw [Finset.sum_insert n, Finset.prod_insert n, zpow_add₀ (ex_ne_zero2 _), ih]
  · congr 2
    simp only [shiftedGramEntry, Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin l)))]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem twisted_theta_satisfies_relations {g r : ℕ} (z : r ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω) (k : ℤ) (c : ℂ) (D : ℕ) :
    SatisfiesThetaRelations (ex (k / r ^ 2)) D ⊤ fun b : LayeredIndex (Fin g) r => thetaChar Ω (withTensor (scaleSecond k (hpq2 b))) / c := fun l _ x a => by
  have H : HasSum (fun M : Fin g → Fin g → ℤ => (∑ m, x m * row m (ex (k / r ^ 2)) M) *
      ex ((∑ i, ∑ i', M i i' * Ω i i') / r ^ 2)) (∑ m, x m * ∏ j, thetaChar Ω (withTensor (scaleSecond k (hpq2 (m j))))) := by
    simpa only [Finset.sum_mul, mul_assoc] using
      hasSum_sum (s := Finset.univ) fun m _ => (hasSum_twisted_theta_product z h k m).mul_left (x m)
  have := H.unique (by simpa only [a _ le_top, zero_mul] using hasSum_zero)
  simp only [Finset.prod_div_distrib, ← mul_div_assoc, ← Finset.sum_div, this, zero_div]

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem exists_torsion_rep_of_r_smul (z : r ≠ 0) {a : RatCharSpace (Fin g)} (h : r • a ∈ intLattice _) :
    ∃ b : LayeredIndex (Fin g) r, a - hpq2 b ∈ intLattice _ := by
  have := NeZero.mk z
  obtain ⟨l, e⟩ := RationalLattice.mem_int_lattice_iff.1 h
  obtain ⟨b, hb⟩ := PiIExponential.reduce2 (m := r) l
  obtain ⟨l', e'⟩ := hb 0
  rw [show PiIExponential.up (0 : LayeredIndex (Fin g) r) = 0 from rfl, zero_add, zero_add] at e'
  have hRNe7 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 z
  refine ⟨b, RationalLattice.mem_int_lattice_iff.2 ⟨l', Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩⟩
  · have := congrFun (congrArg Prod.fst e) i
    simp [e', PiIExponential.up] at this
    simp only [hpq2, Prod.fst_sub, Pi.sub_apply]
    field_simp
    linarith
  · have := congrFun (congrArg Prod.snd e) i
    simp [e', PiIExponential.up] at this
    simp only [hpq2, Prod.snd_sub, Pi.sub_apply]
    field_simp
    linarith

theorem r_smul_torsion_mem (z : r ≠ 0) (b : LayeredIndex (Fin g) r) : r • hpq2 b ∈ intLattice _ := by
  have hRNe7 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 z
  refine RationalLattice.mem_int_lattice_iff.2 ⟨PiIExponential.up b, ?_⟩
  ext i <;> simp [hpq2, PiIExponential.up] <;> field_simp

theorem twist_sub_mem_of_congr_one {k t : ℤ} {n : ℕ} (h : k = 1 + n * t) {a : RatCharSpace (Fin g)} (ha : n • a ∈ intLattice _) :
    scaleSecond k a - a ∈ intLattice _ := by
  obtain ⟨l, e⟩ := RationalLattice.mem_int_lattice_iff.1 ha
  refine RationalLattice.mem_int_lattice_iff.2 ⟨(0, t • l.2), Prod.ext (funext fun i => by simp [scaleSecond]) (funext fun i => ?_)⟩
  have := congrFun (congrArg Prod.snd e) i
  simp at this
  simp [scaleSecond, h, ← this]
  ring

theorem twist_mem_lattice (k : ℤ) {a : RatCharSpace (Fin g)} (ha : a ∈ intLattice _) : scaleSecond k a ∈ intLattice _ := by
  have := add_mem (twist_sub_mem_of_congr_one (k := k) (n := 1) (t := k - 1) (by simp) (by simpa)) ha
  rwa [sub_add_cancel] at this

theorem symplectic_twist_eq_mul (k : ℤ) (a b : RatCharSpace (Fin g)) : hyPolar (scaleSecond k a) (scaleSecond k b) = k * hyPolar a b := by
  simp [hyPolar, scaleSecond, mul_sub]

theorem exists_int_mul_symplectic {a b : RatCharSpace (Fin g)} {m n : ℕ} (ha : m • a ∈ intLattice _) (hb : n • b ∈ intLattice _) :
    ∃ s : ℤ, m * n * hyPolar a b = s := by
  obtain ⟨s, -, e, -⟩ := RationalLattice.lattice_pairing_and_dot_integral ha hb
  refine ⟨s, ?_⟩
  rw [← e]
  simp only [hyPolar, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  ring

theorem exists_half_shift_ne_zero (s : CellAssignment Ω) (a : RatCharSpace (Fin g)) : ∃ b, 2 • b ∈ intLattice _ ∧ thetaChar Ω (withTensor (a + b)) ≠ 0 := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (s.thetaTorsion_ne_zero even_two two_ne_zero ((2 : ℝ)⁻¹ • withTensor a))
  refine ⟨hpq2 b, r_smul_torsion_mem two_ne_zero b, fun e => hb ?_⟩
  have : ((2 : ℕ) : ℝ) • (2 : ℝ)⁻¹ • withTensor a + point2 b = withTensor (a + hpq2 b) := by
    ext i <;> simp [withTensor, point2, hpq2]
  simp only [Transcendence.K.scaledTranslatedThetaChar, translateWitt, this, e, mul_zero, Pi.zero_apply]

theorem twisted_theta_nonvanishing (d : 2 ∣ r) (z : r ≠ 0) (s : CellAssignment Ω) {k t : ℤ} (h : k = 1 + (2 : ℕ) * t) :
    HoldsOnEveryCoset fun b : LayeredIndex (Fin g) r => thetaChar Ω (withTensor (scaleSecond k (hpq2 b))) ≠ 0 := fun b => by
  obtain ⟨u, u₁, huSpec⟩ := exists_half_shift_ne_zero s (scaleSecond k (hpq2 b))
  obtain ⟨b', e⟩ := exists_torsion_rep_of_r_smul z (a := hpq2 b + u) (by
    obtain ⟨x, rfl⟩ := d
    rw [smul_add]
    refine add_mem (r_smul_torsion_mem z b) ?_
    rw [mul_comm, mul_smul]
    exact nsmul_mem u₁ _)
  refine ⟨b', ?_, fun o => huSpec ?_⟩
  · convert sub_mem (nsmul_mem u₁ 2) (nsmul_mem e 4) using 1
    module
  · have := (complex_theta_system s one_ne_zero).remaining_condition (scaleSecond k (hpq2 b')) _ (sub_mem (twist_mem_lattice k e) (twist_sub_mem_of_congr_one h u₁))
    beta_reduce at this
    rw [o, mul_zero] at this
    rw [← this]
    congr 2
    simp only [map_sub, map_add]
    abel

end diagonalEqualizer.K.IsFormulaDefinable

end
