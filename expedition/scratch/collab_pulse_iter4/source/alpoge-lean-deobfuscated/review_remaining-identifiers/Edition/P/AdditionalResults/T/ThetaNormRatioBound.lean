/- Reading edition
Combines a projective coordinate norm bound, compact fundamental domain and torsion
density arguments, and defining polynomial equations for level-m theta maps to prove
uniform norm-ratio bounds for embedded algebraic theta values under admissible complex
matrices.
-/

import P.AdditionalResults.R.RationalThetaAxiomsAndCoords
import P.AdditionalResults.A.AlgebraicDefinabilityOfProjectiveImages
import P.AdditionalResults.A.AlgebraicNumberEmbeddingRange
import P.AdditionalResults.L.LevelTwoThetaNondegeneracy

namespace Torsion5

open Matrix MvPolynomial Transcendence.K
variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ}

def ThetaLevelComparison {k : Type} [NormedField k] (r : ℕ) (θ : RatCharSpace n → k) : Prop :=
  ∃ (j : ℕ) (C : ℝ), ∀ a b, r ^ (j + 1) • b ∈ intLattice n →
    ∃ b', r ^ j • b' ∈ intLattice n ∧ θ (a + b') ≠ 0 ∧ ‖θ (a + b)‖ ≤ C * ‖θ (a + b')‖

theorem exists_norm_bound_aeval_unit {σ F k : Type} [Field F] [NormedField k] (e : F →+* k) (Q : MvPolynomial σ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : σ → F, (∀ i, ‖e (x i)‖ ≤ 1) → ‖e (aeval x Q)‖ ≤ C := by
  refine ⟨∑ d ∈ Q.support, ‖e (Q.coeff d)‖, Finset.sum_nonneg fun _ _ => norm_nonneg _,
    fun x hx => ?_⟩
  rw [aeval_def, eval₂_eq, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [map_mul, norm_mul, map_prod, norm_prod]
  refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun i _ => ?_)
  rw [map_pow, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hx i)

theorem exists_proj_coord_norm_bound {σ A F k : Type} [Fintype σ] [CommRing A] [Field F] [IsAlgClosed F]
    [NormedField k] (e : F →+* k) (e₀ : A →+* F) (S : Finset (MvPolynomial σ A)) (J : σ → Prop)
    (h : ∀ x : σ → F, (∀ c : F, ∀ m ∈ S, eval₂ e₀ (fun i => c * x i) m = 0) →
      (∀ j, J j → x j = 0) → x = 0) :
    ∃ C : ℝ, ∀ x : σ → F, (∀ c : F, ∀ m ∈ S, eval₂ e₀ (fun i => c * x i) m = 0) → x ≠ 0 →
      ∀ i, ∃ j, J j ∧ x j ≠ 0 ∧ ‖e (x i)‖ ≤ C * ‖e (x j)‖ := by
  classical
  let Z : Set (σ → F) := {x | ∀ c : F, ∀ m ∈ S, eval₂ e₀ (fun i => c * x i) m = 0}
  let g : σ → MvPolynomial σ F := fun j => if J j then X j else 0
  have key : ∀ i, ∃ (E : ℕ) (Q : σ → MvPolynomial σ F), ∀ x ∈ Z,
      x i ^ E = ∑ j, aeval x (Q j) * if J j then x j else 0 := fun i => by
    have : (X i : MvPolynomial σ F) ∈ (vanishingIdeal F Z ⊔ Ideal.span (Set.range g)).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := F)]
      intro x hx
      rw [h x (fun c m hm => ?_) fun j hj => ?_]
      · simp
      · have e1 : ∀ (m : MvPolynomial σ A) (y : σ → F), aeval y (eval₂ (C.comp e₀) (fun i => C c * X i) m :
            MvPolynomial σ F) = eval₂ e₀ (fun i => c * y i) m := fun m y => by
          induction m using MvPolynomial.induction_on with
          | C a => simp
          | add p q a b => simp only [eval₂_add, map_add, a, b]
          | mul_X p i a => simp only [eval₂_mul, eval₂_X, map_mul, a, aeval_C, aeval_X,
              Algebra.algebraMap_self, RingHom.id_apply]
        rw [← e1]
        exact hx _ (Ideal.mem_sup_left fun y hy => (e1 m y).trans (hy c m hm))
      · simpa [g, hj] using hx _ (Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩))
    obtain ⟨E, hE⟩ := this
    obtain ⟨β, hβ, y, hy, e1⟩ := Submodule.mem_sup.1 hE
    obtain ⟨Q, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hy
    refine ⟨E, Q, fun x hx => ?_⟩
    have := congrArg (aeval x) e1
    rw [map_add, hβ x hx, zero_add, map_sum, map_pow, aeval_X] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, g]
    split_ifs <;> simp
  choose E Q hQ using key
  choose c c0 hc using fun i j => exists_norm_bound_aeval_unit e (Q i j)
  refine ⟨∑ i, ∑ j, c i j, fun x hx x0 i => ?_⟩
  have : Nonempty σ := ⟨i⟩
  obtain ⟨i₀, hi⟩ := Finite.exists_max fun i => ‖e (x i)‖
  obtain ⟨j₀, hj⟩ := Finite.exists_max fun j => ‖e (if J j then x j else 0)‖
  have n0 : 0 < ‖e (x i₀)‖ := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 x0
    exact (norm_pos_iff.2 ((map_ne_zero e).2 ha)).trans_le (hi a)
  have x1 : x i₀ ≠ 0 := (map_ne_zero e).1 (norm_pos_iff.1 n0)
  have h1 := hQ i₀ (fun a => (x i₀)⁻¹ * x a) fun c m hm => by
    simpa only [mul_assoc] using hx (c * (x i₀)⁻¹) m hm
  simp only [inv_mul_cancel₀ x1, one_pow] at h1
  have h2 : ‖e (x i₀)‖ ≤ (∑ j, c i₀ j) * ‖e (if J j₀ then x j₀ else 0)‖ := by
    have := congrArg (fun z => ‖e (x i₀ * z)‖) h1
    simp only [mul_one, Finset.mul_sum, map_sum] at this
    rw [this, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [mul_left_comm, map_mul, norm_mul]
    refine mul_le_mul (hc _ _ _ fun a => ?_) (le_trans (le_of_eq ?_) (hj j)) (norm_nonneg _) (c0 _ _)
    · rw [map_mul, norm_mul, map_inv₀, norm_inv, inv_mul_le_iff₀ n0, mul_one]
      exact hi a
    · split_ifs
      · rw [mul_inv_cancel_left₀ x1]
      · rw [mul_zero]
  by_cases hIndexJ : J j₀
  · rw [if_pos hIndexJ] at h2
    refine ⟨j₀, hIndexJ, fun k => ?_, (hi i).trans (h2.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun i => ∑ j, c i j)
        (fun a _ => Finset.sum_nonneg fun b _ => c0 a b) (Finset.mem_univ i₀)) (norm_nonneg _)))⟩
    rw [k, map_zero, norm_zero, mul_zero] at h2
    exact h2.not_gt n0
  · rw [if_neg hIndexJ, map_zero, norm_zero, mul_zero] at h2
    exact absurd n0 h2.not_gt

def ofIntPair (l : (n → ℤ) × (n → ℤ)) : RatCharSpace n := (fun i => l.1 i, fun i => l.2 i)

omit [Fintype n] [DecidableEq n] in
theorem mem_int_lattice_iff2 {a : RatCharSpace n} : a ∈ intLattice n ↔ ∃ l, a = ofIntPair l := by
  constructor
  · rintro ⟨h1, h2⟩
    choose u hu using fun i => AddSubgroup.mem_zmultiples_iff.1 (h1 i trivial)
    choose v hWitness using fun i => AddSubgroup.mem_zmultiples_iff.1 (h2 i trivial)
    exact ⟨(u, v), Prod.ext (funext fun i => by simp [ofIntPair, ← hu])
      (funext fun i => by simp [ofIntPair, ← hWitness])⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp [ofIntPair]⟩, fun i _ => ⟨l.2 i, by simp [ofIntPair]⟩⟩

omit [Fintype n] [DecidableEq n] in
theorem to_real_add2 (a b : RatCharSpace n) : withTensor (a + b) = withTensor a + withTensor b := by
  ext i <;> simp [withTensor]

omit [Fintype n] [DecidableEq n] in
theorem to_real_nsmul (m : ℕ) (a : RatCharSpace n) : withTensor (m • a) = (m : ℝ) • withTensor a := by
  ext i <;> simp [withTensor]

omit [Fintype n] [DecidableEq n] in
theorem to_real_of_int_pair (l : (n → ℤ) × (n → ℤ)) : withTensor (ofIntPair l) = localShiftPoint l := by
  ext i <;> simp [withTensor, ofIntPair, localShiftPoint]

omit [Fintype n] [DecidableEq n] in
theorem to_real_torsion_rep {m : ℕ} (b : LayeredIndex n m) : withTensor (hpq2 b) = point2 b := by
  ext i <;> simp [withTensor, hpq2, point2]

omit [DecidableEq n] in
theorem sym_to_real (a b : RatCharSpace n) : sym (withTensor a) (withTensor b) = hyPolar a b := by
  simp [sym, hyPolar, withTensor, dotProduct]

omit [Fintype n] [DecidableEq n] in
theorem exists_torsion_rep_add_int {m : ℕ} (hm : m ≠ 0) {b : RatCharSpace n} (h : m • b ∈ intLattice n) :
    ∃ (i : LayeredIndex n m) (l : (n → ℤ) × (n → ℤ)), b = hpq2 i + ofIntPair l := by
  obtain ⟨l, hl⟩ := mem_int_lattice_iff2.1 h
  have m0 : (0 : ℤ) < m := by omega
  have m1 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have key : ∀ (q : ℚ) (z : ℤ), m * q = z → ∃ (i : Fin m) (w : ℤ), q = (i : ℚ) / m + w := by
    intro q z e
    have h1 := Int.emod_nonneg z m0.ne'
    have h2 := Int.emod_lt_of_pos z m0
    refine ⟨⟨(z % m).toNat, by omega⟩, z / m, ?_⟩
    have h3 : (((z % m).toNat : ℕ) : ℚ) = (z % m : ℤ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]
    have h4 : ((z % m : ℤ) : ℚ) + m * (z / m : ℤ) = z := by exact_mod_cast Int.emod_add_mul_ediv z m
    simp only [h3]
    field_simp
    linear_combination e - h4
  choose u u' hu using fun i => key (b.1 i) (l.1 i) (by
    simpa [ofIntPair] using congrFun (congrArg Prod.fst hl) i)
  choose v v' hWitness using fun i => key (b.2 i) (l.2 i) (by
    simpa [ofIntPair] using congrFun (congrArg Prod.snd hl) i)
  exact ⟨(u, v), (u', v'), Prod.ext (funext hu) (funext hWitness)⟩

theorem theta_add_int_lattice (h : CellAssignment Ω) (x : V n) (l : (n → ℤ) × (n → ℤ)) :
    thetaChar Ω (x + localShiftPoint l) = ex ((l.1 ⬝ᵥ l.2 : ℤ) - sym (localShiftPoint l) x) * thetaChar Ω x := by
  have := congrFun (h.translate_lattice_thetaChar l) x
  simp only [translateWitt, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul] at this
  refine mul_left_cancel₀ (ex_ne_zero2 (sym (localShiftPoint l) x)) ?_
  rw [this, ← mul_assoc, ← ex_add2, add_sub_cancel, ex_intCast2]

theorem exists_root_of_unity_norm_one (ι : AbelianVarietyArithmetic.AlgNumbers →+* ℂ) {k : Type} [NormedField k] (e : AbelianVarietyArithmetic.AlgNumbers →+* k) (q : ℚ) :
    ∃ w, ι w = ex q ∧ ‖e w‖ = 1 := by
  have n0 : 2 * q.den ≠ 0 := mul_ne_zero two_ne_zero q.den_nz
  have h1 : ex q ^ (2 * q.den) = 1 := by
    rw [← ex_two_mul_int q.num, ex, ex, ← Complex.exp_nat_mul]
    congr 1
    have : (q.num : ℂ) = q * q.den := by exact_mod_cast (Rat.mul_den_eq_num q).symm
    rw [this]; push_cast; ring
  obtain ⟨w, hw⟩ := AlgebraicNumberEmbeddings.exists_preimage_of_isAlgebraic2 ι (IsAlgebraic.of_pow (Nat.pos_of_ne_zero n0)
    (h1 ▸ isAlgebraic_one) : IsAlgebraic ℚ (ex q))
  refine ⟨w, hw, (pow_eq_one_iff_of_nonneg (norm_nonneg _) n0).1 ?_⟩
  rw [← norm_pow, ← map_pow, show w ^ (2 * q.den) = 1 from ι.injective (by rw [map_pow, hw, h1, map_one]), map_one,
    norm_one]

omit [DecidableEq n] in
theorem exists_compact_fundamental_domain : ∃ K : Set (V n), IsCompact K ∧ ∀ a, ∃ x ∈ K, ∃ l, a = x + localShiftPoint l := by
  refine ⟨Metric.closedBall 0 1, isCompact_closedBall _ _, fun a =>
    ⟨(fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)), ?_,
      (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋), by ext i <;> simp [localShiftPoint]⟩⟩
  have k : ∀ x : ℝ, ‖Int.fract x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (Int.fract_nonneg x)]; exact (Int.fract_lt_one x).le
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  exact ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _,
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _⟩

omit [DecidableEq n] in
theorem dense_pow_torsion {r : ℕ} (hr : 2 ≤ r) : Dense (withTensor '' {b : RatCharSpace n | ∃ j, r ^ j • b ∈ intLattice n}) := by
  rw [Metric.dense_iff]
  intro a ε ε0
  have r1 : (1 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ε⁻¹ r1
  have m0 : (0 : ℝ) < (r : ℝ) ^ j := by positivity
  have hrNe : (r : ℚ) ≠ 0 := by positivity
  have key : ∀ x : ℝ, dist ((((⌊(r : ℝ) ^ j * x⌋ : ℚ) / r ^ j : ℚ) : ℝ)) x < ε := by
    intro x
    have h1 := Int.floor_le ((r : ℝ) ^ j * x)
    have h2 := Int.lt_floor_add_one ((r : ℝ) ^ j * x)
    push_cast
    rw [Real.dist_eq, show (⌊(r : ℝ) ^ j * x⌋ : ℝ) / r ^ j - x =
      (⌊(r : ℝ) ^ j * x⌋ - r ^ j * x) / r ^ j by field_simp, abs_div, abs_of_pos m0, div_lt_iff₀ m0]
    have := (inv_lt_iff_one_lt_mul₀' ε0).1 hj
    refine lt_of_le_of_lt (abs_le.2 ⟨?_, ?_⟩) this <;> linarith
  refine ⟨_, ?_, (fun i => (⌊(r : ℝ) ^ j * a.1 i⌋ : ℚ) / r ^ j,
    fun i => (⌊(r : ℝ) ^ j * a.2 i⌋ : ℚ) / r ^ j), ⟨j, mem_int_lattice_iff2.2
      ⟨(fun i => ⌊(r : ℝ) ^ j * a.1 i⌋, fun i => ⌊(r : ℝ) ^ j * a.2 i⌋), ?_⟩⟩, rfl⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_pi_lt_iff ε0).2 fun i => key _, (dist_pi_lt_iff ε0).2 fun i => key _⟩
  · ext i <;> simp [ofIntPair] <;> field_simp

theorem exists_uniform_torsion_nonvanishing (h : CellAssignment Ω) {r : ℕ} (hr : 2 ≤ r) :
    ∃ j, ∀ a : V n, ∃ b : RatCharSpace n, r ^ j • b ∈ intLattice n ∧ thetaChar Ω (a + withTensor b) ≠ 0 := by
  obtain ⟨K, hCoordEq26, hRemaining2⟩ := exists_compact_fundamental_domain (n := n)
  have hAux := h.holomorphic.continuous2
  have up : ∀ {i j : ℕ} {b : RatCharSpace n}, i ≤ j → r ^ i • b ∈ intLattice n → r ^ j • b ∈ intLattice n := by
    intro i j b e hb
    rw [← Nat.sub_add_cancel e, pow_add, mul_smul]
    exact nsmul_mem hb _
  obtain ⟨j, hj⟩ := hCoordEq26.elim_directed_family_closed
    (fun j : ℕ => {a | ∀ b : RatCharSpace n, r ^ j • b ∈ intLattice n → thetaChar Ω (a + withTensor b) = 0})
    (fun j => by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun b => isClosed_iInter fun _ =>
        isClosed_eq (hAux.comp (continuous_id.add continuous_const)) continuous_const)
    (Set.disjoint_left.2 fun a _ ha => h.thetaChar_ne_zero (by
      have := Continuous.ext_on (dense_pow_torsion (n := n) hr) (hAux.comp (continuous_const_add a))
        (continuous_const (y := 0)) (by
          rintro _ ⟨b, ⟨j, hb⟩, rfl⟩
          exact Set.mem_iInter.1 ha j b hb)
      funext x
      simpa using congrFun this (x - a)))
    (directed_of_isDirected_le fun i j e a ha b hb => ha b (up e hb))
  refine ⟨j, fun a => ?_⟩
  obtain ⟨x, hx, l, rfl⟩ := hRemaining2 a
  by_contra! H
  refine Set.disjoint_left.1 hj hx fun b hb => ?_
  have := H b hb
  rw [add_right_comm, theta_add_int_lattice h] at this
  exact (mul_eq_zero.1 this).resolve_left (ex_ne_zero2 _)

theorem level_theta_eq_inv_ex_smul (h : CellAssignment Ω) (m : ℕ) (a : V n) :
    thetaLevel m Ω (remaining_condition Ω a) = (ex (m ^ 2 * (hcLe2 a.1 ⬝ᵥ remaining_condition Ω a)))⁻¹ • Transcendence.K.scaledTranslatedThetaChar m Ω a := by
  rw [h.shifted_eq_exp_smul, smul_smul, inv_mul_cancel₀ (ex_ne_zero2 _), one_smul]

theorem exists_defining_polys_level_theta (h : CellAssignment Ω) {m : ℕ} (hm : Even m) (m0 : m ≠ 0) (ι : AbelianVarietyArithmetic.AlgNumbers →+* ℂ)
    (ha : ∀ a : RatCharSpace n, ∃ (c : ℂ) (w : LayeredIndex n m → AbelianVarietyArithmetic.AlgNumbers),
      thetaLevel m Ω (remaining_condition Ω (withTensor a)) = c • fun i => ι (w i)) :
    ∃ S : Finset (MvPolynomial (Σ _ : Unit, LayeredIndex n m) AlgebraicIntegers), ∀ P : Unit → LayeredIndex n m → ℂ, (∀ j, P j ≠ 0) →
      (VanishesOnScalings (ι.comp (algebraMap AlgebraicIntegers AbelianVarietyArithmetic.AlgNumbers)) S P ↔
        ∃ u ∈ Set.univ, ∀ j, ∃ c : ℂ, P j = c • thetaLevel m Ω u) := by
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  obtain ⟨K, hCoordEq26, hRemaining2⟩ := exists_compact_fundamental_domain (n := n)
  have hThetaAnalytic : ∀ m, AnalyticOnNhd ℂ (thetaLevel m Ω) Set.univ := fun m =>
    analyticOnNhd_thetaLevel (Ω := fun _ => Ω) (z := fun z => z) isOpen_univ (fun _ _ => differentiableOn_const _)
      differentiableOn_id (fun _ _ => h) m
  have ne : ∀ m, Even m → m ≠ 0 → ∀ u, thetaLevel m Ω u ≠ 0 := fun m e e0 u => by
    obtain ⟨a, rfl⟩ := P.surjective u
    rw [hP, level_theta_eq_inv_ex_smul h]
    exact smul_ne_zero (inv_ne_zero (ex_ne_zero2 _)) (h.thetaTorsion_ne_zero e e0 a)
  have hThetaShift : ∀ m, Even m → ∀ x l, ∃ c : ℂ, thetaLevel m Ω (P (x + localShiftPoint l)) = c • thetaLevel m Ω (P x) :=
    fun m e x l => ⟨_, by rw [hP, level_theta_eq_inv_ex_smul h, h.thetaTorsion_add_lattice e, h.shifted_eq_exp_smul, smul_smul, smul_smul]⟩
  have cp : ∃ C, IsCompact C ∧ C ⊆ Set.univ ∧ ∀ u ∈ Set.univ, ∃ x ∈ C,
      (∀ _ : Unit, ∃ c : ℂ, thetaLevel m Ω u = c • thetaLevel m Ω x) ∧
        ∀ _ : Unit, ∃ c : ℂ, thetaLevel 2 Ω u = c • thetaLevel 2 Ω x :=
    ⟨P '' K, hCoordEq26.image P.continuous, Set.subset_univ _, fun u _ => by
      obtain ⟨a, rfl⟩ := P.surjective u
      obtain ⟨x, hx, l, rfl⟩ := hRemaining2 a
      exact ⟨_, ⟨x, hx, rfl⟩, fun _ => hThetaShift m hm x l, fun _ => hThetaShift 2 even_two x l⟩⟩
  obtain ⟨S, hS⟩ := MultiCone.exists_defining_polynomials_of_auxiliary (K := Unit) (J := Unit) (g := fun _ => thetaLevel 2 Ω)
    (f := fun _ => thetaLevel m Ω) ⟨isOpen_univ, isPreconnected_univ, fun _ => hThetaAnalytic 2,
      fun u _ _ => ne 2 even_two two_ne_zero u,
      cp.imp fun C k => ⟨k.1, k.2.1, fun u hu => (k.2.2 u hu).imp fun x hx => ⟨hx.1, hx.2.2⟩⟩,
      fun u _ t k => (k ()).elim fun c hc => h.eq_zero_of_fderiv_levelTwo_proportional hc⟩ (fun _ => hThetaAnalytic m)
    (fun u _ _ => ne m hm m0 u) cp
  exact VanishesOnScalings.curve_valuation_ratio_cases (fun _ => hThetaAnalytic m) (fun u _ _ => ne m hm m0 u) hS ι
    (T := P '' (withTensor '' {b : RatCharSpace n | ∃ j, 2 ^ j • b ∈ intLattice n})) (Set.subset_univ _)
    (fun g hg z y _ => congrFun (Continuous.ext_on
      (P.surjective.denseRange.dense_image P.continuous (dense_pow_torsion le_rfl))
      (continuousOn_univ.1 hg.continuousOn) continuous_const z) y) (by
      rintro _ ⟨_, ⟨a, -, rfl⟩, rfl⟩ _
      rw [hP]
      exact ha a)

theorem vanish_alg_iff_vanish_complex {I : Type} (ι : AbelianVarietyArithmetic.AlgNumbers →+* ℂ) (S : Finset (MvPolynomial (Σ _ : Unit, I) AlgebraicIntegers))
    (x : (Σ _ : Unit, I) → AbelianVarietyArithmetic.AlgNumbers) : (∀ c : AbelianVarietyArithmetic.AlgNumbers, ∀ p ∈ S,
      eval₂ (algebraMap AlgebraicIntegers AbelianVarietyArithmetic.AlgNumbers) (fun i => c * x i) p = 0) ↔
      VanishesOnScalings (ι.comp (algebraMap AlgebraicIntegers AbelianVarietyArithmetic.AlgNumbers)) S fun u i => ι (x ⟨u, i⟩) := by
  rw [VanishesOnScalings.map ι (P := fun u i => x ⟨u, i⟩)]
  exact ⟨fun k c => k (c ()), fun k c => k fun _ => c⟩

theorem theta_norm_ratio_bounded (h : CellAssignment Ω) {r : ℕ} (hr : 2 ≤ r) (ι : AbelianVarietyArithmetic.AlgNumbers →+* ℂ) {θ : RatCharSpace n → AbelianVarietyArithmetic.AlgNumbers} {c : ℂ}
    (hθ : ∀ a, thetaChar Ω (withTensor a) = c * ι (θ a)) {k : Type} [NormedField k] (e : AbelianVarietyArithmetic.AlgNumbers →+* k) :
    ThetaLevelComparison r fun a => e (θ a) := by
  obtain ⟨j, hj⟩ := exists_uniform_torsion_nonvanishing h hr
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * r ^ (j + 1) := ⟨_, rfl⟩
  have m0 : m ≠ 0 := hm ▸ mul_ne_zero two_ne_zero (pow_ne_zero _ (by omega))
  have hmEven : Even m := hm ▸ even_two_mul _
  have c0 : c ≠ 0 := by
    obtain ⟨b, -, hb⟩ := hj 0
    rw [zero_add, hθ] at hb
    exact left_ne_zero_of_mul hb
  have up : ∀ b : RatCharSpace n, r ^ (j + 1) • b ∈ intLattice n → m • b ∈ intLattice n := fun b hb => by
    rw [hm, mul_smul]; exact nsmul_mem hb _
  have hDecomp : ∀ a : RatCharSpace n, ∃ (d : ℂ) (w : LayeredIndex n m → AbelianVarietyArithmetic.AlgNumbers), d ≠ 0 ∧ (∀ i, ‖e (w i)‖ = 1) ∧
      thetaLevel m Ω (remaining_condition Ω (withTensor a)) = d • fun i => ι (w i * θ (m • a + hpq2 i)) := fun a => by
    choose w hMem115 hNotMemRange using fun i : LayeredIndex n m => exists_root_of_unity_norm_one ι e (hyPolar (hpq2 i) (m • a))
    refine ⟨_, w, mul_ne_zero (inv_ne_zero (ex_ne_zero2
      (m ^ 2 * (hcLe2 (withTensor a).1 ⬝ᵥ remaining_condition Ω (withTensor a))))) c0, hNotMemRange, ?_⟩
    rw [level_theta_eq_inv_ex_smul h, mul_smul]
    congr 1
    funext i
    simp only [Transcendence.K.scaledTranslatedThetaChar, translateWitt, Pi.smul_apply, smul_eq_mul]
    rw [← to_real_nsmul, ← to_real_torsion_rep, ← to_real_add2, hθ, sym_to_real, map_mul, hMem115]
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_ratCast]
    ring
  obtain ⟨S, hS⟩ := exists_defining_polys_level_theta h hmEven m0 ι fun a => by
    obtain ⟨d, w, -, -, k⟩ := hDecomp a
    exact ⟨d, _, k⟩
  have hRelations : ∀ x : (Σ _ : Unit, LayeredIndex n m) → AbelianVarietyArithmetic.AlgNumbers, (∀ c : AbelianVarietyArithmetic.AlgNumbers, ∀ p ∈ S,
      eval₂ (algebraMap AlgebraicIntegers AbelianVarietyArithmetic.AlgNumbers) (fun i => c * x i) p = 0) ↔
      VanishesOnScalings (ι.comp (algebraMap AlgebraicIntegers AbelianVarietyArithmetic.AlgNumbers)) S fun u i => ι (x ⟨u, i⟩) := vanish_alg_iff_vanish_complex ι S
  have nz : ∀ x : (Σ _ : Unit, LayeredIndex n m) → AbelianVarietyArithmetic.AlgNumbers, x ≠ 0 →
      ∀ u : Unit, (fun i => ι (x ⟨u, i⟩)) ≠ 0 := fun x x0 u k =>
    x0 (funext fun i => (map_eq_zero ι).1 (congrFun k i.2))
  obtain ⟨C, hC⟩ := exists_proj_coord_norm_bound e (algebraMap AlgebraicIntegers AbelianVarietyArithmetic.AlgNumbers) S (fun i => r ^ j • hpq2 i.2 ∈ intLattice n)
    fun x hx hIndexJ => by_contra fun x0 => by
      obtain ⟨u, -, k⟩ := (hS _ (nz x x0)).1 ((hRelations x).1 hx)
      obtain ⟨d, hd⟩ := k ()
      obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
      obtain ⟨a, rfl⟩ := P.surjective u
      obtain ⟨b, hbMem, hTagCapacity⟩ := hj ((m : ℝ) • a)
      obtain ⟨i, l, rfl⟩ := exists_torsion_rep_add_int m0 (up b (by rw [pow_succ', mul_smul]; exact nsmul_mem hbMem _))
      rw [to_real_add2, to_real_of_int_pair, to_real_torsion_rep, ← add_assoc, theta_add_int_lattice h] at hTagCapacity
      rw [smul_add] at hbMem
      have hCoordEq26 := congrFun hd i
      rw [hIndexJ ⟨(), i⟩ ((add_mem_cancel_right (nsmul_mem (mem_int_lattice_iff2.2 ⟨l, rfl⟩) _)).1 hbMem), map_zero, hP,
        level_theta_eq_inv_ex_smul h] at hCoordEq26
      simp only [Pi.smul_apply, smul_eq_mul, Transcendence.K.scaledTranslatedThetaChar, translateWitt, zero_eq_mul, mul_eq_zero, inv_eq_zero,
        ex_ne_zero2, right_ne_zero_of_mul hTagCapacity, or_false] at hCoordEq26
      exact nz x x0 () (by rw [hd, hCoordEq26, zero_smul])
  refine ⟨j, C, fun a b hb => ?_⟩
  obtain ⟨i, l, rfl⟩ := exists_torsion_rep_add_int m0 (up b hb)
  obtain ⟨d, w, d0, hMem115, k⟩ := hDecomp ((m : ℚ)⁻¹ • a)
  rw [← Nat.cast_smul_eq_nsmul ℚ m, smul_inv_smul₀ (Nat.cast_ne_zero.2 m0)] at k
  have x0 : (fun i : Σ _ : Unit, LayeredIndex n m => w i.2 * θ (a + hpq2 i.2)) ≠ 0 := fun z => by
    have hCoordEq26 := h.thetaTorsion_ne_zero hmEven m0 (withTensor ((m : ℚ)⁻¹ • a))
    rw [h.shifted_eq_exp_smul, k] at hCoordEq26
    refine hCoordEq26 (funext fun i => ?_)
    have : w i * θ (a + hpq2 i) = 0 := congrFun z ⟨(), i⟩
    simp only [Pi.smul_apply, this, map_zero, smul_zero, Pi.zero_apply]
  have x1 := (hS _ (nz _ x0)).2 ⟨remaining_condition Ω (withTensor ((m : ℚ)⁻¹ • a)), trivial, fun _ =>
    ⟨d⁻¹, by rw [k, inv_smul_smul₀ d0]⟩⟩
  obtain ⟨i', h1, h2, h3⟩ := hC (fun i : Σ _ : Unit, LayeredIndex n m => w i.2 * θ (a + hpq2 i.2))
    ((hRelations _).2 x1) x0 ⟨(), i⟩
  refine ⟨hpq2 i'.2, h1, (map_ne_zero e).2 (right_ne_zero_of_mul h2), ?_⟩
  simp only [map_mul, norm_mul, hMem115, one_mul] at h3
  obtain ⟨v, v1, v2⟩ := exists_root_of_unity_norm_one ι e ((l.1 ⬝ᵥ l.2 : ℤ) - hyPolar (ofIntPair l) (a + hpq2 i))
  have : θ (a + (hpq2 i + ofIntPair l)) = v * θ (a + hpq2 i) := ι.injective (mul_left_cancel₀ c0 (by
    rw [← hθ, ← add_assoc, to_real_add2, to_real_of_int_pair, theta_add_int_lattice h, hθ, map_mul, v1, ← to_real_of_int_pair, sym_to_real]
    push_cast
    ring))
  simpa only [this, map_mul, norm_mul, v2, one_mul] using h3

end Torsion5
