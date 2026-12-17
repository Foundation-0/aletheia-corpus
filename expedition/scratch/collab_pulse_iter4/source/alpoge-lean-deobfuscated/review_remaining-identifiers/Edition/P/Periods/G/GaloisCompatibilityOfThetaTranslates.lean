/- Reading edition
Uses rational symplectic pairing identities and lattice translation laws to construct
compatible conjugates of theta functions indexed by half-lattice characteristics under
complex field automorphisms.
-/

import P.Periods.S.SemilinearGaloisActionOnThetaSections
import P.AdditionalResults.T.ThetaReindexingAndArithmeticTransport
import P.AdditionalResults.R.RationalTorusTorsionBound

namespace PeriodLatticeRealization

open Transcendence.K Torsion5 Matrix Filter

variable {g : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : V (Fin g) → ℂ} {a a' l t : RatCharSpace (Fin g)} {n : ℕ}

abbrev RatTorsionQuotient (g : ℕ) : Type := RatCharSpace (Fin g) ⧸ intLattice (Fin g)

def ConjugatesThetaValues (σ : RingAut ℂ) (u : AddMonoid.End (RatTorsionQuotient g)) (F F' : V (Fin g) → ℂ) : Prop :=
  ∀ n ≠ 0, ∀ a a', n • a ∈ intLattice _ → HasLabelSymmetry u (2 * n) a a' → σ (F (withTensor a)) = F' (withTensor a')

def PreservesWeilPairing (σ : RingAut ℂ) (u : AddMonoid.End (RatTorsionQuotient g)) : Prop :=
  ∀ n ≠ 0, ∀ a a' b b', n • a ∈ intLattice _ → n • b ∈ intLattice _ → HasLabelSymmetry u (2 * n) a a' → HasLabelSymmetry u (2 * n) b b' →
    σ (ex (hyPolar a b : ℚ)) = ex (hyPolar a' b' : ℚ)

theorem HasLabelSymmetry.nsmul_mem_intLattice {u : AddMonoid.End (RatTorsionQuotient g)} {m : ℕ} (h : HasLabelSymmetry u m a a') (m₀ : m ≠ 0)
    (ha : n • a ∈ intLattice _) : n • a' ∈ intLattice _ := by
  have k : ∀ x : RatCharSpace (Fin g), (n * m) • (((m : ℚ)⁻¹ • x : RatCharSpace (Fin g)) : RatTorsionQuotient g) = (n • x : RatCharSpace (Fin g)) := fun x => by
    rw [← QuotientAddGroup.mk_nsmul, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ m, smul_inv_smul₀ (Nat.cast_ne_zero.2 m₀)]
  rw [← QuotientAddGroup.eq_zero_iff, ← k, ← show _ = _ from h, ← map_nsmul, k,
    (QuotientAddGroup.eq_zero_iff _).2 ha, map_zero]

theorem exists_labelSymmetry_image (u : AddMonoid.End (RatTorsionQuotient g)) (n₀ : n ≠ 0) (a : RatCharSpace (Fin g)) : ∃ a', HasLabelSymmetry u n a a' := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (u ((n : ℚ)⁻¹ • a : RatCharSpace (Fin g)))
  exact ⟨(n : ℚ) • x, by rw [HasLabelSymmetry, inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀), hx]⟩

private theorem complex_sym_eq_rat_symp (a b : RatCharSpace (Fin g)) : ((sym (withTensor a) (withTensor b) : ℝ) : ℂ) = (hyPolar a b : ℚ) := by
  simp [sym, hyPolar, withTensor, dotProduct]

private theorem two_smul_withTensor (a : RatCharSpace (Fin g)) : ((2 : ℕ) : ℝ) • withTensor a = withTensor (2 • a) := by
  ext <;> simp [withTensor]

private theorem ratSymp_nsmul_nsmul (c d : ℕ) (a b : RatCharSpace (Fin g)) : hyPolar (c • a) (d • b) = c * d * hyPolar a b := by
  simp only [hyPolar, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  ring

private theorem rat_symp_skew (a b : RatCharSpace (Fin g)) : hyPolar a b = -hyPolar b a := by
  simp [hyPolar, dotProduct_comm]

private theorem ex_eq_of_add_two_mul_int {x y : ℚ} (z : ℤ) (h : x = y + 2 * z) : ex x = ex y := by
  rw [h, Rat.cast_add, ex_add2, show ((2 * z : ℚ) : ℂ) = 2 * z by push_cast; rfl, ex_two_mul_int, mul_one]

private theorem translate_witt_comp_rat (a b : RatCharSpace (Fin g)) (F : V (Fin g) → ℂ) :
    translateWitt 1 (withTensor a) (translateWitt 1 (withTensor b) F) = ex (hyPolar b a : ℚ) • translateWitt 1 (withTensor (a + b)) F := by
  rw [translate_translate2, Jacobian2.withTensor_add, complex_sym_eq_rat_symp, Complex.ofReal_one, one_mul]

private theorem translate_lattice_eq_self (h : Jacobian2.IsThetaInvariantUpToSign Ω (intLattice _) F) (hl : l ∈ intLattice _) : translateWitt 1 (withTensor (2 • l)) F = F := by
  obtain ⟨ε, e, k⟩ := h.2 l hl
  have : translateWitt 1 (withTensor l) (ε • F) = ε • translateWitt 1 (withTensor l) F := funext fun _ => mul_left_comm _ _ _
  have z : hyPolar l l = 0 := by linarith [rat_symp_skew l l]
  rw [two_nsmul, ← one_smul ℂ (translateWitt _ _ _), ← ex_zero2, ← Rat.cast_zero, ← z, ← translate_witt_comp_rat, k, this, k, smul_smul, ← sq,
    e, one_smul]

private theorem isLatticeSection_translate_scale_two (hPos22 : CellAssignment Ω) (h : Jacobian2.IsThetaInvariantUpToSign Ω (intLattice _) F) (ht : 2 • t ∈ intLattice _) :
    IsLatticeSection Ω (intLattice _) (2 ^ 2) fun x => translateWitt 1 (withTensor t) F (((2 : ℕ) : ℝ) • x) := by
  refine ⟨?_, fun l hl => funext fun x => ?_⟩
  · obtain ⟨f, d, hf⟩ := h.1.translateWitt hPos22 (withTensor t)
    refine ⟨fun z => f ((2 : ℂ) • z), by fun_prop, fun x => ?_⟩
    have c : ∀ y : Fin g → ℝ, hcLe2 (((2 : ℕ) : ℝ) • y) = (2 : ℂ) • hcLe2 y := fun y => funext fun i => by simp [hcLe2]
    have p : remaining_condition Ω (((2 : ℕ) : ℝ) • x) = (2 : ℂ) • remaining_condition Ω x := by
      rw [remaining_condition, remaining_condition, Prod.smul_fst, Prod.smul_snd, c, c, mulVec_smul, smul_add]
    beta_reduce
    rw [hf, p, Prod.smul_fst, c, smul_dotProduct, dotProduct_smul]
    congr 2
    simp only [smul_eq_mul]
    push_cast
    ring
  · obtain ⟨s, -, hs, -⟩ := RationalLattice.lattice_pairing_and_dot_integral ht hl
    have : translateWitt 1 (withTensor (2 • l)) (translateWitt 1 (withTensor t) F) = translateWitt 1 (withTensor t) F := by
      conv_rhs => rw [← translate_lattice_eq_self h hl]
      rw [translate_witt_comp_rat, translate_witt_comp_rat, add_comm, ex_eq_of_add_two_mul_int s]
      have a := ratSymp_nsmul_nsmul 2 1 t l
      have b := ratSymp_nsmul_nsmul 1 2 t l
      rw [one_smul] at a b
      rw [rat_symp_skew (2 • l), ← hs, a, b]
      push_cast
      ring
    conv_rhs => rw [← this]
    rw [translateWitt, translateWitt, translateWitt, translateWitt, smul_add, two_smul_withTensor]
    congr 2
    rw [← two_smul_withTensor]
    simp only [sym, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    ring

private theorem exists_labelSymmetry_of_lattice_maps (U : ℕ → RatCharSpace (Fin g) →ₗ[ℚ] RatCharSpace (Fin g)) (hU : ∀ N, ∀ l ∈ intLattice _, U N l ∈ intLattice _) :
    ∃ u : AddMonoid.End (RatTorsionQuotient g), ∀ n ≠ 0, ∀ a a', HasLabelSymmetry u n a a' →
      ∀ᶠ N in hyperfilter ℕ, ∃ l ∈ intLattice _, a' = U N a + n • l := by
  let W (N) : RatTorsionQuotient g →+ RatTorsionQuotient g := QuotientAddGroup.map _ _ (U N).toAddMonoidHom (hU N)
  choose u hu using fun y : RatTorsionQuotient g => show ∃ z, ∀ᶠ N in hyperfilter ℕ, W N y = z by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨m, m₀, hm⟩ := RationalLattice.exists_int_matrix_multiple a
    obtain ⟨z, -, hz⟩ := ((hyperfilter ℕ).eventually_exists_mem_iff (P := fun z N => W N a = z)
      (diagonalEqualizer.stepFiber.quotient_torsion_finite_and_card_le (g := g) m₀).1).1 (.of_forall fun N => ⟨_, show m • W N a = 0 by
        rw [← map_nsmul, ← QuotientAddGroup.mk_nsmul, (QuotientAddGroup.eq_zero_iff _).2 hm, map_zero], rfl⟩)
    exact ⟨z, hz⟩
  refine ⟨AddMonoidHom.mk' u fun x y => ?_, fun n n₀ a a' h => (hu ((n : ℚ)⁻¹ • a : RatCharSpace (Fin g))).mono fun N k => ?_⟩
  · obtain ⟨N, p, q, r⟩ := ((hu x).and ((hu y).and (hu (x + y)))).exists
    rw [← p, ← q, ← r, map_add]
  · refine ⟨_, QuotientAddGroup.eq_iff_sub_mem.1 (k.trans h).symm, ?_⟩
    change _ = _ + n • (_ - U N _)
    rw [map_smul, ← smul_sub, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀), add_sub_cancel]

theorem exists_galois_conjugate_section (hPos22 : CellAssignment Ω) (σ : RingAut ℂ) : ∃ Ω' u, CellAssignment Ω' ∧ PreservesWeilPairing σ u ∧ ∀ t, 2 • t ∈ intLattice _ →
    ∃ F', IsLatticeSection Ω' (intLattice _) (2 ^ 2) F' ∧ ConjugatesThetaValues σ u (scaledTranslatedTheta Ω 2 t) F' := by
  obtain ⟨Ω', F, s, sec, k⟩ := diagonalEqualizer.exists_conjugate_theta_data hPos22 σ
  choose U keep hU using fun N : ℕ => k N.factorial N.factorial_ne_zero
  obtain ⟨u, hu⟩ := exists_labelSymmetry_of_lattice_maps U keep
  have deep : ∀ a : RatCharSpace (Fin g), ∀ᶠ N : ℕ in hyperfilter ℕ, N.factorial • a ∈ intLattice _ := fun a => by
    obtain ⟨m, m₀, hm⟩ := RationalLattice.exists_int_matrix_multiple a
    refine Nat.hyperfilter_le_atTop ((eventually_ge_atTop m).mono fun N h => ?_)
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero m₀) h
    rw [hc, mul_nsmul]
    exact nsmul_mem hm c
  have int : ∀ N {n : ℕ} {a l}, n • a ∈ intLattice _ → l ∈ intLattice _ → ∃ z : ℤ, hyPolar ((2 * n) • l) (U N a) = 2 * z := by
    intro N n a l ha hl
    obtain ⟨z, -, hz, -⟩ := RationalLattice.lattice_pairing_and_dot_integral hl (keep N _ ha)
    refine ⟨z, ?_⟩
    rw [← hz, map_nsmul, ← one_smul ℕ (U N a), ratSymp_nsmul_nsmul, one_smul, ← one_smul ℕ l, ratSymp_nsmul_nsmul, one_smul]
    push_cast
    ring
  refine ⟨Ω', u, s, fun n n₀ a a' b b' ha hb p q => ?_, fun t ht => ?_⟩
  · obtain ⟨N, ⟨⟨l, hl, rfl⟩, m, hm, rfl⟩, d, d'⟩ := (((hu _ (by positivity) _ _ p).and
      (hu _ (by positivity) _ _ q)).and ((deep a).and (deep b))).exists
    obtain ⟨x, hx⟩ := int N hb hl
    obtain ⟨y, hy⟩ := int N ha hm
    obtain ⟨z, -, hz, -⟩ := RationalLattice.lattice_pairing_and_dot_integral hl hm
    have w := ratSymp_nsmul_nsmul (2 * n) (2 * n) l m
    rw [(hU N a d).2 b d', eq_comm]
    refine ex_eq_of_add_two_mul_int (x - y + 2 * n * n * z) ?_
    rw [rat_symp_skew] at hy
    simp only [TwistedTheta.rat_symp_eq_bilin, map_add, LinearMap.add_apply] at hx hy hz w ⊢
    push_cast at w ⊢
    rw [w, hx, hz]
    linear_combination -hy
  obtain ⟨t', p⟩ := exists_labelSymmetry_image u (n := 2 * 2) (by decide) t
  have form := isLatticeSection_translate_scale_two s sec (p.nsmul_mem_intLattice (by decide) ht)
  refine ⟨_, form, fun n n₀ a a' ha q => ?_⟩
  obtain ⟨N, ⟨⟨l, hl, rfl⟩, m, hm, rfl⟩, d, d', d''⟩ := (((hu _ (by decide) _ _ p).and
    (hu _ (by positivity) _ _ q)).and ((deep t).and ((deep (2 • a)).and (deep (2 • a + t))))).exists
  obtain ⟨x, hx⟩ := int N ht hl
  obtain ⟨y, hy⟩ := int N ha hm
  have shift := congrFun (form.2 _ (nsmul_mem hm (2 * n))) (withTensor (U N a))
  rw [translateWitt, complex_sym_eq_rat_symp, hy, show ex (((2 ^ 2 : ℕ) : ℝ) * ((2 * y : ℚ) : ℂ)) = 1 from
    (congrArg ex (by push_cast; ring)).trans (ex_two_mul_int (4 * y)), one_mul, ← Jacobian2.withTensor_add] at shift
  have move := translate_witt_comp_rat (U N t) ((2 * 2) • l) F
  rw [ex_eq_of_add_two_mul_int (y := 0) x (by rw [hx, zero_add]), Rat.cast_zero, ex_zero2, one_smul, mul_smul,
    translate_lattice_eq_self sec (nsmul_mem hl 2), ← mul_smul] at move
  rw [shift, ← move, scaledTranslatedTheta, two_smul_withTensor, two_smul_withTensor, translateWitt, translateWitt, complex_sym_eq_rat_symp, complex_sym_eq_rat_symp, Complex.ofReal_one, one_mul, one_mul,
    ← Jacobian2.withTensor_add, ← Jacobian2.withTensor_add, map_mul, (hU N t d).2 _ d', (hU N _ d'').1, map_add, map_nsmul]

end PeriodLatticeRealization
