/- Reading edition
Combines atlas and section estimates with coordinate domination and effective form bounds
to construct a nonzero element satisfying the required valuation inequalities.
-/

import P.GeometricBounds.M.MonomialChartsAndAnalyticSectionBounds
import P.GeometricBounds.V.ValuationInputsForSolutionCounting

noncomputable section

open Set ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.MilnorWood2.Cone
open ArithmeticModel
open Hyperbolic2 (normSq2 Dominates2)

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem importedModel_nonempty {d : ℕ} (y : Fin d → K)
    [FiniteDimensional (IntermediateField.adjoin k (range y)) K] : Nonempty (ImportedModel k K) := by
  classical
  set L := IntermediateField.adjoin k (range y)
  let B := Module.finBasis L K
  let g : Fin (d + Module.finrank L K) → K := Sum.elim y (fun i => (B i : K)) ∘ finSumFinEquiv.symm
  let x : Fin (d + Module.finrank L K + 1) → K := Fin.cons 1 fun i => if g i = 0 then 1 else g i
  refine ⟨⟨_, x, rfl, fun b => ?_, ?_⟩⟩
  · refine Fin.cases one_ne_zero (fun i => ?_) b
    simp only [x, Fin.cons_succ]
    split_ifs with h
    exacts [one_ne_zero, h]
  set F := IntermediateField.adjoin k (range x)
  have hg : ∀ i, g i ∈ F := by
    intro i
    by_cases h : g i = 0
    · rw [h]; exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨i.succ, by simp [x, h]⟩
  have hy : ∀ a, y a ∈ F := fun a => by simpa [g] using hg (finSumFinEquiv (Sum.inl a))
  have hB : ∀ i, (B i : K) ∈ F := fun i => by simpa [g] using hg (finSumFinEquiv (Sum.inr i))
  have hL : L ≤ F := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; exact hy a)
  refine eq_top_iff.2 fun z _ => ?_
  rw [← B.sum_repr z]
  exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (hL (B.repr z i).2) (hB i)

private theorem adjoin_cons_zero_one_eq {d : ℕ} (w : Fin d → K) :
    IntermediateField.adjoin k (range (Fin.cons 0 (Fin.cons 1 w) : Fin (d + 2) → K)) =
      IntermediateField.adjoin k (range w) := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) (IntermediateField.adjoin_le_iff.2 ?_)
  · rintro _ ⟨a, rfl⟩
    refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun p => ?_) a) a
    · simp
    · simp
    · simpa using IntermediateField.subset_adjoin k (range w) ⟨p, rfl⟩
  · rintro _ ⟨p, rfl⟩
    exact IntermediateField.subset_adjoin _ _ ⟨p.succ.succ, by simp⟩

private def atlasGeneratorsWithExtras {d n : ℕ} {y : Fin d → K} {ι : Type} (A : MonomialChartModel k y n) (t : ι → K) :
    Fin A.M ⊕ Fin d ⊕ (Fin d × Fin d) ⊕ Fin A.N ⊕ Fin A.N ⊕ Fin A.N ⊕ (Fin A.N × Fin n) ⊕ ι → K
  | .inl i => A.w i
  | .inr (.inl i) => y i
  | .inr (.inr (.inl p)) => (y p.1 - y p.2)⁻¹
  | .inr (.inr (.inr (.inl b))) => (A.σ b)⁻¹
  | .inr (.inr (.inr (.inr (.inl b)))) => A.volume3 b
  | .inr (.inr (.inr (.inr (.inr (.inl b))))) => (A.volume3 b)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) => (A.z p.1 p.2)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))) => t i

private theorem admissible_and_extras_of_generators {d n : ℕ} {y : Fin d → K} {ι : Type} (A : MonomialChartModel k y n) (t : ι → K)
    (R : Subalgebra k K) (h : ∀ i, atlasGeneratorsWithExtras A t i ∈ R) : A.AdmissibleScale R ∧ ∀ i, t i ∈ R :=
  ⟨⟨fun i => h (.inl i), fun i => ⟨h (.inr (.inl i)), fun j => h (.inr (.inr (.inl (i, j))))⟩,
    fun b => ⟨h (.inr (.inr (.inr (.inl b)))), h (.inr (.inr (.inr (.inr (.inl b))))),
      h (.inr (.inr (.inr (.inr (.inr (.inl b)))))), fun i => h (.inr (.inr (.inr (.inr (.inr (.inr (.inl (b, i))))))))⟩⟩,
    fun i => h (.inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))))⟩

section Points
variable [Algebra k ℂ] {R : Subalgebra k K}

private theorem val_mul41 (φ : ComplexPoint R) {a b : K} (ha : a ∈ R) (hb : b ∈ R) : φ.val (a * b) = φ.val a * φ.val b := by
  simp only [ComplexPoint.val, R.mul_mem ha hb, ha, hb, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ ⟨b, hb⟩

private theorem val_pow2 (φ : ComplexPoint R) {a : K} (ha : a ∈ R) (e : ℕ) : φ.val (a ^ e) = φ.val a ^ e := by
  simp only [ComplexPoint.val, R.pow_mem ha e, ha, ↓reduceDIte]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ e

private theorem val_one2 (φ : ComplexPoint R) : φ.val (1 : K) = 1 := by
  simp only [ComplexPoint.val, R.one_mem, ↓reduceDIte]
  exact map_one (show R →ₐ[k] ℂ from φ)

private theorem val_zero2 (φ : ComplexPoint R) : φ.val (0 : K) = 0 := by
  simp only [ComplexPoint.val, R.zero_mem, ↓reduceDIte]
  exact map_zero (show R →ₐ[k] ℂ from φ)

private theorem val_ne_zero8 (φ : ComplexPoint R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) : φ.val s ≠ 0 := by
  intro h
  have := val_mul41 φ hs hs'
  rw [mul_inv_cancel₀ h0, val_one2, h, zero_mul] at this
  exact one_ne_zero this

private theorem sq_norm_eval_cons_zero_one {d : ℕ} (w : Fin d → K) (φ : ComplexPoint R) :
    normSq2 (φ.evalFamily (Fin.cons 0 (Fin.cons 1 w) : Fin (d + 2) → K)) = 1 + normSq2 (φ.evalFamily w) := by
  simp only [normSq2, ComplexPoint.evalFamily, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, val_zero2, val_one2]
  simp

end Points

private theorem scaled_coord_bound_of_domination [Algebra k ℂ] {n d d' : ℕ} {y' : Fin d' → K} {y : Fin (d + 2) → K}
    (A : MonomialChartModel k y' n) {R : Subalgebra k K} (hR : AdmissibleBounds R) (hy : ∀ a, y a ∈ R) (hw : ∀ i, A.w i ∈ R) {s : K}
    {e : ℕ} (hs : s ∈ R) (hdom : ∀ i, Dominates2 k (fun a => y a ^ e) (s * (A.w ∘ A.o) i)) :
    ∃ C : ℝ, ∀ φ : ComplexPoint R, ‖φ.val s‖ ^ 2 * (1 + normSq2 (φ.evalFamily A.affineCoordinates3)) ≤ C * normSq2 (φ.evalFamily y) ^ e := by
  choose B hB using fun i : Fin (n + 1) => hR (Fin (d + 2)) (fun a => y a ^ e) (s * A.w (A.o i))
    (fun a => R.pow_mem (hy a) e) (R.mul_mem hs (hw _)) (hdom i)
  refine ⟨(∑ i, |B i|) * (d + 2), fun φ => ?_⟩
  have hNormPowLe : normSq2 (φ.evalFamily fun a => y a ^ e) ≤ (d + 2) * normSq2 (φ.evalFamily y) ^ e := by
    calc normSq2 (φ.evalFamily fun a => y a ^ e) = ∑ a, (‖φ.val (y a)‖ ^ 2) ^ e := by
          simp only [normSq2, ComplexPoint.evalFamily, val_pow2 φ (hy _), norm_pow, ← pow_mul, mul_comm]
      _ ≤ ∑ _a : Fin (d + 2), normSq2 (φ.evalFamily y) ^ e := Finset.sum_le_sum fun a _ =>
          pow_le_pow_left₀ (by positivity) (Finset.single_le_sum (f := fun a => ‖φ.evalFamily y a‖ ^ 2)
            (fun a _ => by positivity) (Finset.mem_univ a)) e
      _ = (d + 2) * normSq2 (φ.evalFamily y) ^ e := by simp
  have hN : 0 ≤ normSq2 (φ.evalFamily fun a => y a ^ e) := Finset.sum_nonneg fun _ _ => by positivity
  have hsum : ‖φ.val s‖ ^ 2 * (1 + normSq2 (φ.evalFamily A.affineCoordinates3)) = ∑ i, ‖φ.val (s * A.w (A.o i))‖ ^ 2 := by
    simp only [val_mul41 φ hs (hw _), norm_mul, mul_pow, ← Finset.mul_sum]
    rw [Fin.sum_univ_succ, A.one, val_one2, norm_one, one_pow]
    rfl
  rw [hsum]
  calc ∑ i, ‖φ.val (s * A.w (A.o i))‖ ^ 2 ≤ ∑ i, |B i| * normSq2 (φ.evalFamily fun a => y a ^ e) :=
        Finset.sum_le_sum fun i _ => (hB i φ).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hN)
    _ = (∑ i, |B i|) * normSq2 (φ.evalFamily fun a => y a ^ e) := by rw [Finset.sum_mul]
    _ ≤ (∑ i, |B i|) * ((d + 2) * normSq2 (φ.evalFamily y) ^ e) :=
        mul_le_mul_of_nonneg_left hNormPowLe (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    _ = (∑ i, |B i|) * (d + 2) * normSq2 (φ.evalFamily y) ^ e := by ring

private theorem effective_energy_sub_alpha_of_bound [Algebra k ℂ] {n d : ℕ} {R : Subalgebra k K} (U : BranchedDomain (ComplexPoint R) n) (ξ : Fin n → K)
    (y : Fin (d + 2) → K) {s : K} {e : ℕ} {C : ℝ} (hp : U.p = ComplexPoint.evalFamily ξ) (hPullback12 : U.IsRegularFunction (ComplexPoint.val s))
    (hNonzero : U.Ω.Nonempty) (hs : ∀ φ : ComplexPoint R, φ.val s ≠ 0) (hy : ∀ φ : ComplexPoint R, 1 ≤ normSq2 (φ.evalFamily y))
    (hC : ∀ φ : ComplexPoint R, ‖φ.val s‖ ^ 2 * (1 + normSq2 (φ.evalFamily ξ)) ≤ C * normSq2 (φ.evalFamily y) ^ e) :
    U.Vojta ((e : ℝ) • energy (ComplexPoint.evalFamily y) - U.α) := by
  classical
  refine ⟨1, one_pos, U.Ω.indicator (ComplexPoint.val s), ⟨fun O σ hσ => ?_, fun x hx => indicator_of_notMem hx _, C,
    fun x hx => ?_⟩, ?_⟩
  · exact (hPullback12.1 O σ hσ).congr fun ζ hζ => by simp [Function.comp, indicator_of_mem (hσ.2.2 ζ hζ).1]
  · rw [indicator_of_mem hx]
    have hN : 0 < normSq2 (ComplexPoint.evalFamily y x) := lt_of_lt_of_le one_pos (hy x)
    have hP : 0 < 1 + normSq2 (U.p x) := by
      have : 0 ≤ normSq2 (U.p x) := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hExpEq : Real.exp ((((1 : ℕ) : ℝ) • ((e : ℝ) • energy (ComplexPoint.evalFamily y) - U.α) : ComplexPoint R → ℝ) x) =
        normSq2 (ComplexPoint.evalFamily y x) ^ e / (1 + normSq2 (U.p x)) := by
      simp only [Nat.cast_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, energy, BranchedDomain.α, one_mul]
      rw [Real.exp_sub, Real.exp_log hP, Real.exp_nat_mul, Real.exp_log hN]
    rw [hExpEq, mul_div_assoc', le_div_iff₀ hP, hp]
    exact hC x
  · obtain ⟨x, hx⟩ := hNonzero
    intro h0
    have := congr_fun h0 x
    rw [indicator_of_mem hx] at this
    exact hs x this

private theorem one_le_valuation_of_ratio_dominance (O : ValuationSubring K) {r r' : ℕ} (w₂ : Fin r → K) (w₃ : Fin r' → K)
    (l₂ : Fin r) (l₃ : Fin r') (Z : K) (h₂ : w₂ l₂ ≠ 0) (h₃ : w₃ l₃ ≠ 0) (hDataZ : Z ≠ 0)
    (hRatioMem8 : ∀ j, w₃ j / w₃ l₃ ∈ O) (hq : w₃ l₃ / w₂ l₂ / Z ∈ O)
    (hdom : ∃ l', ∀ l, O.valuation (w₂ l) ≤ O.valuation (w₃ l')) : 1 ≤ O.valuation Z := by
  obtain ⟨l', hl'⟩ := hdom
  have h₁ : O.valuation (w₂ l₂) ≤ O.valuation (w₃ l₃) := by
    refine (hl' l₂).trans ?_
    calc O.valuation (w₃ l') = O.valuation (w₃ l' / w₃ l₃) * O.valuation (w₃ l₃) := by
          rw [← map_mul, div_mul_cancel₀ _ h₃]
      _ ≤ 1 * O.valuation (w₃ l₃) := mul_le_mul_left ((O.valuation_le_one_iff _).2 (hRatioMem8 l')) _
      _ = O.valuation (w₃ l₃) := one_mul _
  have h₂ : O.valuation (w₃ l₃) ≤ O.valuation (w₃ l₃) * O.valuation Z := by
    calc O.valuation (w₃ l₃) = O.valuation (w₃ l₃ / w₂ l₂ / Z) * (O.valuation (w₂ l₂) * O.valuation Z) := by
          rw [← map_mul, ← map_mul]; congr 1; field_simp
      _ ≤ 1 * (O.valuation (w₃ l₃) * O.valuation Z) :=
          mul_le_mul' ((O.valuation_le_one_iff _).2 hq) (mul_le_mul_left h₁ _)
      _ = O.valuation (w₃ l₃) * O.valuation Z := one_mul _
  exact (le_mul_iff_one_le_right (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h₃))).1 h₂

theorem form_bound_from_atlas_and_sections : FormBoundFromAtlasAndSections := by
  intro hG hNormLe exists_glue hGroundFamily hSumAux hAdjoin hTB hFormHeight k K _ _ _ _ n E j e P D hn hfin hP
  have : CharZero k := (algebraMap k ℂ).charZero
  have := hfin
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin k (range (P.w 4))) K :=
    Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨hm, hNonzero, hdom, hAlg⟩ := hP
  obtain ⟨selector, hProductEstimate⟩ := ((hG.shiftDerivation k K n).2 D).1 P.len (P.w 4) halg
  have hExistsWitness : HasTrdeg2 k K n := ⟨_, hProductEstimate⟩
  have hNonemptyV : Nonempty (ImportedModel k K) := importedModel_nonempty (P.w 4)
  obtain ⟨A, a, l, hMemAll⟩ := hNormLe k K n P hNonemptyV hExistsWitness hNonzero hdom
  obtain ⟨c, hGlue, hGlueBound, hGlueSpec⟩ := exists_glue k K n P A a l hMemAll
  have hDetNe : base_scale_input A.D (P.w 4 ∘ selector) ≠ 0 := (((hG.shiftDerivation k K n).2 A.D).2.1 hExistsWitness _).1 hProductEstimate
  let y : Fin (P.len + 2) → K := Fin.cons 0 (Fin.cons 1 (P.w 4))
  have hAlgAdjoin : Algebra.IsAlgebraic (IntermediateField.adjoin k (range y)) K := by
    rw [adjoin_cons_zero_one_eq]; exact halg
  obtain ⟨s, e', hs, hLamSpec3⟩ := hG.hundred_le_lam k K P.len (n + 1) y (A.w ∘ A.o) (by simp [y]) hAlgAdjoin
  obtain ⟨T, hT⟩ := hAlg n A.affineCoordinates3
  let t : (Fin 5 × Fin P.len) ⊕ (Fin 5 × Fin P.len) ⊕ T ⊕ Fin 3 → K :=
    Sum.elim (fun p => P.w p.1 p.2) (Sum.elim (fun p => (P.w p.1 p.2)⁻¹)
      (Sum.elim (fun x => (x : K)) ![s, s⁻¹, (base_scale_input A.D (P.w 4 ∘ selector))⁻¹]))
  obtain ⟨R, U, hU, hu⟩ := hG.exists_derivation_adapted_chart k K _ n A.affineCoordinates3 A.D (atlasGeneratorsWithExtras A t) hNonemptyV A.basis A.dual
  obtain ⟨hRSpec, ht⟩ := admissible_and_extras_of_generators A t R hu
  have hW : ∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R := fun i l => ⟨ht (.inl (i, l)), ht (.inr (.inl (i, l)))⟩
  have hsMem : s ∈ R := ht (.inr (.inr (.inr 0)))
  have hsInv : s⁻¹ ∈ R := ht (.inr (.inr (.inr 1)))
  have hDetInvMem : (base_scale_input A.D (P.w 4 ∘ selector))⁻¹ ∈ R := ht (.inr (.inr (.inr 2)))
  obtain ⟨⟨B, hMeasure, hDetSizeLe⟩, hGenAux, hLowerBound⟩ :=
    hT A.D R U hU A.basis (fun x hx => ht (.inr (.inr (.inl ⟨x, hx⟩)))) hW
  have hMainApp := hTB k K n c P A a l R U hMemAll hGlue hGlueBound hGlueSpec hRSpec hW hU hm B hn hMeasure hDetSizeLe hGenAux
  have hyR : ∀ i, y i ∈ R := fun i => Fin.cases (by simp [y]) (fun i => Fin.cases (by simp [y])
    (fun p => by simpa [y] using (hW 4 p).1) i) i
  obtain ⟨C, hC⟩ := scaled_coord_bound_of_domination A hU.bounds2 hyR hRSpec.1 hsMem hLamSpec3
  have hNormNonneg : ∀ φ : ComplexPoint R, 0 ≤ normSq2 (φ.evalFamily (P.w 4)) := fun φ => Finset.sum_nonneg fun _ _ => by positivity
  have hLogEq : energy (ComplexPoint.evalFamily (R := R) y) = P.logOneAddNormSq := funext fun φ => by
    exact congrArg Real.log (sq_norm_eval_cons_zero_one (P.w 4) φ)
  have hTargetMem : U.Vojta ((e' : ℝ) • P.logOneAddNormSq - U.α) := hLogEq ▸ effective_energy_sub_alpha_of_bound U A.affineCoordinates3 y hU.proj (hU.hData27 s hsMem)
    hU.regular8.2.nonempty (fun φ => val_ne_zero8 φ hsMem hsInv hs)
    (fun φ => by rw [sq_norm_eval_cons_zero_one (P.w 4) φ]; linarith [hNormNonneg φ]) hC
  have hLeZero : U.Le 0 P.logOneAddNormSq := ⟨0, fun φ _ => by
    simp only [Pi.zero_apply, add_zero, RepresentsUpperLevels.logOneAddNormSq]; exact Real.log_nonneg (by linarith [hNormNonneg φ])⟩
  set M := j * P.m + e * E with hM
  have hm' : (P.m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have htarget : target A P a U c M j e 1 =
      (M : ℝ) • (weightedLogNorm A U c (monomialVolumeRatio A a) - P.ψ) + (e : ℝ) • ((E : ℝ) • P.ψ - P.logNormSq 4) + P.logOneAddNormSq := by
    funext φ
    simp only [target, RepresentsUpperLevels.ψ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hM]
    push_cast
    field_simp
    ring
  have hTargetOne : U.Vojta (target A P a U c M j e 1) := by
    rw [htarget]; exact hSumAux n e' M e (ComplexPoint R) U _ _ _ hU.regular8 hMainApp.1 hLowerBound hLeZero hTargetMem
  have hind := (hG.projection k K n R U A.affineCoordinates3 (P.w 4 ∘ selector) A.D hU (fun i => (hW 4 _).1) hDetNe hDetInvMem).1
  obtain ⟨g, hg, hg0⟩ := hAdjoin n P.len (ComplexPoint R) U (fun i => ComplexPoint.val (P.w 4 i)) selector _ hU.regular8
    (fun i => hU.hData27 _ (hW 4 i).1) hind (hMainApp.2 M j e 1).1 hTargetOne
  have hTargetBound2 : target A P a U c M j e 1 + ((n : ℝ) + 1) •
      (fun φ => Real.log (1 + exists_lattice_matrix_factorization (fun i => ComplexPoint.val (P.w 4 i)) φ)) = target A P a U c M j e (n + 2) := by
    funext φ
    have hWitness : (fun i => ComplexPoint.val (P.w 4 i) φ) = ComplexPoint.evalFamily (P.w 4) φ := rfl
    simp only [target, RepresentsUpperLevels.logOneAddNormSq, exists_lattice_matrix_factorization, hWitness, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hTargetBound2] at hg
  obtain ⟨f, hf, hfSpec⟩ := hFormHeight k K n c P A a l R U hMemAll hGlue hGlueBound hGlueSpec hRSpec hW hU hm (M + 1) j e (n + 2)
    ⟨g, (hMainApp.2 M j e (n + 2)).2 hg, hg0⟩
  obtain ⟨cc, hcc, hlv⟩ := ((hG.shiftDerivation k K n).2 A.D).2.2 D
  refine ⟨f * cc ^ (M + 1), mul_ne_zero hf (pow_ne_zero _ hcc), fun O hO => ?_⟩
  obtain ⟨hGlueFirst, hGlueSecond⟩ := hGlue.1 O hO
  have hz := fun i => (A.chart2 hGlueFirst).2.mem i
  obtain ⟨u, hu1, hu2⟩ := hGroundFamily k K n (A.z hGlueFirst) (a hGlueFirst) A.D O (fun i => ⟨hGlueSecond _ (hz i).1, (hz i).2⟩)
  refine ⟨u, fun hd => hu1 ?_, fun hFirstArg hB1 hThirdArg hRelMass p => ?_⟩
  · obtain ⟨hl, -, hq, -⟩ := hMemAll hGlueFirst
    exact one_le_valuation_of_ratio_dominance O (P.w 2) (P.w 3) (l hGlueFirst 2) (l hGlueFirst 3) _ (hl 2).1 (hl 3).1
      (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hz i).2) (fun j => hGlueSecond _ ((hl 3).2 j)) (hGlueSecond _ hq) hd
  · obtain ⟨l', hl'⟩ := hfSpec O hGlueFirst hGlueSecond hFirstArg hB1 hThirdArg hRelMass p
    refine ⟨l', ?_⟩
    have hWitness : O.valuation (monomialVolumeRatio A a hGlueFirst) = O.valuation (placeVolumeSum A.D u) := hu2.symm
    calc O.valuation (P.w 0 hRelMass ^ j * P.w 4 p ^ e * (f * cc ^ (M + 1)))
        = O.valuation (P.w 0 hRelMass ^ j * P.w 4 p ^ e * f) * O.valuation cc ^ (M + 1) := by
          rw [← mul_assoc, map_mul, map_pow]
      _ ≤ O.valuation (P.w 1 l') ^ j * hFirstArg ^ (n + 2) * O.valuation (monomialVolumeRatio A a hGlueFirst) ^ (M + 1) *
          O.valuation cc ^ (M + 1) := mul_le_mul_left hl' _
      _ = O.valuation (P.w 1 l') ^ j * hFirstArg ^ (n + 2) * O.valuation (placeVolumeSum D u) ^ (M + 1) := by
          rw [hlv u, hWitness, map_mul, mul_pow, mul_assoc, mul_comm (O.valuation cc ^ (M + 1))]

end ArithmeticCore.MilnorWood2.Cone
