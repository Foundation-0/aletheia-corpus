module

public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.ZeroSets.Statement
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Funext

public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Polynomial Filter Topology

private theorem eval_norm_le_growth {d : ℕ} (p : MvPolynomial (Fin d) ℂ) :
    ∃ (K : ℝ) (e : ℕ), 0 ≤ K ∧
      ∀ s : Fin d → ℂ, ‖MvPolynomial.eval s p‖ ≤ K * (1 + ‖s‖) ^ e := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨‖a‖, 0, norm_nonneg _, fun s => by simp⟩
  | add p q hp hq =>
    obtain ⟨K₁, e₁, hK₁, h₁⟩ := hp
    obtain ⟨K₂, e₂, hK₂, h₂⟩ := hq
    refine ⟨K₁ + K₂, e₁ + e₂, add_nonneg hK₁ hK₂, fun s => ?_⟩
    have hs : (1 : ℝ) ≤ 1 + ‖s‖ := le_add_of_nonneg_right (norm_nonneg s)
    have k₁ : (1 + ‖s‖) ^ e₁ ≤ (1 + ‖s‖) ^ (e₁ + e₂) := pow_le_pow_right₀ hs (by omega)
    have k₂ : (1 + ‖s‖) ^ e₂ ≤ (1 + ‖s‖) ^ (e₁ + e₂) := pow_le_pow_right₀ hs (by omega)
    calc ‖MvPolynomial.eval s (p + q)‖
        ≤ ‖MvPolynomial.eval s p‖ + ‖MvPolynomial.eval s q‖ := by
          rw [map_add]; exact norm_add_le _ _
      _ ≤ K₁ * (1 + ‖s‖) ^ e₁ + K₂ * (1 + ‖s‖) ^ e₂ := add_le_add (h₁ s) (h₂ s)
      _ ≤ K₁ * (1 + ‖s‖) ^ (e₁ + e₂) + K₂ * (1 + ‖s‖) ^ (e₁ + e₂) :=
          add_le_add (mul_le_mul_of_nonneg_left k₁ hK₁) (mul_le_mul_of_nonneg_left k₂ hK₂)
      _ = (K₁ + K₂) * (1 + ‖s‖) ^ (e₁ + e₂) := by ring
  | mul_X p i hp =>
    obtain ⟨K, e, hK, h⟩ := hp
    refine ⟨K, e + 1, hK, fun s => ?_⟩
    have hsi : ‖s i‖ ≤ 1 + ‖s‖ :=
      (norm_le_pi_norm s i).trans (le_add_of_nonneg_left zero_le_one)
    calc ‖MvPolynomial.eval s (p * MvPolynomial.X i)‖
        = ‖MvPolynomial.eval s p‖ * ‖s i‖ := by simp
      _ ≤ K * (1 + ‖s‖) ^ e * (1 + ‖s‖) :=
          mul_le_mul (h s) hsi (norm_nonneg _) (by positivity)
      _ = K * (1 + ‖s‖) ^ (e + 1) := by ring

private theorem norm_root_le_of_monic {p : ℂ[X]} (hp : p.Monic) {y : ℂ} (hy : p.IsRoot y) :
    ‖y‖ ≤ 1 + ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ := by
  have hb : Polynomial.cauchyBound p ≤ 1 + ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖₊ := by
    rw [Polynomial.cauchyBound, hp.leadingCoeff, nnnorm_one, div_one, add_comm]
    gcongr
    exact Finset.sup_le fun i hi =>
      Finset.single_le_sum (f := fun i => ‖p.coeff i‖₊) (fun _ _ => by positivity) hi
  have h := NNReal.coe_le_coe.mpr ((hy.norm_lt_cauchyBound hp.ne_zero).le.trans hb)
  simpa using h

private theorem rootBound_growth {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    ∃ (K : ℝ) (e : ℕ), 0 ≤ K ∧ ∀ s : Fin d → ℂ,
      1 + ∑ i ∈ Finset.range F.natDegree, ‖MvPolynomial.eval s (F.coeff i)‖ ≤
        K * (1 + ‖s‖) ^ e := by
  choose K e hK h using fun i => eval_norm_le_growth (F.coeff i)
  refine ⟨1 + ∑ i ∈ Finset.range F.natDegree, K i, ∑ i ∈ Finset.range F.natDegree, e i,
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => hK i), fun s => ?_⟩
  have hs : (1 : ℝ) ≤ 1 + ‖s‖ := le_add_of_nonneg_right (norm_nonneg s)
  have hE : ∀ i ∈ Finset.range F.natDegree,
      (1 + ‖s‖) ^ e i ≤ (1 + ‖s‖) ^ (∑ i ∈ Finset.range F.natDegree, e i) := fun i hi =>
    pow_le_pow_right₀ hs (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)
  have h1 : (1 : ℝ) ≤ (1 + ‖s‖) ^ (∑ i ∈ Finset.range F.natDegree, e i) := one_le_pow₀ hs
  have h2 : ∑ i ∈ Finset.range F.natDegree, ‖MvPolynomial.eval s (F.coeff i)‖ ≤
      (∑ i ∈ Finset.range F.natDegree, K i) *
        (1 + ‖s‖) ^ (∑ i ∈ Finset.range F.natDegree, e i) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi =>
      (h i s).trans (mul_le_mul_of_nonneg_left (hE i hi) (hK i))
  rw [add_mul, one_mul]
  exact add_le_add h1 h2

private theorem evalPair_eq_sum {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y : ℂ) :
    evalPair F s y =
      ∑ i ∈ Finset.range (F.natDegree + 1), MvPolynomial.eval s (F.coeff i) * y ^ i := by
  rw [evalPair, eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le)]
  simp only [coeff_map]

private theorem contDiff_evalPair {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    ContDiff ℂ 1 (fun p : (Fin d → ℂ) × ℂ => evalPair F p.1 p.2) := by
  simp only [evalPair_eq_sum]
  refine ContDiff.sum fun i _ => ContDiff.mul ?_ (contDiff_snd.pow i)
  have h : ContDiff ℂ 1 (fun s : Fin d → ℂ => MvPolynomial.eval s (F.coeff i)) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      (AnalyticOnNhd.eval_mvPolynomial (F.coeff i) x (Set.mem_univ x)).contDiffAt
  exact h.comp contDiff_fst

private theorem exists_root_branch {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s₀ : Fin d → ℂ) (y₀ : ℂ) (h₀ : evalPair F s₀ y₀ = 0)
    (hder : ((F.map (MvPolynomial.eval s₀)).derivative).eval y₀ ≠ 0) :
    ∃ g : (Fin d → ℂ) → ℂ, g s₀ = y₀ ∧ DifferentiableAt ℂ g s₀ ∧
      ∀ᶠ s in 𝓝 s₀, evalPair F s (g s) = 0 := by
  set G : (Fin d → ℂ) × ℂ → ℂ := fun p => evalPair F p.1 p.2 with hGdef
  set Φ : (Fin d → ℂ) × ℂ → (Fin d → ℂ) × ℂ := fun p => (p.1, G p) with hΦdef
  have hGc : ContDiff ℂ 1 G := contDiff_evalPair F
  have hΦc : ContDiffAt ℂ 1 Φ (s₀, y₀) := (contDiff_fst.prodMk hGc).contDiffAt
  have hGd : HasFDerivAt G (fderiv ℂ G (s₀, y₀)) (s₀, y₀) :=
    (hGc.differentiable one_ne_zero _).hasFDerivAt
  set L : ((Fin d → ℂ) × ℂ) →L[ℂ] ((Fin d → ℂ) × ℂ) :=
    (ContinuousLinearMap.fst ℂ (Fin d → ℂ) ℂ).prod (fderiv ℂ G (s₀, y₀)) with hLdef
  have hΦd : HasFDerivAt Φ L (s₀, y₀) := hasFDerivAt_fst.prodMk hGd
  have hline : fderiv ℂ G (s₀, y₀) (0, 1) =
      ((F.map (MvPolynomial.eval s₀)).derivative).eval y₀ := by
    have h1 : HasFDerivAt (fun y : ℂ => G (s₀, y))
        ((fderiv ℂ G (s₀, y₀)).comp (ContinuousLinearMap.inr ℂ (Fin d → ℂ) ℂ)) y₀ :=
      hGd.comp y₀ (hasFDerivAt_prodMk_right s₀ y₀)
    have h2 : HasDerivAt (fun y : ℂ => G (s₀, y))
        (((F.map (MvPolynomial.eval s₀)).derivative).eval y₀) y₀ :=
      Polynomial.hasDerivAt (F.map (MvPolynomial.eval s₀)) y₀
    have := h1.hasDerivAt.unique h2
    simpa using this
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun v hv => ?_
    obtain ⟨u, w⟩ := v
    have hu : u = 0 := by simpa [hLdef] using congrArg Prod.fst hv
    subst hu
    have h2 : fderiv ℂ G (s₀, y₀) (0, w) = 0 := by simpa [hLdef] using congrArg Prod.snd hv
    have hw : ((0 : Fin d → ℂ), w) = w • ((0 : Fin d → ℂ), (1 : ℂ)) := by simp
    rw [hw, map_smul, hline, smul_eq_mul] at h2
    have : w = 0 := (mul_eq_zero.mp h2).resolve_right hder
    simp [this]
  let f' : ((Fin d → ℂ) × ℂ) ≃L[ℂ] ((Fin d → ℂ) × ℂ) :=
    (LinearEquiv.ofInjectiveEndo (L : ((Fin d → ℂ) × ℂ) →ₗ[ℂ] ((Fin d → ℂ) × ℂ))
      hinj).toContinuousLinearEquiv
  have hf' : (f' : ((Fin d → ℂ) × ℂ) →L[ℂ] ((Fin d → ℂ) × ℂ)) = L := by
    ext v <;> rfl
  have hs : HasStrictFDerivAt Φ (f' : ((Fin d → ℂ) × ℂ) →L[ℂ] ((Fin d → ℂ) × ℂ)) (s₀, y₀) :=
    hΦc.hasStrictFDerivAt' (hf' ▸ hΦd) one_ne_zero
  have hΦ0 : Φ (s₀, y₀) = (s₀, 0) := by simp [hΦdef, hGdef, h₀]
  have himg := hs.localInverse_apply_image
  have hder' := hs.to_localInverse
  have hev := hs.eventually_right_inverse
  rw [hΦ0] at himg hder' hev
  refine ⟨fun s => (hs.localInverse Φ f' (s₀, y₀) (s, 0)).2, by simp [himg], ?_, ?_⟩
  · have hin : DifferentiableAt ℂ (fun s : Fin d → ℂ => (s, (0 : ℂ))) s₀ :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    exact (hder'.differentiableAt.comp s₀ hin).snd
  · have ht : Tendsto (fun s : Fin d → ℂ => (s, (0 : ℂ))) (𝓝 s₀) (𝓝 (s₀, 0)) :=
      (continuous_id.prodMk continuous_const).tendsto s₀
    filter_upwards [ht.eventually hev] with s hs'
    have h1 := congrArg Prod.fst hs'
    have h2 := congrArg Prod.snd hs'
    simp only [hΦdef, hGdef] at h1 h2
    rw [h1] at h2
    exact h2

private def rootsIn {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (u : Set ((Fin d → ℂ) × ℂ)) (s : Fin d → ℂ) : Finset ℂ :=
  open scoped Classical in
  (F.map (MvPolynomial.eval s)).roots.toFinset.filter fun y => (s, y) ∈ u

private def factorIn {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (u : Set ((Fin d → ℂ) × ℂ)) (s : Fin d → ℂ) : ℂ[X] :=
  ∏ y ∈ rootsIn F u s, (X - C y)

private theorem card_roots_fibre {d : ℕ} {F : Polynomial (MvPolynomial (Fin d) ℂ)}
    {D : MvPolynomial (Fin d) ℂ} (hmon : F.Monic)
    (hsep : ∀ s : Fin d → ℂ, MvPolynomial.eval s D ≠ 0 → (F.map (MvPolynomial.eval s)).Separable)
    (s : Fin d → ℂ) (hs : MvPolynomial.eval s D ≠ 0) :
    (F.map (MvPolynomial.eval s)).roots.toFinset.card = F.natDegree := by
  rw [Multiset.toFinset_card_of_nodup (nodup_roots (hsep s hs)),
    IsAlgClosed.card_roots_eq_natDegree, hmon.natDegree_map]

private theorem differentiableAt_coeff_prod {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (I : Finset ℂ) (a : ℂ → E → ℂ) {s₀ : E}
    (ha : ∀ y ∈ I, DifferentiableAt ℂ (a y) s₀) (j : ℕ) :
    DifferentiableAt ℂ (fun s => (∏ y ∈ I, (X - C (a y s))).coeff j) s₀ := by
  classical
  induction I using Finset.induction_on generalizing j with
  | empty => simp only [Finset.prod_empty]; exact differentiableAt_const _
  | @insert y I hy ih =>
    have ih' := fun j => ih (fun z hz => ha z (Finset.mem_insert_of_mem hz)) j
    have hay := ha y (Finset.mem_insert_self y I)
    simp only [Finset.prod_insert hy]
    cases j with
    | zero =>
      simp only [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub]
      exact (hay.fun_mul (ih' 0)).fun_neg
    | succ j =>
      simp only [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
      exact (ih' j).fun_sub (hay.fun_mul (ih' (j + 1)))

private theorem local_branches {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (D : MvPolynomial (Fin d) ℂ) (hmon : F.Monic)
    (hsep : ∀ s : Fin d → ℂ, MvPolynomial.eval s D ≠ 0 → (F.map (MvPolynomial.eval s)).Separable)
    (u v : Set ((Fin d → ℂ) × ℂ)) (hu : IsOpen u) (hv : IsOpen v)
    (hcov : {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 D ≠ 0 ∧ evalPair F p.1 p.2 = 0} ⊆ u ∪ v)
    (hdis : ∀ p : (Fin d → ℂ) × ℂ, MvPolynomial.eval p.1 D ≠ 0 → evalPair F p.1 p.2 = 0 →
      p ∈ u → p ∉ v)
    (s₀ : Fin d → ℂ) (hs₀ : MvPolynomial.eval s₀ D ≠ 0) :
    ∃ (I : Finset ℂ) (g : ℂ → (Fin d → ℂ) → ℂ), (∀ y ∈ I, DifferentiableAt ℂ (g y) s₀) ∧
      ∀ᶠ s in 𝓝 s₀, rootsIn F u s = I.image (fun y => g y s) ∧
        Set.InjOn (fun y => g y s) I := by
  classical
  set R₀ := (F.map (MvPolynomial.eval s₀)).roots.toFinset with hR₀
  have hroot : ∀ y ∈ R₀, evalPair F s₀ y = 0 := fun y hy => by
    rw [hR₀, Multiset.mem_toFinset, mem_roots (hmon.map _).ne_zero] at hy
    exact hy
  have hder : ∀ y ∈ R₀, ((F.map (MvPolynomial.eval s₀)).derivative).eval y ≠ 0 := fun y hy => by
    have := (hsep s₀ hs₀).eval₂_derivative_ne_zero (RingHom.id ℂ) (x := y)
      (by rw [eval₂_id]; exact hroot y hy)
    rwa [eval₂_id] at this
  have hbr : ∀ y, ∃ g : (Fin d → ℂ) → ℂ, y ∈ R₀ →
      g s₀ = y ∧ DifferentiableAt ℂ g s₀ ∧ ∀ᶠ s in 𝓝 s₀, evalPair F s (g s) = 0 := by
    intro y
    by_cases hy : y ∈ R₀
    · obtain ⟨g, h1, h2, h3⟩ := exists_root_branch F s₀ y (hroot y hy) (hder y hy)
      exact ⟨g, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨fun _ => y, fun h => absurd h hy⟩
  choose g hg using hbr
  have hU : ∀ᶠ s in 𝓝 s₀, MvPolynomial.eval s D ≠ 0 :=
    (MvPolynomial.continuous_eval D).continuousAt.eventually_ne hs₀
  have hA : ∀ᶠ s in 𝓝 s₀, ∀ y ∈ R₀, evalPair F s (g y s) = 0 :=
    (eventually_all_finset R₀).mpr fun y hy => (hg y hy).2.2
  have hB : ∀ᶠ s in 𝓝 s₀, ∀ y ∈ R₀, ∀ y' ∈ R₀, y ≠ y' → g y s ≠ g y' s := by
    refine (eventually_all_finset R₀).mpr fun y hy =>
      (eventually_all_finset R₀).mpr fun y' hy' => ?_
    by_cases hyy : y = y'
    · exact Eventually.of_forall fun _ h => absurd hyy h
    · have hc : ContinuousAt (fun s => g y s - g y' s) s₀ :=
        (hg y hy).2.1.continuousAt.sub (hg y' hy').2.1.continuousAt
      have hne : g y s₀ - g y' s₀ ≠ 0 := by
        rw [(hg y hy).1, (hg y' hy').1]; exact sub_ne_zero.mpr hyy
      filter_upwards [hc.eventually_ne hne] with s hs
      exact fun _ => sub_ne_zero.mp hs
  have hpath : ∀ y ∈ R₀, Tendsto (fun s => (s, g y s)) (𝓝 s₀) (𝓝 (s₀, y)) := fun y hy => by
    refine Tendsto.prodMk_nhds tendsto_id ?_
    have := (hg y hy).2.1.continuousAt.tendsto
    rwa [(hg y hy).1] at this
  have hC : ∀ᶠ s in 𝓝 s₀, ∀ y ∈ R₀,
      ((s₀, y) ∈ u → (s, g y s) ∈ u) ∧ ((s₀, y) ∉ u → (s, g y s) ∈ v) := by
    refine (eventually_all_finset R₀).mpr fun y hy => ?_
    by_cases hyu : (s₀, y) ∈ u
    · filter_upwards [(hpath y hy).eventually (hu.mem_nhds hyu)] with s hs
      exact ⟨fun _ => hs, fun h => absurd hyu h⟩
    · have hmem : (s₀, y) ∈
          {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 D ≠ 0 ∧ evalPair F p.1 p.2 = 0} :=
        ⟨hs₀, hroot y hy⟩
      have hyv : (s₀, y) ∈ v := (hcov hmem).resolve_left hyu
      filter_upwards [(hpath y hy).eventually (hv.mem_nhds hyv)] with s hs
      exact ⟨fun h => absurd h hyu, fun _ => hs⟩
  refine ⟨R₀.filter fun y => (s₀, y) ∈ u, g,
    fun y hy => (hg y (Finset.mem_filter.mp hy).1).2.1, ?_⟩
  filter_upwards [hU, hA, hB, hC] with s hsU hsA hsB hsC
  have hinj : Set.InjOn (fun y => g y s) R₀ := fun y hy y' hy' h => by
    by_contra hne
    exact hsB y hy y' hy' hne h
  have hsub : R₀.image (fun y => g y s) ⊆ (F.map (MvPolynomial.eval s)).roots.toFinset := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    rw [Multiset.mem_toFinset, mem_roots (hmon.map _).ne_zero]
    exact hsA y hy
  have hcard : (F.map (MvPolynomial.eval s)).roots.toFinset.card ≤
      (R₀.image fun y => g y s).card := by
    rw [Finset.card_image_of_injOn hinj, card_roots_fibre hmon hsep s hsU,
      hR₀, card_roots_fibre hmon hsep s₀ hs₀]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  refine ⟨?_, hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))⟩
  rw [rootsIn, ← heq, Finset.filter_image]
  congr 1
  apply Finset.filter_congr
  intro y hy
  constructor
  · intro h
    by_contra hyu
    exact hdis (s, g y s) hsU (hsA y hy) h ((hsC y hy).2 hyu)
  · exact (hsC y hy).1

private theorem eq_of_eval_eq_off {d : ℕ} {D p q : MvPolynomial (Fin d) ℂ} (hD : D ≠ 0)
    (h : ∀ s : Fin d → ℂ, MvPolynomial.eval s D ≠ 0 →
      MvPolynomial.eval s p = MvPolynomial.eval s q) : p = q := by
  have h' : (p - q) * D = 0 := MvPolynomial.funext fun s => by
    by_cases hs : MvPolynomial.eval s D = 0
    · simp [hs]
    · simp [h s hs]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right hD)

private theorem norm_coeff_factorIn_le {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (D : MvPolynomial (Fin d) ℂ) (hmon : F.Monic)
    (hsep : ∀ s : Fin d → ℂ, MvPolynomial.eval s D ≠ 0 → (F.map (MvPolynomial.eval s)).Separable)
    (u : Set ((Fin d → ℂ) × ℂ)) (s : Fin d → ℂ) (hs : MvPolynomial.eval s D ≠ 0) (j : ℕ) :
    ‖(factorIn F u s).coeff j‖ ≤
      (2 * (1 + ∑ i ∈ Finset.range F.natDegree, ‖MvPolynomial.eval s (F.coeff i)‖)) ^
        F.natDegree := by
  classical
  set B := 1 + ∑ i ∈ Finset.range F.natDegree, ‖MvPolynomial.eval s (F.coeff i)‖ with hB
  have hB1 : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hmonQ : (factorIn F u s).Monic := monic_prod_of_monic _ _ fun y _ => monic_X_sub_C y
  have hdeg : (factorIn F u s).natDegree = (rootsIn F u s).card := by
    rw [factorIn, Finset.prod_eq_multiset_prod, natDegree_multiset_prod_X_sub_C_eq_card]
    rfl
  have hcard : (rootsIn F u s).card ≤ F.natDegree := by
    rw [← card_roots_fibre hmon hsep s hs, rootsIn]
    exact Finset.card_filter_le _ _
  have hroots : ∀ z ∈ ((factorIn F u s).map (RingHom.id ℂ)).roots, ‖z‖ ≤ B := by
    intro z hz
    rw [Polynomial.map_id, factorIn, roots_prod_X_sub_C] at hz
    have hz' := (Finset.mem_filter.mp hz).1
    rw [Multiset.mem_toFinset, mem_roots (hmon.map _).ne_zero] at hz'
    have := norm_root_le_of_monic (hmon.map (MvPolynomial.eval s)) hz'
    rw [hmon.natDegree_map] at this
    simpa [coeff_map, hB] using this
  have h := coeff_le_of_roots_le j hmonQ
    (by rw [Polynomial.map_id]; exact IsAlgClosed.splits _) hroots
  rw [Polynomial.map_id, hdeg] at h
  calc ‖(factorIn F u s).coeff j‖
      ≤ B ^ ((rootsIn F u s).card - j) * ((rootsIn F u s).card.choose j) := h
    _ ≤ B ^ F.natDegree * 2 ^ F.natDegree := by
        refine mul_le_mul (pow_le_pow_right₀ hB1 (by omega)) ?_ (by positivity) (by positivity)
        exact_mod_cast (Nat.choose_le_two_pow _ _).trans
          (Nat.pow_le_pow_right (by norm_num) hcard)
    _ = (2 * B) ^ F.natDegree := by rw [mul_pow, mul_comm]

theorem monicCoverConnectedOf_holds : MonicCoverConnectedOf := by
  classical
  intro hconn hpoly d F D hmon hirr hD hsep
  replace hmon : F.Monic := hmon
  have hm1 : 1 ≤ F.natDegree := by
    by_contra h
    exact hirr.not_isUnit (by
      rw [hmon.natDegree_eq_zero.mp (by omega)]; exact isUnit_one)
  refine ⟨?_, ?_⟩
  · have hUne : ∃ s : Fin d → ℂ, MvPolynomial.eval s D ≠ 0 := by
      by_contra h
      exact hD (MvPolynomial.funext fun s => by simpa using not_not.mp (not_exists.mp h s))
    obtain ⟨s, hs⟩ := hUne
    obtain ⟨y, hy⟩ := Complex.exists_root (f := F.map (MvPolynomial.eval s)) (by
      rw [degree_eq_natDegree (hmon.map _).ne_zero, hmon.natDegree_map]; exact_mod_cast hm1)
    exact ⟨(s, y), hs, hy⟩
  intro u v hu hv hcov hsu hsv
  by_contra hne
  have hdis : ∀ p : (Fin d → ℂ) × ℂ, MvPolynomial.eval p.1 D ≠ 0 → evalPair F p.1 p.2 = 0 →
      p ∈ u → p ∉ v := fun p h1 h2 hpu hpv => hne ⟨p, ⟨h1, h2⟩, hpu, hpv⟩
  have hloc := local_branches F D hmon hsep u v hu hv hcov hdis
  have hQd : ∀ j s₀, MvPolynomial.eval s₀ D ≠ 0 →
      DifferentiableAt ℂ (fun s => (factorIn F u s).coeff j) s₀ := by
    intro j s₀ hs₀
    obtain ⟨I, g, hgd, hev⟩ := hloc s₀ hs₀
    refine (differentiableAt_coeff_prod I g hgd j).congr_of_eventuallyEq ?_
    filter_upwards [hev] with s hs
    rw [factorIn, hs.1, Finset.prod_image hs.2]
  obtain ⟨K, e, hK, hKb⟩ := rootBound_growth F
  have hR : ∀ j, ∃ R : MvPolynomial (Fin d) ℂ, ∀ s : Fin d → ℂ, MvPolynomial.eval s D ≠ 0 →
      (factorIn F u s).coeff j = MvPolynomial.eval s R := by
    intro j
    refine hpoly d D (fun s => (factorIn F u s).coeff j) (e * F.natDegree)
      ((2 * K) ^ F.natDegree) hD (fun s hs => (hQd j s hs).continuousAt.continuousWithinAt)
      (fun s w hs => ?_) (fun s hs => ?_)
    · have hq := hQd j s hs
      rw [← show s + (0 : ℂ) • w = s by simp] at hq
      exact hq.comp (0 : ℂ) ((differentiableAt_const s).add (differentiableAt_id.smul_const w))
    · refine (norm_coeff_factorIn_le F D hmon hsep u s hs j).trans ?_
      calc (2 * (1 + ∑ i ∈ Finset.range F.natDegree, ‖MvPolynomial.eval s (F.coeff i)‖)) ^
            F.natDegree
          ≤ (2 * (K * (1 + ‖s‖) ^ e)) ^ F.natDegree := by
            gcongr
            exact hKb s
        _ = (2 * K) ^ F.natDegree * (1 + ‖s‖) ^ (e * F.natDegree) := by
            rw [pow_mul]; ring
  choose R hR using hR
  set P : Polynomial (MvPolynomial (Fin d) ℂ) :=
    ∑ j ∈ Finset.range (F.natDegree + 1), monomial j (R j) with hP
  have hQdeg : ∀ s, (factorIn F u s).natDegree = (rootsIn F u s).card := fun s => by
    rw [factorIn, Finset.prod_eq_multiset_prod, natDegree_multiset_prod_X_sub_C_eq_card]
    rfl
  have hcardle : ∀ s, MvPolynomial.eval s D ≠ 0 → (rootsIn F u s).card ≤ F.natDegree :=
    fun s hs => by
      rw [← card_roots_fibre hmon hsep s hs, rootsIn]
      exact Finset.card_filter_le _ _
  have hQmon : ∀ s, (factorIn F u s).Monic := fun s =>
    monic_prod_of_monic _ _ fun y _ => monic_X_sub_C y
  have hPQ : ∀ s, MvPolynomial.eval s D ≠ 0 → ∀ j,
      MvPolynomial.eval s (P.coeff j) = (factorIn F u s).coeff j := by
    intro s hs j
    rw [hP, finsetSum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hj
    · exact (hR j s hs).symm
    · rw [map_zero, coeff_eq_zero_of_natDegree_lt (by rw [hQdeg]; have := hcardle s hs; omega)]
  have hkloc : ∀ s₀, MvPolynomial.eval s₀ D ≠ 0 →
      ∀ᶠ s in 𝓝 s₀, (rootsIn F u s).card = (rootsIn F u s₀).card := by
    intro s₀ hs₀
    obtain ⟨I, g, -, hev⟩ := hloc s₀ hs₀
    have h0 := hev.self_of_nhds
    filter_upwards [hev] with s hs
    rw [hs.1, h0.1, Finset.card_image_of_injOn hs.2, Finset.card_image_of_injOn h0.2]
  have hkc : ∀ s₁ s₂, MvPolynomial.eval s₁ D ≠ 0 → MvPolynomial.eval s₂ D ≠ 0 →
      (rootsIn F u s₁).card = (rootsIn F u s₂).card := by
    intro s₁ s₂ h₁ h₂
    refine (hconn d D hD).isPreconnected.constant (f := fun s => (rootsIn F u s).card) ?_ h₁ h₂
    intro s hs
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, nhds_discrete ℕ, tendsto_pure]
    exact hkloc s hs
  have hmemroots : ∀ p : (Fin d → ℂ) × ℂ, evalPair F p.1 p.2 = 0 →
      p.2 ∈ (F.map (MvPolynomial.eval p.1)).roots.toFinset :=
    fun p hp => Multiset.mem_toFinset.mpr ((mem_roots (hmon.map _).ne_zero).mpr hp)
  obtain ⟨p₁, ⟨hp₁D, hp₁F⟩, hp₁u⟩ := hsu
  set k := (rootsIn F u p₁.1).card with hk
  have hk1 : 1 ≤ k := Finset.card_pos.mpr
    ⟨p₁.2, by rw [rootsIn]; exact Finset.mem_filter.mpr ⟨hmemroots p₁ hp₁F, hp₁u⟩⟩
  have hk' : ∀ s, MvPolynomial.eval s D ≠ 0 → (rootsIn F u s).card = k :=
    fun s hs => hkc s p₁.1 hs hp₁D
  have hPk : P.coeff k = 1 := eq_of_eval_eq_off hD fun s hs => by
    rw [hPQ s hs, map_one, ← hk' s hs, ← hQdeg]
    exact (hQmon s).coeff_natDegree
  have hPhi : ∀ j, k < j → P.coeff j = 0 := fun j hj => eq_of_eval_eq_off hD fun s hs => by
    rw [hPQ s hs, map_zero, coeff_eq_zero_of_natDegree_lt (by rw [hQdeg, hk' s hs]; exact hj)]
  have hPle : P.natDegree ≤ k := natDegree_le_iff_coeff_eq_zero.mpr hPhi
  have hPmon : P.Monic := monic_of_natDegree_le_of_coeff_eq_one k hPle hPk
  have hPdeg : P.natDegree = k :=
    natDegree_eq_of_le_of_coeff_ne_zero hPle (by rw [hPk]; exact one_ne_zero)
  have hPmap : ∀ s, MvPolynomial.eval s D ≠ 0 → P.map (MvPolynomial.eval s) = factorIn F u s :=
    fun s hs => Polynomial.ext fun j => by rw [coeff_map]; exact hPQ s hs j
  have hQdvd : ∀ s, factorIn F u s ∣ F.map (MvPolynomial.eval s) := by
    intro s
    refine dvd_trans ?_ (prod_multiset_X_sub_C_dvd _)
    rw [factorIn, Finset.prod_eq_multiset_prod]
    refine Multiset.prod_dvd_prod_of_le (Multiset.map_le_map ?_)
    exact (Multiset.le_iff_subset (Finset.nodup _)).mpr fun y hy =>
      Multiset.mem_toFinset.mp (Finset.mem_filter.mp hy).1
  have hdvd : P ∣ F := by
    rw [← modByMonic_eq_zero_iff_dvd hPmon]
    refine Polynomial.ext fun j => ?_
    rw [coeff_zero]
    refine eq_of_eval_eq_off hD fun s hs => ?_
    rw [map_zero, ← coeff_map, map_modByMonic _ hPmon, hPmap s hs,
      (modByMonic_eq_zero_iff_dvd (hQmon s)).mpr (hQdvd s), coeff_zero]
  obtain ⟨G, hG⟩ := hdvd
  have hkm : k = F.natDegree := by
    rcases hirr.isUnit_or_isUnit hG with h | h
    · have := natDegree_eq_zero_of_isUnit h
      omega
    · have h' := congrArg natDegree hG
      rw [hPmon.natDegree_mul' h.ne_zero, natDegree_eq_zero_of_isUnit h, hPdeg] at h'
      omega
  obtain ⟨p₂, ⟨hp₂D, hp₂F⟩, hp₂v⟩ := hsv
  have hfull : rootsIn F u p₂.1 = (F.map (MvPolynomial.eval p₂.1)).roots.toFinset :=
    Finset.eq_of_subset_of_card_le (by rw [rootsIn]; exact Finset.filter_subset _ _)
      (by rw [card_roots_fibre hmon hsep _ hp₂D, hk' _ hp₂D, hkm])
  have hp₂u : p₂ ∈ u := by
    have := hmemroots p₂ hp₂F
    rw [← hfull, rootsIn] at this
    exact (Finset.mem_filter.mp this).2
  exact hdis p₂ hp₂D hp₂F hp₂u hp₂v

end AbcNumberFields.ThetaHeights
