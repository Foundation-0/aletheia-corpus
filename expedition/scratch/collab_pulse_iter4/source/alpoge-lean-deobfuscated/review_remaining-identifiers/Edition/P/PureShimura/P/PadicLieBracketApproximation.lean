/- Reading edition
Gives p-adic norm bounds for adjoint brackets and kernel approximations, and compatibility
of integer casts, then uses them to derive the weighted simplex statement from congruence
approximations of a p-adic matrix.
-/

import Mathlib
import P.PureShimura.L.LAdicRepresentationStatementLibrary

set_option autoImplicit false
noncomputable section
namespace PureShimura2.EffectiveLieBound
open Matrix NumberField Module
open L (harm)
open Transfer4 (RulePiece queryKey Lower2 logT ForwardStep)
open E (ComplexSubfield IsMinimalFlat toPadicSquareMatrix IsConjugateAtLevel BoundedFrobeniusPrime)
open GeometricPointStabilizers hiding Place2 GeneralPosition2 IteratedContraction
open PadicLevelBounds (Val RationalPeriodMap Place2 Condition productCoeff RootDecomposition)

lemma exists_kernel_approx_bound {l : ℕ} [Fact l.Prime] {n : ℕ} (Φ : (Fin n → ℚ_[l]) →ₗ[ℚ_[l]] (Fin n → ℚ_[l]))
    (W : Submodule ℚ_[l] (Fin n → ℚ_[l])) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ W, ∃ v ∈ W ⊓ LinearMap.ker Φ, ‖a - v‖ ≤ C * ‖Φ a‖ := by
  obtain ⟨V', hV'⟩ := Submodule.exists_isCompl (W ⊓ LinearMap.ker Φ)
  let f := Φ.domRestrict (V' ⊓ W)
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u hu
    have hu0 : (u : Fin n → ℚ_[l]) ∈ (W ⊓ LinearMap.ker Φ) ⊓ V' :=
      ⟨⟨u.2.2, by simpa [f] using hu⟩, u.2.1⟩
    rw [hV'.inf_eq_bot, Submodule.mem_bot] at hu0
    exact Subtype.ext hu0
  obtain ⟨K, -, hK⟩ := f.exists_antilipschitzWith hf
  refine ⟨K, K.2, fun a ha => ?_⟩
  have hs : a ∈ (W ⊓ LinearMap.ker Φ) ⊔ V' := by rw [hV'.sup_eq_top]; trivial
  obtain ⟨v, hWitness, v', hv', rfl⟩ := Submodule.mem_sup.mp hs
  refine ⟨v, hWitness, ?_⟩
  have hvPrimeMemW : v' ∈ W := by
    have := W.sub_mem ha hWitness.1
    simpa using this
  have hb := ZeroHomClass.bound_of_antilipschitz f hK ⟨v', hv', hvPrimeMemW⟩
  have hPhiVZero : Φ v = 0 := hWitness.2
  have hfe : f ⟨v', hv', hvPrimeMemW⟩ = Φ (v + v') := by simp [f, hPhiVZero]
  rw [hfe] at hb
  simpa using hb

lemma norm_mulVec_le_entry_bound2 {l : ℕ} [Fact l.Prime] {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ_[l]) (x : Fin n → ℚ_[l])
    (c : ℝ) (hc : 0 ≤ c) (hM : ∀ i j, ‖M i j‖ ≤ c) : ‖M *ᵥ x‖ ≤ n * c * ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  simp only [Matrix.mulVec, dotProduct]
  calc ‖∑ j, M i j * x j‖ ≤ ∑ j, ‖M i j * x j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, c * ‖x‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]; exact mul_le_mul (hM i j) (norm_le_pi_norm x j) (norm_nonneg _) hc
    _ = n * c * ‖x‖ := by simp [Finset.sum_const]; ring

lemma ad_apply_eq_sum4 {R : Type} [CommRing R] {n : ℕ} (L : LieLattice2 n) (x : Fin n → R) (k j : Fin n) :
    ad L R x k j = ∑ i, x i * (L.c i k j : R) := by
  simp [ad, Matrix.sum_apply]

lemma ad_sub2 {R : Type} [CommRing R] {n : ℕ} (L : LieLattice2 n) (x y : Fin n → R) :
    ad L R (x - y) = ad L R x - ad L R y := by
  ext k j
  simp only [ad_apply_eq_sum4, Matrix.sub_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma norm_ad_mulVec_le {l : ℕ} [Fact l.Prime] {n : ℕ} (L : LieLattice2 n) (x y : Fin n → ℚ_[l]) :
    ‖ad L ℚ_[l] x *ᵥ y‖ ≤ n * (n * ‖x‖) * ‖y‖ := by
  apply norm_mulVec_le_entry_bound2 _ _ _ (by positivity)
  intro k j
  rw [ad_apply_eq_sum4]
  calc ‖∑ i, x i * (L.c i k j : ℚ_[l])‖ ≤ ∑ i, ‖x i * (L.c i k j : ℚ_[l])‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, ‖x‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        calc ‖x i‖ * ‖(L.c i k j : ℚ_[l])‖ ≤ ‖x‖ * 1 :=
              mul_le_mul (norm_le_pi_norm x i) (Padic.norm_int_le_one _) (norm_nonneg _) (norm_nonneg _)
          _ = ‖x‖ := mul_one _
    _ = n * ‖x‖ := by simp [Finset.sum_const]

lemma int_ad_cast_padic {l : ℕ} [Fact l.Prime] {n : ℕ} (L : LieLattice2 n) (x y : Fin n → ℤ) (k : Fin n) :
    (((ad L ℤ x *ᵥ y) k : ℤ) : ℚ_[l]) = (ad L ℚ_[l] (fun i => (x i : ℚ_[l])) *ᵥ (fun i => (y i : ℚ_[l]))) k := by
  simp [Matrix.mulVec, dotProduct, ad_apply_eq_sum4]


lemma padic_cast_int_matrix_apply {l : ℕ} [Fact l.Prime] {n : ℕ} (A : SquareMatrix n ℤ) (i j : Fin n) :
    (E.toPadicSquareMatrix (Transfer4.queryKey A) : SquareMatrix n ℚ_[l]) i j = (A i j : ℚ_[l]) := by
  simp [E.toPadicSquareMatrix, Transfer4.queryKey]


theorem weighted_simplex_of_bounds (D : Datum2) (l : ℕ) [Fact l.Prime] (g : SquareMatrix D.n ℚ_[l]) (γ : ℕ → SquareMatrix D.n ℤ) (t : Vec2 D.n ℤ)
    (hg : ∀ j : ℕ, ∀ i k, ‖(g - (γ (l ^ j)).map (Int.cast : ℤ → ℚ_[l])) i k‖ ≤ ‖(l : ℚ_[l])‖ ^ j)
    (hV : ∀ a b : Fin D.n → ℚ_[l], g *ᵥ a = a → g *ᵥ b = b →
      ad D.L ℚ_[l] (fun i => (t i : ℚ_[l])) *ᵥ a = 0 → ad D.L ℚ_[l] (fun i => (t i : ℚ_[l])) *ᵥ b = 0 →
      ad D.L ℚ_[l] a *ᵥ b = 0) :
    SourceHypotheses.weightedSimplex l γ t := by
  classical
  let T := (ad D.L ℚ_[l] (fun i => (t i : ℚ_[l]))).mulVecLin
  let Φ := (g - 1).mulVecLin
  obtain ⟨C, hCNonneg, hC⟩ := exists_kernel_approx_bound Φ (LinearMap.ker T)
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hν : ‖(l : ℚ_[l])‖ = (l : ℝ)⁻¹ := Padic.norm_p
  set ν := ‖(l : ℚ_[l])‖ with hNuDef
  have hNuPos : 0 < ν := by rw [hν]; positivity
  have hNuLtOne : ν < 1 := by rw [hν]; exact inv_lt_one_of_one_lt₀ hl
  set P : ℝ := C * ((D.n : ℝ) + 1) with hPEq
  have hP : 0 ≤ P := by positivity
  set K : ℝ := (D.n : ℝ) * D.n * P * (2 + P) with hKDef
  have hK : 0 ≤ K := by positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (K + 1) by positivity) hNuLtOne
  have hKMulNuPowLeOne : K * ν ^ m ≤ 1 := by
    have h1 : ν ^ m * (K + 1) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hm
    nlinarith [pow_pos hNuPos m]
  refine ⟨m, fun a b j haMem21 hbMem17 hfix => ?_⟩
  have hint : ∀ x : Fin D.n → ℤ, ‖(fun i => (x i : ℚ_[l]))‖ ≤ 1 := fun x =>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => Padic.norm_int_le_one _
  have hCastMemKerT : ∀ x : Fin D.n → ℤ, ad D.L ℤ t *ᵥ x = 0 → (fun i => (x i : ℚ_[l])) ∈ LinearMap.ker T := by
    intro x hx
    rw [LinearMap.mem_ker]
    funext k
    simp only [T, Matrix.mulVecLin_apply]
    rw [← int_ad_cast_padic, hx]
    simp
  have hdvd : ∀ (z : ℤ) (k : ℕ), (l : ℤ) ^ k ∣ z → ‖(z : ℚ_[l])‖ ≤ ν ^ k := by
    intro z k hz
    have := (Padic.norm_int_le_pow_iff_dvd z k).2 (by exact_mod_cast hz)
    rw [hν, inv_pow]
    rwa [_root_.zpow_neg, zpow_natCast] at this
  have hΦ : ∀ x : Fin D.n → ℤ, (∀ i, (l : ℤ) ^ (j + m) ∣ (γ (l ^ (j + m)) *ᵥ x - x) i) →
      ‖Φ (fun i => (x i : ℚ_[l]))‖ ≤ (D.n + 1) * ν ^ (j + m) := by
    intro x hx
    set X : Fin D.n → ℚ_[l] := fun i => (x i : ℚ_[l]) with hX
    set G : SquareMatrix D.n ℚ_[l] := (γ (l ^ (j + m))).map (Int.cast : ℤ → ℚ_[l]) with hG
    have hsplit : Φ X = (g - G) *ᵥ X + (G *ᵥ X - X) := by
      simp only [Φ, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
      abel
    have h1 : ‖(g - G) *ᵥ X‖ ≤ D.n * ν ^ (j + m) * 1 :=
      (norm_mulVec_le_entry_bound2 _ _ _ (by positivity) (hg (j + m))).trans
        (mul_le_mul_of_nonneg_left (hint x) (by positivity))
    have h2 : ‖G *ᵥ X - X‖ ≤ ν ^ (j + m) := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).2
      intro i
      have : (G *ᵥ X - X) i = (((γ (l ^ (j + m)) *ᵥ x - x) i : ℤ) : ℚ_[l]) := by
        simp [G, X, Matrix.mulVec, dotProduct]
      rw [this]
      exact hdvd _ _ (hx i)
    rw [hsplit]
    calc _ ≤ ‖(g - G) *ᵥ X‖ + ‖G *ᵥ X - X‖ := norm_add_le _ _
      _ ≤ D.n * ν ^ (j + m) * 1 + ν ^ (j + m) := add_le_add h1 h2
      _ = (D.n + 1) * ν ^ (j + m) := by ring
  have hPowDvdDiff : ∀ i, (l : ℤ) ^ (j + m) ∣ (γ (l ^ (j + m)) *ᵥ a - a) i := fun i => (hfix i).1
  have hfb : ∀ i, (l : ℤ) ^ (j + m) ∣ (γ (l ^ (j + m)) *ᵥ b - b) i := fun i => (hfix i).2
  set A : Fin D.n → ℚ_[l] := fun i => (a i : ℚ_[l]) with hA
  set B : Fin D.n → ℚ_[l] := fun i => (b i : ℚ_[l]) with hB
  obtain ⟨v, hWitness, hAv⟩ := hC A (hCastMemKerT a haMem21)
  obtain ⟨w, hw, hBw⟩ := hC B (hCastMemKerT b hbMem17)
  have hFixCommonKer : ∀ u ∈ LinearMap.ker T ⊓ LinearMap.ker Φ, g *ᵥ u = u := by
    intro u hu
    have h : u ∈ LinearMap.ker Φ := (Submodule.mem_inf.mp hu).2
    rw [LinearMap.mem_ker] at h
    simp only [Φ, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h
    exact h
  have hAdKillsCommonKer : ∀ u ∈ LinearMap.ker T ⊓ LinearMap.ker Φ, ad D.L ℚ_[l] (fun i => (t i : ℚ_[l])) *ᵥ u = 0 := by
    intro u hu
    have h : u ∈ LinearMap.ker T := (Submodule.mem_inf.mp hu).1
    rw [LinearMap.mem_ker] at h
    simpa [T] using h
  have hvw := hV v w (hFixCommonKer v hWitness) (hFixCommonKer w hw) (hAdKillsCommonKer v hWitness) (hAdKillsCommonKer w hw)
  set δ := ν ^ (j + m) with hδ
  set e := P * δ with he
  have hδ1 : δ ≤ 1 := pow_le_one₀ hNuPos.le hNuLtOne.le
  have hDeltaNonneg : 0 ≤ δ := by positivity
  have hNormASubVLe : ‖A - v‖ ≤ e := hAv.trans (by
    calc C * ‖Φ A‖ ≤ C * ((D.n + 1) * δ) := mul_le_mul_of_nonneg_left (hΦ a hPowDvdDiff) hCNonneg
      _ = e := by rw [he, hPEq]; ring)
  have hNormBSubWLe : ‖B - w‖ ≤ e := hBw.trans (by
    calc C * ‖Φ B‖ ≤ C * ((D.n + 1) * δ) := mul_le_mul_of_nonneg_left (hΦ b hfb) hCNonneg
      _ = e := by rw [he, hPEq]; ring)
  have he0 : 0 ≤ e := by positivity
  have hELeP : e ≤ P := by rw [he]; exact mul_le_of_le_one_right hP hδ1
  have hA1 : ‖A‖ ≤ 1 := hint a
  have hB1 : ‖B‖ ≤ 1 := hint b
  have hv1 : ‖v‖ ≤ 1 + e := by
    calc ‖v‖ = ‖A - (A - v)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖A‖ + ‖A - v‖ := norm_sub_le _ _
      _ ≤ 1 + e := add_le_add hA1 hNormASubVLe
  have hAdMulVecDecomp : ad D.L ℚ_[l] A *ᵥ B =
      ad D.L ℚ_[l] (A - v) *ᵥ B + ad D.L ℚ_[l] v *ᵥ (B - w) + ad D.L ℚ_[l] v *ᵥ w := by
    rw [ad_sub2, Matrix.sub_mulVec, Matrix.mulVec_sub]
    abel
  have hDimNonneg : (0 : ℝ) ≤ D.n := Nat.cast_nonneg _
  have hbound : ‖ad D.L ℚ_[l] A *ᵥ B‖ ≤ ν ^ j := by
    rw [hAdMulVecDecomp, hvw, add_zero]
    have h1 : ‖ad D.L ℚ_[l] (A - v) *ᵥ B‖ ≤ D.n * (D.n * e) * 1 :=
      (norm_ad_mulVec_le D.L (A - v) B).trans (by gcongr)
    have h2 : ‖ad D.L ℚ_[l] v *ᵥ (B - w)‖ ≤ D.n * (D.n * (1 + e)) * e :=
      (norm_ad_mulVec_le D.L v (B - w)).trans (by gcongr)
    calc _ ≤ ‖ad D.L ℚ_[l] (A - v) *ᵥ B‖ + ‖ad D.L ℚ_[l] v *ᵥ (B - w)‖ := norm_add_le _ _
      _ ≤ D.n * (D.n * e) * 1 + D.n * (D.n * (1 + e)) * e := add_le_add h1 h2
      _ = D.n * D.n * e * (2 + e) := by ring
      _ ≤ D.n * D.n * e * (2 + P) := by gcongr
      _ = K * δ := by rw [hKDef, he]; ring
      _ = (K * ν ^ m) * ν ^ j := by rw [hδ, pow_add]; ring
      _ ≤ 1 * ν ^ j := by gcongr
      _ = ν ^ j := one_mul _
  intro i
  have hc := int_ad_cast_padic (l := l) D.L a b i
  have hz : ‖(((ad D.L ℤ a *ᵥ b) i : ℤ) : ℚ_[l])‖ ≤ (l : ℝ) ^ (-(j : ℤ)) := by
    rw [hc, _root_.zpow_neg, zpow_natCast, ← inv_pow, ← hν]
    exact (norm_le_pi_norm _ i).trans hbound
  have := (Padic.norm_int_le_pow_iff_dvd _ j).1 hz
  exact_mod_cast this

lemma index_map_cast {l : ℕ} [Fact l.Prime] {n : ℕ} (a : Fin n → ℤ) :
    (indexMap2 (matrixCentralizer a) : Fin n → ℚ_[l]) = fun i => (a i : ℚ_[l]) := by
  funext i; simp [indexMap2, matrixCentralizer]

lemma padic_cast_int_matrix {l : ℕ} [Fact l.Prime] {n : ℕ} (A : SquareMatrix n ℤ) :
    (toPadicSquareMatrix (queryKey A) : SquareMatrix n ℚ_[l]) = A.map (Int.cast : ℤ → ℚ_[l]) := by
  ext i j; simp [toPadicSquareMatrix, queryKey]

theorem weighted_simplex_statement : FixedVectorCommutation := by
  intro D l _ g γ t hg hV
  refine weighted_simplex_of_bounds D l g γ t (fun j i k => ?_) (fun a b ha hb haMem21 hbMem17 => ?_)
  · have h := hg j i k
    rwa [padic_cast_int_matrix] at h
  · have e := index_map_cast (l := l) t
    exact hV a b ha hb (by rw [e]; exact haMem21) (by rw [e]; exact hbMem17)
