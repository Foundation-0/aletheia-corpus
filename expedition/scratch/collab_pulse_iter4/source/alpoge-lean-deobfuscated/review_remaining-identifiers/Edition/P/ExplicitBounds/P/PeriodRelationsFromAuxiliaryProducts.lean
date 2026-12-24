/- Reading edition
Combines auxiliary family and product hypotheses with additivity of selected logarithmic
sums to obtain a nonzero polynomial relation of bounded degree and coefficient height.
-/

import P.ExplicitBounds.S.StageMonicEquationConstruction
import P.ExplicitBounds.P.PlaceSumHeightBounds
import P.ExplicitBounds.W.WittPerturbationPrinciples
import P.ExplicitBounds.W.WittPolynomialWeightFiltration
import P.ExplicitBounds.W.WittRelationsAndHeightCriteria

noncomputable section

namespace ArithBounds.PeriodBounds

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials NumberField Module _root_.StatementData Height

private theorem finite_support_selected_finite_logs {F φ : Type} [Field F] [NumberField F]
    [Finite φ] (x : φ → F) (hx : ∀ f, x f ≠ 0) (b : FinitePlace F → φ) :
    (Function.support fun w : FinitePlace F ↦ Real.log (w (x (b w)))).Finite := by
  refine (Set.finite_iUnion (f := fun f ↦ Function.mulSupport fun w : FinitePlace F ↦ w (x f))
    fun f ↦ FinitePlace.hasFiniteMulSupport (hx f)).subset fun w hw ↦ Set.mem_iUnion.2 ⟨b w, ?_⟩
  rw [Function.mem_support] at hw
  rw [Function.mem_mulSupport]
  intro h1
  exact hw (by rw [h1, Real.log_one])

theorem selected_log_sum_mul_pow {F φ : Type} [Field F] [NumberField F] [Finite φ]
    (x y : φ → F) (hx : ∀ f, x f ≠ 0) (hy : ∀ f, y f ≠ 0) (m k : ℕ) (a : InfinitePlace F → φ)
    (b : FinitePlace F → φ) :
    negativeLocalLogSum (fun f ↦ x f ^ m * y f ^ k) a b = m * negativeLocalLogSum x a b + k * negativeLocalLogSum y a b := by
  have key (r t : ℝ) (hr : r ≠ 0) (ht : t ≠ 0) :
      Real.log (r ^ m * t ^ k) = m * Real.log r + k * Real.log t := by
    rw [Real.log_mul (pow_ne_zero _ hr) (pow_ne_zero _ ht), Real.log_pow, Real.log_pow]
  have e1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x (a v) ^ m * y (a v) ^ k)) =
      m * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x (a v))) +
        k * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (y (a v))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [map_mul, map_pow, map_pow, key _ _ (InfinitePlace.pos_iff.2 (hx _)).ne'
      (InfinitePlace.pos_iff.2 (hy _)).ne']
    ring
  have hs (z : φ → F) (c : ℝ) (hz : ∀ f, z f ≠ 0) :
      (Function.support fun w : FinitePlace F ↦ c * Real.log (w (z (b w)))).Finite :=
    (finite_support_selected_finite_logs z hz b).subset fun w hw ↦ by
      rw [Function.mem_support] at hw ⊢
      exact right_ne_zero_of_mul hw
  have e2 : ∑ᶠ w : FinitePlace F, Real.log (w (x (b w) ^ m * y (b w) ^ k)) =
      m * ∑ᶠ w : FinitePlace F, Real.log (w (x (b w))) +
        k * ∑ᶠ w : FinitePlace F, Real.log (w (y (b w))) := by
    rw [mul_finsum, mul_finsum, ← finsum_add_distrib (hs x m hx) (hs y k hy)]
    refine finsum_congr fun w ↦ ?_
    rw [map_mul, map_pow, map_pow, key _ _ (FinitePlace.pos_iff.2 (hx _)).ne'
      (FinitePlace.pos_iff.2 (hy _)).ne']
  simp only [negativeLocalLogSum]
  rw [e1, e2]
  ring

theorem bounded_relation_of_auxiliary_product (family : WittPerturbations.CoordinateDualityTransfer)
    (product : heightCriterionFromWittRelations fun _ ↦ True) (γ Φ B : Type) [Finite γ] [Finite Φ] [Finite B]
    (s : ℕ) (𝓜 : Construction6.FrameSpecialization γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (hI : satisfiesFrameIdentities 𝓜 I) (hI' : hasRootAndInverseRepresentatives 𝓜 I) (n k : ℕ) (hn : 0 < n) (C : ℝ) :
    ∃ e : ℕ, ∀ (𝒞 : Set (TowerIndex Φ B s)) (l D p₀ d : ℕ) (C' : ℝ), 𝒞.Finite →
      HasCommonBoundedCoordinateDual 𝓜 I 𝒞 l D n k p₀ →
      ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
        ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
          ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
            (a : InfinitePlace F → TowerIndex Φ B s) (b : FinitePlace F → TowerIndex Φ B s),
            1 + Real.log |(discr F : ℝ)| ≤ ρ * J → vanishesOnIdeal I c →
            (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
            (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) →
            evalParamsAndVars c t 𝓜.dl ≠ 0 → evalAtRoot c t ϑ 𝓜.W = 0 →
            (∀ f, evalParamsAndVars c t 𝓜.dl * v f = evalAtRoot c t ϑ (𝓜.el f)) →
            (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).expTower 𝓜 v u i) ≤ 1) →
            (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).expTower 𝓜 v u i) ≤ 1) →
            d * J ≤ negativeLocalLogSum (fun κ : TowerIndex Φ B s ↦ κ.evalFrameMonomial 𝓜 l D v u) a b →
            hasSmallHeightRelation e (r * J) t := by
  have := Fintype.ofFinite γ
  have := Fintype.ofFinite Φ
  have := Fintype.ofFinite B
  obtain ⟨D', hD'⟩ := family γ Φ B s 𝓜 I hI hI' n hn
  set tensorPow : ℕ := ⌈(D' : ℝ) * Fintype.card Φ * max C 0⌉₊ + 1 with hTensorPowEq
  obtain ⟨e, he⟩ := hD' k tensorPow
  refine ⟨e, fun 𝒞 l D p₀ d C' h𝒞 hC r hr ↦ ?_⟩
  have : Fintype 𝒞 := h𝒞.fintype
  obtain ⟨𝒜, hLimit, formHeight, hPAux⟩ :=
    exists_stage_monic_equation_data γ Φ B s 𝓜 𝒞 (fun f ↦ { f.1 with N := tensorPow * f.1.N }) (tensorPow * l) (tensorPow * D + D')
  have hForms2 : 𝒜.hasBoundedWittRelations I n (max e p₀) e := by
    intro p _ hp c hc
    obtain ⟨Q₀, hQ, hQZeroSpec, hR₀⟩ := hC p (lt_of_le_of_lt (le_max_right _ _) hp) c hc
    obtain ⟨m, Q, A, h, hh, hWeight, hQSpec, hA⟩ :=
      he p (lt_of_le_of_lt (le_max_left _ _) hp) c hc Q₀ hQ hQZeroSpec
    have hR (i : Fin m) (f : 𝒞) : ∃ R, R ∈ weightAtMost p _ _ 1 e ∧
        TowerIndex.CoordDual 𝓜 { f.1 with N := tensorPow * f.1.N } (tensorPow * l) (tensorPow * D + D') p n c (Q i) R := by
      obtain ⟨R₀, hR0Mem, hRZeroRefines⟩ := hR₀ f.1 f.2
      exact (hA i).2 f.1 l D R₀ hR0Mem hRZeroRefines
    choose R hRWeight2 hTenBound using hR
    refine ⟨m, Q, A, R, h, hh, hWeight, hQSpec, fun i ↦ ⟨WittPolynomials.mem_weight_at_most_of_le (hA i).1 ?_,
      fun f ↦ ⟨WittPolynomials.mem_weight_at_most_of_le (hRWeight2 i f) ?_,
        formHeight p n c f (Q i) (R i f) (hTenBound i f)⟩⟩⟩ <;>
      exact Nat.cast_le.2 (le_max_left _ _)
  obtain ⟨ρ, hρ, hProduct⟩ := product γ (Fin s) Bool (TowerConstants2 Φ s) 𝒞 𝒜 I n (max e p₀) e d trivial hn
    (hLimit I hI) hForms2 1 one_pos (max (max C C') 0) r hr
  refine ⟨ρ, hρ, ?_⟩
  intro F _ _ hd J c t ϑ v u a b hdisc hc hcg hComparisonStep hv hu hdl hW heAux ha hb horder
  have hJNonneg : 0 ≤ J := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F))
    have h2 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg h1
    have h3 : 0 < ρ * J := by linarith
    exact (pos_of_mul_pos_right h3 hρ.le).le
  have hDPos : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  obtain ⟨-, hinv, hDet, -, -⟩ := hI F c t ϑ v hc (isUnit_iff_ne_zero.2 hdl) hW heAux
  have hvNeZero3 (g : Φ) : v g ≠ 0 := fun h0 ↦ by
    have h1 := hinv g
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hKappaNe (κ : TowerIndex Φ B s) (l₀ D₀ : ℕ) : κ.evalFrameMonomial 𝓜 l₀ D₀ v u ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hvNeZero3 _)) (pow_ne_zero _ (hvNeZero3 _))) (Units.ne_zero _)
  obtain ⟨hD0, hHt, hz, hβ⟩ := hPAux F c t ϑ v u hdl hW heAux
  have hle (x : ℝ) (hx : x ≤ max (max C C') 0) : x * J ≤ max (max C C') 0 * J :=
    mul_le_mul_of_nonneg_right hx hJNonneg
  let a' : InfinitePlace F → 𝒞 := fun w ↦ ⟨a w, (ha w).1⟩
  let b' : FinitePlace F → 𝒞 := fun w ↦ ⟨b w, (hb w).1⟩
  have hRatioEq : (fun f : 𝒞 ↦ evalAtRoot c (Sum.elim t fun j ↦ (u j : F)) ϑ (𝒜.β f) /
      evalParamsAndVars c (Sum.elim t fun j ↦ (u j : F)) 𝒜.D) =
      fun f : 𝒞 ↦ f.1.evalFrameMonomial 𝓜 l D v u ^ tensorPow * v f.1.top ^ D' := by
    funext f
    rw [hβ f]
    simp only [TowerIndex.evalFrameMonomial, Units.val_pow_eq_pow_val]
    ring
  have hsum := selected_log_sum_mul_pow (fun f : 𝒞 ↦ f.1.evalFrameMonomial 𝓜 l D v u) (fun f : 𝒞 ↦ v f.1.top)
    (fun f ↦ hKappaNe _ _ _) (fun f ↦ hvNeZero3 _) tensorPow D' a' b'
  have hS : negativeLocalLogSum (fun f : 𝒞 ↦ f.1.evalFrameMonomial 𝓜 l D v u) a' b' =
      negativeLocalLogSum (fun κ : TowerIndex Φ B s ↦ κ.evalFrameMonomial 𝓜 l D v u) a b := rfl
  have hT : -(∑ g, logHeight₁ (v g)) ≤ negativeLocalLogSum (fun f : 𝒞 ↦ v f.1.top) a' b' := by
    have := IdealPrimes.log_place_sum_le_logHeight v hvNeZero3 (fun w ↦ (a w).top) (fun w ↦ (b w).top)
    change -(∑ g, logHeight₁ (v g)) ≤ -(∑ w : InfinitePlace F, (w.mult : ℝ) *
      Real.log (w (v (a w).top)) + ∑ᶠ w : FinitePlace F, Real.log (w (v (b w).top)))
    linarith
  have hH : ∑ g, logHeight₁ (v g) ≤ Fintype.card Φ * (d * (max C 0 * J)) := by
    have hg (g : Φ) : logHeight₁ (v g) ≤ d * (max C 0 * J) := by
      have h1 := hv g
      rw [StatementData.ht, hd, div_le_iff₀ hDPos] at h1
      have h2 : C * J ≤ max C 0 * J := mul_le_mul_of_nonneg_right (le_max_left _ _) hJNonneg
      calc logHeight₁ (v g) ≤ C * J * d := h1
        _ ≤ max C 0 * J * d := mul_le_mul_of_nonneg_right h2 hDPos.le
        _ = d * (max C 0 * J) := by ring
    calc ∑ g, logHeight₁ (v g) ≤ ∑ _g : Φ, (d : ℝ) * (max C 0 * J) :=
          Finset.sum_le_sum fun g _ ↦ hg g
      _ = Fintype.card Φ * (d * (max C 0 * J)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hTensorPowGe : (D' : ℝ) * Fintype.card Φ * max C 0 + 1 ≤ tensorPow := by
    rw [hTensorPowEq]; push_cast; linarith [Nat.le_ceil ((D' : ℝ) * Fintype.card Φ * max C 0)]
  have hJLe : 1 * J ≤ negativeLocalLogSum (fun f : 𝒞 ↦ evalAtRoot c (Sum.elim t fun j ↦ (u j : F)) ϑ
      (𝒜.β f) / evalParamsAndVars c (Sum.elim t fun j ↦ (u j : F)) 𝒜.D) a' b' := by
    rw [hRatioEq, hsum, hS]
    have hDJNonneg : 0 ≤ (d : ℝ) * J := mul_nonneg hDPos.le hJNonneg
    have h1 : (tensorPow : ℝ) * (d * J) ≤
        tensorPow * negativeLocalLogSum (fun κ : TowerIndex Φ B s ↦ κ.evalFrameMonomial 𝓜 l D v u) a b :=
      mul_le_mul_of_nonneg_left horder (Nat.cast_nonneg _)
    have h2 : (D' : ℝ) * -(∑ g, logHeight₁ (v g)) ≤ D' * negativeLocalLogSum (fun f : 𝒞 ↦ v f.1.top) a' b' :=
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
    have h3 : (D' : ℝ) * ∑ g, logHeight₁ (v g) ≤ D' * (Fintype.card Φ * (d * (max C 0 * J))) :=
      mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
    have h4 : ((D' : ℝ) * Fintype.card Φ * max C 0 + 1) * (d * J) ≤ tensorPow * (d * J) :=
      mul_le_mul_of_nonneg_right hTensorPowGe hDJNonneg
    have hOneLeD : (1 : ℝ) ≤ d := by exact_mod_cast (show 0 < d by exact_mod_cast hDPos)
    have h5 : J ≤ d * J := le_mul_of_one_le_left hJNonneg hOneLeD
    linarith
  exact hProduct F hd J c (Sum.elim t fun j ↦ (u j : F)) ϑ a' b' hdisc hc hcg
    (fun i ↦ match i with
      | .inl i => by
        change ht (t i) ≤ _
        rw [← hDet i]
        exact (hv _).trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))
      | .inr j => (hu j).trans (hle _ ((le_max_right C C').trans (le_max_left _ 0))))
    (hComparisonStep.trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))) hD0 hHt
    (fun f h0 ↦ hKappaNe _ _ _ (by rw [← hβ f, h0, zero_div]))
    (fun w i ↦ by rw [hz (b' w) i]; exact (hb w).2 i)
    (fun w i ↦ by rw [hz (a' w) i]; exact (ha w).2 i) hJLe

end ArithBounds.PeriodBounds

end
