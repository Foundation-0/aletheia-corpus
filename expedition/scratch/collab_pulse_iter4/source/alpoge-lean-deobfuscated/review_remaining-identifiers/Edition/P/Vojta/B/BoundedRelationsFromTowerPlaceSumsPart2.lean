/- Reading edition
Combines Witt polynomial families, period representations and selected place height
estimates to derive a bounded relation criterion from a lower bound on the negative local
logarithm sum.
-/

module
public import P.Vojta.A.AuxiliaryTowerCriterionAssemblyPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AuxiliaryTower
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials NumberField Module StatementData Height

theorem mem_weight_at_most_of_le12 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}
    {x y : ℝ} {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K ω x) (h : x ≤ y) : Q ∈ weightAtMost p dep K ω y :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

theorem finite_support_selected_finite_place_log {F φ : Type} [Field F] [NumberField F] [Finite φ] (x : φ → F)
    (hx : ∀ f, x f ≠ 0) (b : FinitePlace F → φ) :
    (Function.support fun w : FinitePlace F => Real.log (w (x (b w)))).Finite := by
  refine (Set.finite_iUnion (f := fun f => Function.mulSupport fun w : FinitePlace F => w (x f))
    fun f => FinitePlace.hasFiniteMulSupport (hx f)).subset fun w hw => Set.mem_iUnion.2 ⟨b w, ?_⟩
  rw [Function.mem_support] at hw
  rw [Function.mem_mulSupport]
  intro h1
  exact hw (by rw [h1, Real.log_one])

theorem negative_local_log_sum_pow_mul_pow {F φ : Type} [Field F] [NumberField F] [Finite φ] (x y : φ → F) (hx : ∀ f, x f ≠ 0)
    (hy : ∀ f, y f ≠ 0) (m k : ℕ) (a : InfinitePlace F → φ) (b : FinitePlace F → φ) :
    negativeLocalLogSum (fun f => x f ^ m * y f ^ k) a b = m * negativeLocalLogSum x a b + k * negativeLocalLogSum y a b := by
  have key : ∀ r t : ℝ, r ≠ 0 → t ≠ 0 → Real.log (r ^ m * t ^ k) = m * Real.log r + k * Real.log t :=
    fun r t hr htNe => by rw [Real.log_mul (pow_ne_zero _ hr) (pow_ne_zero _ htNe), Real.log_pow, Real.log_pow]
  have e1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x (a v) ^ m * y (a v) ^ k)) =
      m * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x (a v))) +
        k * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (y (a v))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul, map_pow, map_pow, key _ _ (InfinitePlace.pos_iff.2 (hx _)).ne' (InfinitePlace.pos_iff.2 (hy _)).ne']
    ring
  have hs : ∀ (z : φ → F) (c : ℝ), (∀ f, z f ≠ 0) →
      (Function.support fun w : FinitePlace F => c * Real.log (w (z (b w)))).Finite := fun z c hz =>
    (finite_support_selected_finite_place_log z hz b).subset fun w hw => by
      rw [Function.mem_support] at hw ⊢
      exact right_ne_zero_of_mul hw
  have e2 : ∑ᶠ w : FinitePlace F, Real.log (w (x (b w) ^ m * y (b w) ^ k)) =
      m * ∑ᶠ w : FinitePlace F, Real.log (w (x (b w))) + k * ∑ᶠ w : FinitePlace F, Real.log (w (y (b w))) := by
    rw [mul_finsum, mul_finsum, ← finsum_add_distrib (hs x m hx) (hs y k hy)]
    refine finsum_congr fun w => ?_
    rw [map_mul, map_pow, map_pow, key _ _ (FinitePlace.pos_iff.2 (hx _)).ne' (FinitePlace.pos_iff.2 (hy _)).ne']
  simp only [negativeLocalLogSum]
  rw [e1, e2]
  ring

theorem selected_local_log_sum_le_sum_log_height (sizes : selectedPlaceHeightBound) {F Φ : Type} [Field F] [NumberField F] [Fintype Φ]
    (v : Φ → F) (hWitness : ∀ g, v g ≠ 0) (a : InfinitePlace F → Φ) (b : FinitePlace F → Φ) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (v (a w))) + ∑ᶠ w : FinitePlace F, Real.log (w (v (b w))) ≤
      ∑ g, logHeight₁ (v g) := by
  obtain ⟨hfin, hle⟩ := sizes F Φ v a b
  have hLogLe : ∀ r : ℝ, Real.log r ≤ Real.posLog r := fun r => show Real.log r ≤ max 0 (Real.log r) from le_max_right _ _
  refine le_trans (add_le_add ?_ ?_) hle
  · exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hLogLe _) (Nat.cast_nonneg _)
  · exact finsum_le_finsum (finite_support_selected_finite_place_log v hWitness b) hfin fun w => hLogLe _

theorem bounded_relation_from_tower_inputs : towerBoundedRelationReduction := by
  intro family cover sizes product γ Φ B _ _ _ s 𝓜 I hIMem hcomp n k hn C
  obtain ⟨D', hD'⟩ := family γ Φ B s 𝓜 I hIMem hcomp n hn
  obtain ⟨e, he⟩ := hD' k (⌈(D' : ℝ) * Fintype.card Φ * max C 0⌉₊ + 1)
  set tensorPow : ℕ := ⌈(D' : ℝ) * Fintype.card Φ * max C 0⌉₊ + 1 with hNDef7
  refine ⟨e, fun 𝒞 l D p₀ d C' h𝒞 hC r hr => ?_⟩
  have : Fintype 𝒞 := h𝒞.fintype
  obtain ⟨𝒜, hLimit, hCover, hCoverAux⟩ :=
    cover γ Φ B s 𝓜 𝒞 (fun f => { f.1 with N := tensorPow * f.1.N }) (tensorPow * l) (tensorPow * D + D')
  have hForms2 : 𝒜.HasBoundedCoordDualDecomposition I n (max e p₀) e := by
    intro p _ hp c hc
    obtain ⟨Q₀, hQ2, hQZeroSpec, hR₀⟩ := hC p (lt_of_le_of_lt (le_max_right _ _) hp) c hc
    obtain ⟨m, Q, A, h, hh, hWeight, hQSpec, hA⟩ := he p (lt_of_le_of_lt (le_max_left _ _) hp) c hc Q₀ hQ2 hQZeroSpec
    have hR : ∀ (i : Fin m) (f : 𝒞), ∃ R, R ∈ weightAtMost p _ _ 1 e ∧
        FrameExponentData.CoordDual 𝓜 { f.1 with N := tensorPow * f.1.N } (tensorPow * l) (tensorPow * D + D') p n c (Q i) R := by
      intro i f
      obtain ⟨R₀, hR0Mem, hRZeroRefines⟩ := hR₀ f.1 f.2
      exact (hA i).2 f.1 l D R₀ hR0Mem hRZeroRefines
    choose R hQMem15 hRDeg using hR
    refine ⟨m, Q, A, R, h, hh, hWeight, hQSpec, fun i => ⟨mem_weight_at_most_of_le12 (hA i).1 ?_, fun f => ⟨mem_weight_at_most_of_le12 (hQMem15 i f) ?_,
      hCover p n c f (Q i) (R i f) (hRDeg i f)⟩⟩⟩ <;> exact Nat.cast_le.2 (le_max_left _ _)
  obtain ⟨ρ, hρ, hProd⟩ := product γ (Fin s) Bool (TowerConstants2 Φ s) 𝒞 𝒜 I n (max e p₀) e d trivial hn (hLimit I hIMem) hForms2
    1 one_pos (max (max C C') 0) r hr
  refine ⟨ρ, hρ, ?_⟩
  intro F _ _ hd J c t ϑ v u a b hdisc hc hcg hComparisonStep hWitness hu hdl hW heAux ha hb horder
  have hJNonneg : 0 ≤ J := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F))
    have h2 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg h1
    have h3 : 0 < ρ * J := by linarith
    exact (pos_of_mul_pos_right h3 hρ.le).le
  have hDPos : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  obtain ⟨-, hinv, hWSpec, -, -⟩ := hIMem F c t ϑ v hc (isUnit_iff_ne_zero.2 hdl) hW heAux
  have hVNe : ∀ g, v g ≠ 0 := fun g h0 => by
    have h1 := hinv g
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hNonzero : ∀ (κ : FrameExponentData Φ B s) (l₀ D₀ : ℕ), κ.evalFrameMonomial 𝓜 l₀ D₀ v u ≠ 0 := fun κ l₀ D₀ =>
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hVNe _)) (pow_ne_zero _ (hVNe _))) (Units.ne_zero _)
  obtain ⟨hD0, hHt, hz, hβ⟩ := hCoverAux F c t ϑ v u hdl hW heAux
  have hle : ∀ x : ℝ, x ≤ max (max C C') 0 → x * J ≤ max (max C C') 0 * J := fun x hx =>
    mul_le_mul_of_nonneg_right hx hJNonneg
  let a' : InfinitePlace F → 𝒞 := fun w => ⟨a w, (ha w).1⟩
  let b' : FinitePlace F → 𝒞 := fun w => ⟨b w, (hb w).1⟩
  have hRatio : (fun f : 𝒞 => evalCoeffPoly c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      evaluationHom2 c (Sum.elim t fun j => (u j : F)) 𝒜.D) =
      fun f : 𝒞 => f.1.evalFrameMonomial 𝓜 l D v u ^ tensorPow * v f.1.top ^ D' := by
    funext f
    rw [hβ f]
    simp only [FrameExponentData.evalFrameMonomial, Units.val_pow_eq_pow_val]
    ring
  have hsum := negative_local_log_sum_pow_mul_pow (fun f : 𝒞 => f.1.evalFrameMonomial 𝓜 l D v u) (fun f : 𝒞 => v f.1.top)
    (fun f => hNonzero _ _ _) (fun f => hVNe _) tensorPow D' a' b'
  have hS : negativeLocalLogSum (fun f : 𝒞 => f.1.evalFrameMonomial 𝓜 l D v u) a' b' =
      negativeLocalLogSum (fun κ : FrameExponentData Φ B s => κ.evalFrameMonomial 𝓜 l D v u) a b := rfl
  have hT : -(∑ g, logHeight₁ (v g)) ≤ negativeLocalLogSum (fun f : 𝒞 => v f.1.top) a' b' := by
    have := selected_local_log_sum_le_sum_log_height sizes v hVNe (fun w => (a w).top) (fun w => (b w).top)
    show -(∑ g, logHeight₁ (v g)) ≤ -(∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (v (a w).top)) +
      ∑ᶠ w : FinitePlace F, Real.log (w (v (b w).top)))
    linarith
  have hH : ∑ g, logHeight₁ (v g) ≤ Fintype.card Φ * (d * (max C 0 * J)) := by
    have hg : ∀ g, logHeight₁ (v g) ≤ d * (max C 0 * J) := fun g => by
      have h1 := hWitness g
      rw [StatementData.ht, hd, div_le_iff₀ hDPos] at h1
      have h2 : C * J ≤ max C 0 * J := mul_le_mul_of_nonneg_right (le_max_left _ _) hJNonneg
      calc logHeight₁ (v g) ≤ C * J * d := h1
        _ ≤ max C 0 * J * d := mul_le_mul_of_nonneg_right h2 hDPos.le
        _ = d * (max C 0 * J) := by ring
    calc ∑ g, logHeight₁ (v g) ≤ ∑ _g : Φ, (d : ℝ) * (max C 0 * J) := Finset.sum_le_sum fun g _ => hg g
      _ = Fintype.card Φ * (d * (max C 0 * J)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hTensorPowGe : (D' : ℝ) * Fintype.card Φ * max C 0 + 1 ≤ tensorPow := by
    rw [hNDef7]; push_cast; linarith [Nat.le_ceil ((D' : ℝ) * Fintype.card Φ * max C 0)]
  have hJLe : 1 * J ≤ negativeLocalLogSum (fun f : 𝒞 => evalCoeffPoly c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      evaluationHom2 c (Sum.elim t fun j => (u j : F)) 𝒜.D) a' b' := by
    rw [hRatio, hsum, hS]
    have hDJNonneg : 0 ≤ (d : ℝ) * J := mul_nonneg hDPos.le hJNonneg
    have h1 : (tensorPow : ℝ) * (d * J) ≤ tensorPow * negativeLocalLogSum (fun κ : FrameExponentData Φ B s => κ.evalFrameMonomial 𝓜 l D v u) a b :=
      mul_le_mul_of_nonneg_left horder (Nat.cast_nonneg _)
    have h2 : (D' : ℝ) * -(∑ g, logHeight₁ (v g)) ≤ D' * negativeLocalLogSum (fun f : 𝒞 => v f.1.top) a' b' :=
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
    have h3 : (D' : ℝ) * ∑ g, logHeight₁ (v g) ≤ D' * (Fintype.card Φ * (d * (max C 0 * J))) :=
      mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
    have h4 : ((D' : ℝ) * Fintype.card Φ * max C 0 + 1) * (d * J) ≤ tensorPow * (d * J) :=
      mul_le_mul_of_nonneg_right hTensorPowGe hDJNonneg
    have hdn : 0 < d := by exact_mod_cast hDPos
    have hDGeOne : (1 : ℝ) ≤ d := by exact_mod_cast hdn
    have h5 : J ≤ d * J := le_mul_of_one_le_left hJNonneg hDGeOne
    linarith
  exact hProd F hd J c (Sum.elim t fun j => (u j : F)) ϑ a' b' hdisc hc hcg
    (fun i => match i with
      | .inl i => by
        show ht (t i) ≤ _
        rw [← hWSpec i]
        exact (hWitness _).trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))
      | .inr j => (hu j).trans (hle _ ((le_max_right C C').trans (le_max_left _ 0))))
    (hComparisonStep.trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))) hD0 hHt
    (fun f h0 => hNonzero _ _ _ (by rw [← hβ f, h0, zero_div]))
    (fun w i => by rw [hz (b' w) i]; exact (hb w).2 i) (fun w i => by rw [hz (a' w) i]; exact (ha w).2 i) hJLe

end ArithmeticCore.V.AuxiliaryTower
