/- Reading edition
Combines Siegel and Jacobi growth estimates into one product bound and uses nonvanishing
consequences to prove that zero loci of polynomial theta expressions are cut out by forms.
-/

import P.SpecialSubvarieties.M.ModularFormFromEquivariantFunction

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.IsProductDecomp
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3 MixedShimura3.S MixedShimura3.EmbeddingCompatibility MixedShimura3.MixedDatum MvPolynomial
open MixedShimura2 (co hSignSq PreservesUpper)
open GrowthBounds (E Le ScaleAtLeast65536 le_E_succ_of_Le le_E_of_le)
open PureShimuraBounds2.B (tracedHeight)
open PureShimura2.EntrywiseAnalyticAt (blockMinGram domainActionMatrix)

theorem mem_roots_map_of_eval_eq_zero {X C : ℝ} {a : ℕ} (a0 : a ≠ 0) (h : X ^ a ≤ C) : X ≤ max 1 C :=
  (le_total X 1).elim le_max_of_le_left fun c => le_max_of_le_right ((le_self_pow₀ c a0).trans h)
theorem combined_growth_bound {ψ p η J X Y d γ C C₁ C₂ : ℝ} {m N q j a : ℕ} (hPsiNonneg3 : 0 ≤ ψ) (p0 : 0 ≤ p) (hEtaNonneg14 : 0 ≤ η) (hJ8 : 0 ≤ J) (d0 : 0 ≤ d) (hGammaNonneg16 : 0 ≤ γ)
    (a0 : a ≠ 0) (e : q * m = j * N) (h : ψ ≤ C * X * Y) (h₁ : (p * X) ^ 4 * d ^ (2 * m) ≤ C₁)
    (h₂ : (η * Y) ^ (2 * a) * (J ^ 2 * γ ^ j) ^ (a * N) ≤ C₂) :
    (ψ * (p * η) * J ^ N) ^ 2 * (d * γ ^ q) ^ m ≤ C ^ 2 * (max 1 C₁ * max 1 C₂) :=
  calc _ ≤ (C * X * Y * (p * η) * J ^ N) ^ 2 * (d * γ ^ q) ^ m := by gcongr
    _ = C ^ 2 * (((p * X) ^ 2 * d ^ m) * ((η * Y) ^ 2 * (J ^ 2 * γ ^ j) ^ N)) := by
      rw [mul_pow d, ← pow_mul γ, e, mul_pow (J ^ 2), ← pow_mul γ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (mem_roots_map_of_eval_eq_zero two_ne_zero (le_of_eq_of_le (by ring) h₁))
      (mem_roots_map_of_eval_eq_zero a0 (le_of_eq_of_le (by rw [mul_pow (_ ^ 2) (_ ^ N), ← pow_mul, ← pow_mul _ N, mul_comm N]) h₂)) (by positivity)
      (zero_le_one.trans (le_max_left _ _))) (sq_nonneg C)
theorem nz {C x y : ℝ} {k : ℕ} (hK6 : k ≠ 0) (h : 1 ≤ C * (x ^ k * y)) : x ≠ 0 ∧ y ≠ 0 :=
  have : x ^ k * y ≠ 0 := right_ne_zero_of_mul (one_pos.trans_le h).ne'
  ⟨ne_zero_pow hK6 (left_ne_zero_of_mul this), right_ne_zero_of_mul this⟩

theorem main_of_inputs9 (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (idealUnit : domainAutomorphismProperties) (hProd5 : GaloisEquivThetaRatios) : CutOutVanishingLoci := by
  rintro n D μ₀ h₀ g r B 𝔲 e M κ _ t Λ Γ a₁ a₂ j b 𝒥 hJProp ab₁ ab₂ hThirdAb sr fs sc lw δ P ⟨⟨k, hKBound, hP⟩, -⟩
  obtain ⟨q, s, hProd5⟩ := hProd5 n D μ₀ h₀ g r B 𝔲 e
  refine cut_out_of_separating_forms (D := D.trivialValue2) (fun _ => And.left) fun μ₁ m₁ c₁ => ?_
  replace m₁ : μ₁ ∈ hermitianDomain2 D μ₀ := m₁
  obtain ⟨a0, hATwoPos, hJPos, q0⟩ : 0 < a₁ ∧ 0 < a₂ ∧ 0 < j ∧ 0 < q := ⟨fs.law.1, sc.holomorphic.1, sc.holomorphic.2.1, hProd5.le.1⟩
  obtain ⟨U, hUFirst, hUSecond, hU⟩ := fs.cusp_of_orders_11223 _ (point2 e m₁).1
  obtain ⟨k', hKSpec, h, hh, h0, hH⟩ := sc.cusp_of_orders_11223 _ (point2 e m₁).2.1
  have z₁ := fun T m => nz four_ne_zero (fs.low.choose_spec T m)
  have z₂ := fun y m => nz (by positivity) (sc.low.choose_spec y m)
  obtain ⟨c₀, n₀⟩ := Function.ne_iff.1 (norm_ne_zero_iff.1 (z₁ _ (point2 e m₁).1).1)
  obtain ⟨witnessIndex, n₀'⟩ := Function.ne_iff.1 (norm_ne_zero_iff.1 (z₂ _ (point2 e m₁).2.1).1)
  have d0 : ∀ μ ∈ hermitianDomain2 D μ₀, 0 < hDependsY (e.σ μ).1 := fun μ m => (point2 e m).1.2.2.det_pos
  have hPosDen : ∀ μ ∈ hermitianDomain2 D μ₀, 0 < blockMinGram B.D (e.σ μ).2 := fun μ m =>
    (norm_nonneg _).lt_of_ne' (ne_zero_pow hJPos.ne' (right_ne_zero_of_mul (z₂ _ (point2 e m).2.1).2))
  obtain ⟨i₁, e₁⟩ := Nat.exists_eq_add_of_le (show U.card + k ≤ 2 * (a₁ * (j * (δ + b))) from (show _ ≤ δ + b by omega).trans
    ((Nat.le_mul_of_pos_left _ hJPos).trans ((Nat.le_mul_of_pos_left _ a0).trans (Nat.le_mul_of_pos_left _ two_pos))))
  obtain ⟨i₂, e₂⟩ := Nat.exists_eq_add_of_le (show k' + k ≤ a₂ * (q * a₁ * (δ + b)) from (show _ ≤ δ + b by omega).trans
    ((Nat.le_mul_of_pos_left _ (mul_pos q0 a0)).trans (Nat.le_mul_of_pos_left _ hATwoPos)))
  let T := AdmissibleSubspaceSequence D μ₀ (fun μ => co M (e.σ μ).1) (fun μ => t (e.σ μ).2) (E 1 b)
  have T₁ : ∀ c, T 1 0 (stepIndex e (MixedShimura2.pairIndicator c.1)) fun μ => co M (e.σ μ).1 c := fun c => by
    have v : ∀ {l} p, tracedHeight l b (MixedShimura2.pairIndicator c.1 p) := fun p => by
      obtain ⟨_ | o, c⟩ := c
      exacts [⟨1, ⟨by simp [MixedShimura2.pairIndicator], by simp [MixedShimura2.pairIndicator]⟩, .discriminant_estimates_le_bound⟩, .ite6 _ .one2]
    have cr : ∀ {l}, Le l b (Fintype.card (Fin r)) := .pairSub ((Fintype.card_fin r).trans_le sr.2.1)
    refine ⟨⟨(coord_tagged_character idealUnit h₀ e a x M c).ho, (coord_tagged_character idealUnit h₀ e a x M c).finiteIndex⟩, hqLower fun i => tracedHeight.heightAtMost_E_succ (k := 0) (j := 50) hJProp ?_,
      fun μ μ' s s' y _ => by simpa using congrFun y c, 1, zero_le_one, fun μ => by simpa using norm_le_pi_norm _ c⟩
    rw [stepIndex, div_eq_mul_inv]
    exact .mul (.neg2 (.sum2 hJProp cr fun p => .mul (v p) (.sum2 hJProp cr fun p' => .mul (.pairSub (sr.2.2.1 i _ _) le_rfl) (v p'))))
      ⟨2, PureShimuraBounds2.B.heightAtMost_iff.2 ⟨1, 2, by simp, two_pos, le_rfl, by simp⟩, .discriminant_estimates_le_bound⟩
  have T₂ : ∀ c, T 0 1 0 fun μ => t (e.σ μ).2 c := fun c => ⟨equivariant_zero_of_holomorphic a x idealUnit h₀ e (sc.holomorphic.2.2.2 c), hqPos2 _ _,
    fun μ μ' s s' _ y => by simpa using congrFun y c, 1, zero_le_one, fun μ => by simpa using norm_le_pi_norm _ c⟩
  have T₃ : T U.card k' 0 fun μ => (∏ c ∈ U, co M (e.σ μ).1 (none, c)) * eval (t (e.σ μ).2) h := by
    have i0 : stepIndex e (MixedShimura2.pairIndicator none) = 0 := funext fun _ => by simp [stepIndex, show MixedShimura2.pairIndicator (r := r) none = 0 from rfl]
    simpa [i0, eval_eq] using (AdmissibleSubspaceSequence.degree_le_of_bounded_shear (fun c => T₁ (none, c)) (fun _ => 1) U).mul
      (AdmissibleSubspaceSequence.sum2 (hqPos2 _ 0) h.support fun β m => by simpa using AdmissibleSubspaceSequence.admissibleSubspaceSequence_monomial T₂ hh m)
  obtain ⟨S, ψ, p, eq⟩ := AdmissibleSubspaceSequence.eval2 (fun c : _ × κ => (T₁ c.1).mul (T₂ c.2)) hP (((T₁ c₀).pow i₁).mul ((T₂ witnessIndex).pow i₂))
  simp only [add_zero, zero_add, mul_one, mul_zero] at p
  have hPowJ : B.D.IsHolomorphicAtIdentity fun y => 𝒥 y ^ (q * a₁ * (δ + b)) :=
    sc.holomorphic.2.2.1.elim fun φ p => ⟨φ ^ _, p.1.pow _, fun y u => congrArg (· ^ _) (p.2 y u)⟩
  choose! f f₁ f₂ using fun c (m : c ∈ S) => exists_form_of_character_equivariant a idealUnit h₀ e hProd5 lw (a₁ * (j * (δ + b))) (((p c m).mul T₃).hFiberDistSq.mul (equivariant_zero_of_holomorphic a x idealUnit h₀ e hPowJ))
    (fun β hβ δ' hδ => ⟨(fs.law.2 β hβ).1, (sc.law δ' hδ).1, fun μ μ' m' y => by
      obtain ⟨s₁, l₁, l₂⟩ := (fs.law.2 β hβ).2 _ (point2 e m').1
      obtain ⟨s₂, l₃, l₄⟩ := (sc.law δ' hδ).2 _ (point2 e m').2.1
      have y₁ : (e.σ μ).1 = Siegel2.act2 β.1 (e.σ μ').1 := by rw [y, modularAction]
      have y₂ : (e.σ μ).2 = act2 δ' (e.σ μ').2 := by rw [y, modularAction]
      rw [← y₁] at l₁
      rw [← y₂] at l₃ l₄
      have := ((p c m).mul T₃).law μ μ' s₁ s₂ l₁ l₃
      rw [show k + i₁ + U.card = 2 * a₁ * (j * (δ + b)) by rw [mul_assoc]; omega, show k + i₂ + k' = a₂ * (q * a₁ * (δ + b)) by omega,
        pow_mul, l₂] at this
      beta_reduce at this ⊢
      rw [this, mul_right_comm, mul_assoc (_ ^ _), pow_mul s₂, ← mul_pow, l₄]
      ring⟩) (fun A => by
      obtain ⟨C, -, hC⟩ := (p c m).rowSchedule
      obtain ⟨C₁, b₁⟩ := hU (k + i₁) A
      obtain ⟨C₂, b₂⟩ := hH (k + i₂)
      simp only [← add_assoc, ← e₁, ← e₂] at b₁ b₂
      refine ⟨_, fun μ m y => le_of_eq_of_le ?_ (combined_growth_bound (q := q) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (d0 μ m).le
        (hPosDen μ m).le hATwoPos.ne' (by ring) (hC μ) (b₁ _ (point2 e m).1 y) (b₂ _ (point2 e m).2.1))⟩
      simp only [norm_mul, norm_pow]) fun μ m => mul_pos (d0 μ m) (pow_pos (hPosDen μ m) q)
  have rowSchedule := hJProp.mono (le_add_self : b ≤ δ + b)
  have hLeE : ∀ {l y}, y ≤ b → Le l (E 1 (δ + b)) y := fun y => .pairSub (le_E_of_le 1 (y.trans le_add_self))
  have m1 : Le 9 (E 1 (δ + b)) (a₁ * (j * (δ + b))) := .mul (hLeE ab₁) (.mul (hLeE hThirdAb) (.pairSub (le_E_of_le 1 le_rfl)))
  have hLeEb : ∀ {l}, Le l (E 1 (δ + b)) (E 1 b) := .pairSub (GrowthBounds.E_mono 1 le_add_self)
  refine ⟨fun μ => (∑ c ∈ S, ψ c μ) * ((∏ c ∈ U, co M (e.σ μ).1 (none, c)) * eval (t (e.σ μ).2) h) * 𝒥 (e.σ μ).2 ^ (q * a₁ * (δ + b)),
    ⟨_, le_E_succ_of_Le rowSchedule (.mul (.of_le2 hProd5.le.2 (.add (hLeE sr.2.1) .discriminant_estimates_le_bound)) m1.mono), S, f, fun c m => ⟨fun i => ?_, fHigh (by simpa only [add_zero] using f₁ c m),
      fun _ _ y z => by rw [show y = 0 from z, dotProduct_zero, dotProduct_zero]⟩, fun μ F c => ?_⟩, ?_, fun ν m => ?_⟩
  · obtain ⟨z, y, w⟩ := (p c m).ht i
    exact PureShimuraBounds2.B.heightAtMost_iff.2 ⟨z, _, y.trans (le_E_succ_of_Le rowSchedule (.mul (.of_le2 (show _ ≤ 2 * _ by rw [e₁]; omega) (.mul .discriminant_estimates_le_bound m1.mono)) (.mul hLeEb hLeEb.factorial3))),
      Nat.factorial_pos _, le_E_succ_of_Le rowSchedule hLeEb.factorial3, w⟩
  · rw [Finset.sum_congr rfl fun y m => f₂ y m μ F c, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul, div_eq_zero_iff,
      or_iff_left (pow_ne_zero _ (hProd5.ne μ F c))]
  · exact mul_ne_zero (mul_ne_zero ((eq μ₁).trans_ne (mul_ne_zero (fun z => c₁ ⟨m₁, z⟩) (mul_ne_zero (pow_ne_zero _ n₀) (pow_ne_zero _ n₀'))))
      (mul_ne_zero hUSecond h0))
      (pow_ne_zero _ (norm_ne_zero_iff.1 (ne_zero_pow two_ne_zero (left_ne_zero_of_mul (z₂ _ (point2 e m₁).2.1).2))))
  · exact mul_eq_zero_of_left (mul_eq_zero_of_left ((eq ν).trans (mul_eq_zero_of_left m.2 _)) _) _

end ShimuraComponentBounds.IsProductDecomp
