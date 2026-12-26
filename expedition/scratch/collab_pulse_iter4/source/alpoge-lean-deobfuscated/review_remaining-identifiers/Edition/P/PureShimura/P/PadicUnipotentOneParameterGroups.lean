/- Reading edition
Builds continuous one-parameter unipotent subgroups of GL over ℚ_r from nilpotent adjoint
exponentials, and proves nonzero weight vectors are ad-nilpotent and generate the whole
Lie module.
-/

import P.PureShimura.N.NilpotentExponentialSl2Identities
import P.PureShimura.R.RegularElementsAndCongruenceSpans

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.M
open Matrix Filter Topology PureShimura2.L PureShimura2.E PureShimura2.E.TorsionApproximation
variable {r : ℕ} [Fact r.Prime] {D : Datum2} {Z : Vec2 D.n ℚ_[r]}

theorem compatLocus_commutator {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℚ_[r] 𝔸] {G : Submonoid 𝔸} {X Y : 𝔸} (b : Control G) (h : IsTangentAtOne r G X) (h' : IsTangentAtOne r G Y) :
    IsTangentAtOne r G (X * Y - Y * X) := by
  choose k k1_2 a a1 a2 using fun i : ℕ => ((eventually_ge_atTop i).and (h (1 / (i + 1)) Nat.one_div_pos_of_nat)).exists
  choose g g1 g2 hComp10 using fun i => (b _ (a1 i)).2
  have ta : Tendsto a atTop (𝓝 X) := tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun i => (a2 i).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have tg : Tendsto g atTop (𝓝 1) := tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (g := fun i => ‖(r : ℚ_[r]) ^ k i • a i‖)
    (fun _ => norm_nonneg _) (fun i => by
      rw [← g2 i, add_mul, one_mul, sub_add_cancel_left, norm_neg]; exact hProd5 (b _ (g1 i)).1 _)
    (by simpa using (((tendsto_pow_prime_zero (l := r)).comp (tendsto_atTop_mono k1_2 tendsto_id)).smul ta).norm))
  refine IsTangentAtOne.isClosed3.mem_of_tendsto (mul_one (X * Y - Y * X) ▸ ((ta.mul_const Y).sub (ta.const_mul Y)).mul tg) (.of_forall fun i => ?_)
  have := (TorsionApproximation.tangentSubmodule r G).smul_mem ((r : ℚ_[r]) ^ k i)⁻¹ ((TorsionApproximation.tangentSubmodule r G).sub_mem (h'.conj b (a1 i) (g1 i) (g2 i)) h')
  rwa [show (1 + (r : ℚ_[r]) ^ k i • a i) * Y * g i - Y = (r : ℚ_[r]) ^ k i • ((a i * Y - Y * a i) * g i) by
    rw [← smul_mul_assoc, smul_sub, ← smul_mul_assoc, ← mul_smul_comm]
    linear_combination (norm := noncomm_ring) Y * g2 i, inv_smul_smul₀ (pow_ne_zero _ relativeMass)] at this
theorem adExp_smul_eq_one_add_smul (h : IsNilpotent (ad D.L ℚ_[r] Z)) : ∃ a : ℚ_[r] → SquareMatrix D.n ℚ_[r], Continuous a ∧ a 0 = ad D.L _ Z ∧
    ∀ t, adExp D (t • Z) = 1 + t • a t := by
  obtain ⟨N, e⟩ := h
  refine ⟨fun t => ∑ m ∈ Finset.range (N + 1), t ^ m • ((m + 1).factorial : ℚ)⁻¹ • ad D.L _ Z ^ (m + 1), by fun_prop,
    by simp [Finset.sum_range_succ'], fun t => ?_⟩
  rw [adExp, ad_smul, IsNilpotent.exp_eq_sum (k := N + 2) (by rw [smul_pow, pow_add _ N, pow_add _ N, e, zero_mul, smul_zero]),
    Finset.sum_range_succ', add_comm, Finset.smul_sum]
  exact congrArg₂ _ (by simp) (Finset.sum_congr rfl fun m _ => by rw [smul_pow, smul_comm, smul_smul t, pow_succ' t])
theorem adExp_mul_adExp_neg (h : IsNilpotent (ad D.L ℚ_[r] Z)) : adExp D Z * adExp D (-Z) = 1 := by rw [adExp, adExp, ad_neg]; exact h.exp_mul_exp_neg_self
theorem isNilpotent_ad_smul (h : IsNilpotent (ad D.L ℚ_[r] Z)) (t : ℚ_[r]) : IsNilpotent (ad D.L _ (t • Z)) := ad_smul t Z ▸ h.smul t
def unipotent (h : IsNilpotent (ad D.L ℚ_[r] Z)) (t : ℚ_[r]) : GL (Fin D.n) ℚ_[r] :=
  ⟨adExp D (t • Z), adExp D (-(t • Z)), adExp_mul_adExp_neg (isNilpotent_ad_smul h t), mul_eq_one_comm.1 (adExp_mul_adExp_neg (isNilpotent_ad_smul h t))⟩
theorem continuous_unipotentGL_and_zero (h : IsNilpotent (ad D.L ℚ_[r] Z)) : Continuous (unipotent h) ∧ unipotent h 0 = 1 := by
  obtain ⟨a, c, -, e⟩ := adExp_smul_eq_one_add_smul h
  have : Continuous fun t : ℚ_[r] => adExp D (t • Z) := by simp only [e]; fun_prop
  exact ⟨Units.continuous_iff.2 ⟨this, (this.comp continuous_neg).congr fun t => congrArg (adExp D) (neg_smul t Z)⟩,
    Units.ext ((e 0).trans (by simp))⟩

theorem exists_finite_valuation_conditions : boundedRationalInteriorBall := by
  intro D r _ S N hN hS
  let G : Submonoid (SquareMatrix D.n ℚ_[r]) :=
    { carrier := {g | harm D.L g ∧ (g ∈ S ∧ ‖g‖ ≤ 1) ∧ ∃ g', (g' ∈ S ∧ ‖g'‖ ≤ 1) ∧ g * g' = 1}
      one_mem' := ⟨fun x => by simp, ⟨one_mem _, quintic_arith_bound⟩, 1, ⟨one_mem _, quintic_arith_bound⟩, mul_one 1⟩
      mul_mem' := fun {g k} ⟨a, b, g', c, d⟩ ⟨a', b', k', c', d'⟩ => ⟨a.mul a', ⟨mul_mem b.1 b'.1, (norm_mul_le_of_norm_le_one b.2 _).trans b'.2⟩, k' * g',
        ⟨mul_mem c'.1 c.1, (norm_mul_le_of_norm_le_one c'.2 _).trans c.2⟩, by rw [mul_assoc, ← mul_assoc k, d', one_mul, d]⟩ }
  have hGroupProperty : Control G := fun g ⟨a, b, g', c, d⟩ => ⟨b.2, g', ⟨a.inv2 d, c, g, b, mul_eq_one_comm.1 d⟩, d, mul_eq_one_comm.1 d⟩
  have al := hS ((TorsionApproximation.tangentSubmodule r G).comap (adLinear D.L ℚ_[r])) (fun x a y b => show IsTangentAtOne r G (ad D.L _ (ad D.L _ x *ᵥ y)) from
    ad_bracket_eq_commutator x y ▸ compatLocus_commutator hGroupProperty a b) fun Z m ε e => by
      obtain ⟨n, s⟩ := hN Z m
      obtain ⟨a, c, a0, hCCondition⟩ := adExp_smul_eq_one_add_smul n
      have k : ∀ᶠ t : ℚ_[r] in 𝓝 0, adExp D (t • Z) ∈ S ∧ ‖adExp D (t • Z)‖ ≤ 1 := by
        filter_upwards [((continuous_id.smul c).norm.tendsto 0).eventually_lt_const (u := 1) (by simp)] with t h
        exact ⟨s t, (exists_inverse_norm_le_one (by simpa [hCCondition] using h)).choose_spec.2.1⟩
      filter_upwards [tendsto_pow_prime_zero.eventually k, (neg_zero (G := ℚ_[r]) ▸ tendsto_pow_prime_zero.neg).eventually k, eventually_norm_pow_mul_lt (l := r) ‖ad D.L ℚ_[r] Z‖ (pow_pos (hrZeroCond (l := r)) 2),
        tendsto_pow_prime_zero.eventually (Metric.tendsto_nhds.1 (c.tendsto 0) ε e)] with j k1_2 k2 hLower8 hPowEq19
      have hm := exp_intertwines_ad_of_derivation (L := D.L) (y := (r : ℚ_[r]) ^ j • Z) (by rw [ad_smul, norm_smul, norm_pow]; exact hLower8.le)
      have := exp_conj_nilpotent (isNilpotent_ad_smul n (r ^ j)) (mul_one 1)
      rw [one_mul, mul_one, one_mul, mul_one] at this
      rw [this] at hm
      rw [neg_smul] at k2
      exact ⟨_, hCCondition _ ▸ show adExp D _ ∈ G from ⟨hm, k1_2, _, k2, adExp_mul_adExp_neg (isNilpotent_ad_smul n _)⟩, by rwa [a0, dist_eq_norm] at hPowEq19⟩
  obtain ⟨ε, e0, h⟩ := TorsionApproximation.exists_finite_valuation_conditions (l := r) hGroupProperty {g | harm D.L g} (fun g m x hxMem => m.1.mul hxMem) fun X t a h1 h2 h3 => by
    obtain ⟨y, rfl⟩ := LevelThreeApproximation.shiftDerivation D.mem X t a h1 h2 h3
    exact al.ge (x := y) trivial
  refine ⟨ε, e0, fun g hgMem d => Metric.mem_closure_iff.2 fun ε' e' => ?_⟩
  obtain ⟨k, m, d'⟩ := h g hgMem.2 ((norm_lt_iff_entries e0).2 d).le ε' e'
  exact ⟨k, m.2.1.1, by rwa [dist_comm, dist_eq_norm]⟩

theorem isNilpotent_ad_of_nonzero_weight {K : Type} [Field K] [CharZero K] {h Z : Vec2 D.n K} {m : ℤ} (m0 : m ≠ 0) (w : Z ∈ LaurentPoly (ad D.L _ h) m) :
    IsNilpotent (ad D.L K Z) := by
  have e := ad_bracket_eq_commutator (L := D.L) h Z
  rw [mem_eigenspace_iff3.1 w, ad_smul] at e
  generalize ad D.L _ h = H, ad D.L _ Z = B at e
  by_contra n
  refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ => (j * m : K)) (fun i j e =>
    Nat.cast_injective (mul_right_cancel₀ (Int.cast_ne_zero.2 m0) e)) (fun j => Module.End.hasEigenvalue_of_hasEigenvector
      (x := B ^ j) ⟨Module.End.mem_eigenspace_iff.2 ?_, fun z => n ⟨j, z⟩⟩)
    (Module.End.finite_hasEigenvalue (LinearMap.mulLeft K H - LinearMap.mulRight K H))
  change H * B ^ j - B ^ j * H = _
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show H * B ^ (j + 1) - B ^ (j + 1) * H = (H * B ^ j - B ^ j * H) * B + B ^ j * (H * B - B * H) by rw [pow_succ]; noncomm_ring,
      ih, ← e, smul_mul_assoc, mul_smul_comm, ← pow_succ, ← add_smul, Nat.cast_succ, add_one_mul]
theorem eq_top_of_contains_nonzero_weights {h : Vec2 D.n ℚ_[r]} (t : ⨆ k, LaurentPoly (ad D.L _ h) k = ⊤) (w : Z ∈ LaurentPoly (ad D.L _ h) 2)
    (al : ∀ W : Submodule ℚ_[r] (Vec2 D.n ℚ_[r]), Z ∈ W → (∀ b, ∀ w ∈ W, ad D.L _ b *ᵥ w ∈ W) → W = ⊤) (W) (s : Lie.Sub D.L W)
    (n : ∀ Y ∈ {Y | ∃ m ≠ 0, Y ∈ LaurentPoly (ad D.L _ h) m}, Y ∈ W) : W = ⊤ := by
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℚ_[r] (Vec2 D.n ℚ_[r]), ∀ x, x ∈ U ↔ ∀ W, Lie.Sub D.L W ∧
    (∀ Y ∈ {Y | ∃ m ≠ 0, Y ∈ LaurentPoly (ad D.L _ h) m}, Y ∈ W) → x ∈ W := ⟨sInf _, fun _ => Submodule.mem_sInf⟩
  have u1 : Lie.Sub D.L U := fun x a y b => (hU _).2 fun W c => c.1 x ((hU x).1 a W c) y ((hU y).1 b W c)
  have hNonzeroEigenspaceMem : ∀ Y m, m ≠ 0 → Y ∈ LaurentPoly (ad D.L _ h) m → Y ∈ U := fun Y m a b => (hU Y).2 fun W c => c.2 Y ⟨m, a, b⟩
  suffices H : ⊤ ≤ (LevelThreeApproximation.SymplecticGrowth (U : Set _) U).comap (adLinear D.L ℚ_[r]) from
    eq_top_iff.2 fun x _ => (hU x).1 ((al U (hNonzeroEigenspaceMem Z 2 two_ne_zero w) fun b => H (x := b) trivial).ge trivial) W ⟨s, n⟩
  refine t.ge.trans (iSup_le fun m b hbMem y my => show ad D.L _ b *ᵥ y ∈ U from ?_)
  obtain rfl | m0 := eq_or_ne m 0
  · refine ((hU y).1 my (U ⊓ U.comap (ad D.L _ b).mulVecLin) ⟨fun x a y c => ⟨u1 x a.1 y c.1, ?_⟩, fun Y ⟨m, a, c⟩ =>
      ⟨hNonzeroEigenspaceMem Y m a c, hNonzeroEigenspaceMem _ m a (mem_eigenspace_iff3.2 ?_)⟩⟩).2
    · show ad D.L _ b *ᵥ ad D.L _ x *ᵥ y ∈ U
      rw [base_scale_input]
      exact U.add_mem (u1 _ a.2 y c.1) (u1 x a.1 _ c.2)
    · rw [mulVecLin_apply, base_scale_input, mem_eigenspace_iff3.1 hbMem, mem_eigenspace_iff3.1 c]; simp [ad_zero, mulVec_smul]
  · exact u1 b (hNonzeroEigenspaceMem b m m0 hbMem) y my

end PureShimura2.SubdataAndModularForms.M
