/- Reading edition
Combines local matrix approximation, coefficient size bounds, and logarithmic estimates to
bound heights after scaling and changing variables for forms with good reduction outside
S.
-/

import P.Hypersurfaces.E.EffectiveFormBoundsAndCertificates
import P.Hypersurfaces.H.HeightBoundsFromLocalEquivalence
set_option autoImplicit false

namespace SmoothHypersurfaces2.Vojta
open MvPolynomial NumberField IsDedekindDomain

theorem hUPowFifteen.exists_rowSchedule_mul_log_bound (hHeightScale3 : HeightScaleEstimates) (c : ℕ) {c₁ r b b' P : ℕ} {D : ℝ} (r1 : 1 ≤ r) (D1 : 1 ≤ D) (hbPos7 : 0 < b) (hbPrimePos : 0 < b') (P0 : 0 < P)
    (h : (b : ℝ) ≤ rowSchedule c₁ r D) (h' : (b' : ℝ) ≤ rowSchedule c₁ r D) : ∃ H : ℝ, 1 ≤ H ∧ rowSchedule c r ((b * b' * P : ℕ) * D) ≤ H ∧
      r * Real.log H ≤ (2 * r) ^ (c + c + (c₁ + c₁) + 4) * (1 + Real.log P + Real.log D) := by
  have hOneLeP : (1 : ℝ) ≤ P := Nat.one_le_cast.2 P0
  have hOneLePD : 1 ≤ P * D := one_le_mul_of_one_le_of_one_le hOneLeP D1
  have ge : ∀ k, P * D ≤ rowSchedule k r (P * D) := fun k => (hHeightScale3 k 0 r r 0 _ 0 r1 hOneLePD).1
  have mu : ∀ k k', rowSchedule k r (P * D) * rowSchedule k' r (P * D) ≤ rowSchedule (k + k' + 1) r (P * D) := fun k k' => (hHeightScale3 k k' r r 0 _ 0 r1 hOneLePD).2.2.2.1
  have m : rowSchedule c₁ r D ≤ rowSchedule c₁ r (P * D) := (hHeightScale3 c₁ c₁ r r 0 D _ r1 D1).2.2.1 le_rfl le_rfl (le_mul_of_one_le_left (by linarith) hOneLeP)
  have a1 : (b : ℝ) * b' ≤ rowSchedule (c₁ + c₁ + 1) r (P * D) :=
    (mul_le_mul (h.trans m) (h'.trans m) b'.cast_nonneg (b.cast_nonneg.trans (h.trans m))).trans (mu _ _)
  have a2 : ((b * b' * P : ℕ) : ℝ) * D ≤ rowSchedule (c₁ + c₁ + 1 + 0 + 1) r (P * D) := by
    rw [Nat.cast_mul, Nat.cast_mul, mul_assoc]
    exact (mul_le_mul a1 (ge 0) (by linarith) (by linarith [ge (c₁ + c₁ + 1)])).trans (mu _ _)
  have hOneLeProd : 1 ≤ ((b * b' * P : ℕ) : ℝ) * D := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (Nat.mul_pos (Nat.mul_pos hbPos7 hbPrimePos) P0)) D1
  refine ⟨rowSchedule (c * (1 + 1) + (c₁ + c₁ + 1 + 0 + 1) + 1) r (P * D), hOneLePD.trans (ge _), ((hHeightScale3 c c r r 0 _ _ r1 hOneLeProd).2.2.1 le_rfl le_rfl a2).trans
    ((hHeightScale3 c _ r r 1 _ 0 r1 hOneLePD).2.2.2.2.2.2.1 (one_mul r).ge).1, (hHeightScale3 _ 0 r r 0 _ 0 r1 hOneLePD).2.2.2.2.2.2.2.2.trans_eq ?_⟩
  rw [Real.log_mul (by linarith) (by linarith), ← add_assoc (1 : ℝ), show c * (1 + 1) + (c₁ + c₁ + 1 + 0 + 1) + 1 + 1 = c + c + (c₁ + c₁) + 4 by ring]

theorem szpiro_of_form_size_bound : ArithmeticComputability2 → HeightScaleEstimates → EliminationExists → SubstitutionLaws → GoodReductionCriterion → ValuationIntegralityCriteria → SizeHeightComparison → LocalMatrixApproximationBound → FormSizeBoundOverBase → Szpiro2 := by
  classical
  intro replaceActivityBit hHeightScale el sixteenSymplecticForm gi interleave sh ⟨cg, hCgComp, hLocalApprox⟩ ⟨cm, km, hFormSizeBound⟩
  have ad := fun {f g : ℕ → ℕ} (h : Computable f) (h' : Computable g) => ((replaceActivityBit f g).2 h h').1
  refine ⟨fun σ => cm σ + cm σ + (cg σ + cg σ) + 4, ad (ad (ad km km) (ad hCgComp hCgComp)) (.const 4), fun n d d3 K _ _ S F hF hFSpec => ?_⟩
  obtain ⟨e⟩ := el n d
  have g1 := hLocalApprox (n + d) n (Nat.le_add_right n d)
  have g2 := hLocalApprox (n + d) 1 (by omega)
  have hc := hFormSizeBound (n + d) n (Nat.le_add_right n d) d (Nat.le_add_left d n) d3
  obtain ⟨P0, D1, hD1⟩ := LocalEquivalenceHeightBounds.norm2 S
  obtain ⟨hValSubringCases, hInterleaveRight⟩ := interleave.2 K
  have d0 : (d : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨v₀, n0⟩ : ∃ v, v ∉ S := by_contra fun h => by
    obtain ⟨k, q⟩ := (interleave.1 K _ ((∏ w ∈ S, Ideal.absNorm w.asIdeal + 1 : ℕ) : K)⁻¹ P0).1 fun O o => by
      obtain rfl | ⟨v, rfl⟩ := hValSubringCases O
      · exact ValuationSubring.mem_top _
      · exact (hInterleaveRight S v (not_not.1 (not_exists.1 h v)) o).elim
    exact P0.ne' (LocalEquivalenceHeightBounds.eq_zero_of_integral_pow_div_succ q)
  have hSubstOne : C ((1 : Kˣ) : K) * subst (1 : GL (Fin n) K).val F = F := by rw [Units.val_one, Units.val_one, C_1, one_mul, (sixteenSymplecticForm n K F).1]
  have hScaledSubst : ∀ (α : Kˣ) (γ : GL (Fin n) K), IsSmoothForm2 (C (α : K) * subst γ.val F) := fun α γ => by
    obtain ⟨a, g, G, q, s⟩ := hFSpec v₀ n0
    rw [LocalEquivalenceHeightBounds.smul_subst_eq_rescaled_subst sixteenSymplecticForm F a α g γ, ← q]
    exact LocalEquivalenceHeightBounds.smooth_form_unit_mul (Units.isUnit _) ((sixteenSymplecticForm n K _).2.2.2.2.1 _ (((sixteenSymplecticForm n _ G).2.2.2.2.2.1 K _).2.2.2.2 s))
  obtain ⟨l, hNeWitness⟩ := e.ne K F d0 hF (hSubstOne ▸ hScaledSubst 1 1)
  obtain ⟨S₀, h₀⟩ := LocalEquivalenceHeightBounds.exists_finite_exceptional_primes (insert (val F (e.φ l)) (insert (val F (e.φ l))⁻¹ (insert (d : K)⁻¹ (insert 0 (F.support.image F.coeff)))))
  have ch : ∀ v : HeightOneSpectrum (𝓞 K), ∃ (a : Kˣ) (g : GL (Fin n) K), (v ∉ S₀ → a = 1 ∧ g = 1) ∧
      (v ∉ S → GoodReduction3 (v.valuation K).valuationSubring (C (a : K) * subst g.val F)) := fun v => by
    by_cases m : v ∈ S₀
    · by_cases m' : v ∈ S
      · exact ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun h => (h m').elim⟩
      · obtain ⟨a, g, h⟩ := hFSpec v m'
        exact ⟨a, g, fun h => (h m).elim, fun _ => h⟩
    · have k := h₀ v m
      simp only [Finset.forall_mem_insert, Finset.forall_mem_image] at k
      refine ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun _ => ?_⟩
      rw [hSubstOne]
      exact (gi n d e K _ F hF (LocalEquivalenceHeightBounds.valuation_eq_one_of_mem_of_inv_mem _ d0 (natCast_mem _ d) k.2.2.1)).2 ⟨fun α => (em (α ∈ F.support)).elim (fun h => k.2.2.2.2 h)
        fun h => (notMem_support_iff.1 h).symm ▸ k.2.2.2.1, l, LocalEquivalenceHeightBounds.valuation_eq_one_of_mem_of_inv_mem _ hNeWitness k.1 k.2.1⟩
  choose a g hUnit20 hGSpec24 using ch
  obtain ⟨s, hs⟩ := LocalEquivalenceHeightBounds.exists_units_to_gl_one_with_ratio K
  obtain ⟨γ, b, hbPos7, hHeightScale3, hb⟩ := g1 K S₀ g fun v m => (hUnit20 v m).2
  obtain ⟨γ', b', hbPrimePos, bl', hb'⟩ := g2 K S₀ (fun v => s (a v)) fun v m => (congrArg s (hUnit20 v m).1).trans (map_one s)
  obtain ⟨α, hα⟩ := hs γ'
  have hG : (C (α : K) * subst γ.val F).IsHomogeneous d := ((sixteenSymplecticForm n K F).2.2.1 _ d hF).C_mul _
  obtain ⟨h, hh⟩ := hc K (b * b' * ∏ w ∈ S, Ideal.absNorm w.asIdeal) _ (Nat.mul_pos (Nat.mul_pos hbPos7 hbPrimePos) P0) hG fun O o => by
    obtain rfl | ⟨v, rfl⟩ := hValSubringCases O
    · have t : ∀ x : K, x ≠ 0 → (⊤ : ValuationSubring K).valuation x = 1 := fun x z =>
        LocalEquivalenceHeightBounds.valuation_eq_one_of_mem_of_inv_mem _ z (ValuationSubring.mem_top _) (ValuationSubring.mem_top _)
      exact (gi n d e K _ _ hG (t _ d0)).2 ⟨fun _ => ValuationSubring.mem_top _, (e.ne K _ d0 hG (hScaledSubst α γ)).imp fun _ => t _⟩
    obtain ⟨u, hBranchU⟩ := LocalEquivalenceHeightBounds.valuation_nat_factors_eq_one _ o
    obtain ⟨u1, hBranchU1⟩ := LocalEquivalenceHeightBounds.valuation_nat_factors_eq_one _ u
    have mm := fun x => (Valuation.mem_valuationSubring_iff (v.valuation K) x).2
    have w := hb' v 0 0
    simp only [(hα (a v)).1, (hα (a v)).2] at w
    rw [LocalEquivalenceHeightBounds.smul_subst_eq_rescaled_subst sixteenSymplecticForm F (a v) α (g v) γ]
    refine LocalEquivalenceHeightBounds.move sixteenSymplecticForm _ (LocalEquivalenceHeightBounds.valuation_eq_one_of_mem_of_inv_mem _ (Units.ne_zero _) (mm _ w.1) (LocalEquivalenceHeightBounds.mem_of_unit_valuation_mul_mem _ hBranchU1 (mm _ w.2))) (fun i j => ⟨mm _ (hb v i j).1, ?_⟩) (hGSpec24 v fun m => hInterleaveRight S v m hBranchU)
    rw [mul_inv_rev, inv_inv]
    exact LocalEquivalenceHeightBounds.mem_of_unit_valuation_mul_mem _ u1 (mm _ (hb v i j).2)
  obtain ⟨H, H1, H2, hHSpec⟩ := hUPowFifteen.exists_rowSchedule_mul_log_bound hHeightScale (cm (n + d)) Module.finrank_pos D1 hbPos7 hbPrimePos P0 hHeightScale3 bl'
  refine ⟨α, γ * h, fun β => ?_⟩
  have y := (sh K _).2.1 H H1 ⟨(hh β).1, fun ι => ((hh β).2 ι).trans H2⟩
  rw [LocalEquivalenceHeightBounds.subst_const_mul, (sixteenSymplecticForm n K F).2.1] at y
  rw [logConductorSize, ← hD1]
  exact y.trans hHSpec

end SmoothHypersurfaces2.Vojta
