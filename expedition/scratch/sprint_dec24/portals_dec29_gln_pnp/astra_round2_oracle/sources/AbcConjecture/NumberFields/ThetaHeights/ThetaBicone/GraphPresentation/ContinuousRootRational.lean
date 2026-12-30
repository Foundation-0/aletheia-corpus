module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.CoverRoot

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial Finset

variable {d : ℕ}

private def fibreRoots (F : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ) : Finset ℂ :=
  (F.map (MvPolynomial.eval s)).roots.toFinset

private def fibreTrace (F : Polynomial (MvPolynomial (Fin d) ℂ)) (v : (Fin d → ℂ) × ℂ → ℂ)
    (k : ℕ) (s : Fin d → ℂ) : ℂ :=
  ∑ r ∈ fibreRoots F s, v (s, r) * r ^ k

private theorem mem_fibreRoots {F : Polynomial (MvPolynomial (Fin d) ℂ)} (hF : F.Monic)
    (s : Fin d → ℂ) (y : ℂ) : y ∈ fibreRoots F s ↔ evalPair F s y = 0 := by
  rw [fibreRoots, Multiset.mem_toFinset, Polynomial.mem_roots (hF.map _).ne_zero]
  rfl

private theorem card_fibreRoots {F : Polynomial (MvPolynomial (Fin d) ℂ)} (hF : F.Monic)
    {s : Fin d → ℂ} (hs : (F.map (MvPolynomial.eval s)).Separable) :
    #(fibreRoots F s) = F.natDegree := by
  rw [fibreRoots, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs),
    IsAlgClosed.card_roots_eq_natDegree, hF.natDegree_map]

private theorem evalPair_eq_prod {F : Polynomial (MvPolynomial (Fin d) ℂ)} (hF : F.Monic)
    {s : Fin d → ℂ} (hs : (F.map (MvPolynomial.eval s)).Separable) (y : ℂ) :
    evalPair F s y = ∏ r ∈ fibreRoots F s, (y - r) := by
  have hp := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hF.map
    (MvPolynomial.eval s)) IsAlgClosed.card_roots_eq_natDegree
  rw [evalPair, ← hp, Polynomial.eval_multiset_prod, Multiset.map_map, fibreRoots,
    Finset.prod_eq_multiset_prod, Multiset.toFinset_val, (Polynomial.nodup_roots hs).dedup]
  simp

private theorem exists_near_root {F : Polynomial (MvPolynomial (Fin d) ℂ)} (hF : F.Monic)
    {s : Fin d → ℂ} (hs : (F.map (MvPolynomial.eval s)).Separable) {y : ℂ} {ε : ℝ}
    (hε : 0 ≤ ε) (h : ‖evalPair F s y‖ < ε ^ F.natDegree) :
    ∃ r ∈ fibreRoots F s, ‖y - r‖ < ε := by
  by_contra hne
  simp only [not_exists, not_and, not_lt] at hne
  refine h.not_ge ?_
  rw [evalPair_eq_prod hF hs, norm_prod, ← card_fibreRoots hF hs, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => hε) hne

private theorem evalPair_eq_sum (F : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y : ℂ) : evalPair F s y =
      ∑ j ∈ range (F.natDegree + 1), MvPolynomial.eval s (F.coeff j) * y ^ j := by
  rw [evalPair, Polynomial.eval_eq_sum_range'
    (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
  simp [Polynomial.coeff_map]

private theorem continuous_evalPair (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => evalPair F p.1 p.2 := by
  simp_rw [evalPair_eq_sum]
  exact continuous_finsetSum _ fun j _ =>
    ((MvPolynomial.continuous_eval (p := F.coeff j)).comp continuous_fst).mul
      (continuous_snd.pow j)

private theorem continuousOn_fibreTrace {F : Polynomial (MvPolynomial (Fin d) ℂ)}
    {D : MvPolynomial (Fin d) ℂ} (hF : F.Monic)
    (hsep : ∀ s : Fin d → ℂ, eval s D ≠ 0 → (F.map (MvPolynomial.eval s)).Separable)
    {v : (Fin d → ℂ) × ℂ → ℂ}
    (hv : ContinuousOn v {p : (Fin d → ℂ) × ℂ | eval p.1 D ≠ 0 ∧ evalPair F p.1 p.2 = 0})
    (k : ℕ) : ContinuousOn (fibreTrace F v k) {s : Fin d → ℂ | eval s D ≠ 0} := by
  have hU : IsOpen {s : Fin d → ℂ | eval s D ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval (p := D)) continuous_const
  refine hU.continuousOn_iff.2 fun s₀ hs₀ => ?_
  set C := {p : (Fin d → ℂ) × ℂ | eval p.1 D ≠ 0 ∧ evalPair F p.1 p.2 = 0} with hC
  set g : (Fin d → ℂ) × ℂ → ℂ := fun p => v p * p.2 ^ k with hg_def
  have hg : ContinuousOn g C := hv.mul (continuous_snd.pow k).continuousOn
  set n := F.natDegree with hn
  set R₀ := fibreRoots F s₀ with hR₀
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  have hη' : 0 < η / (n + 1) := by positivity
  have h1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
  have h2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ a ∈ R₀, ∀ p ∈ C,
      dist p (s₀, a) < ε → dist (g p) (g (s₀, a)) < η / (n + 1) := by
    refine (Filter.eventually_all_finset R₀).2 fun a ha => ?_
    have haC : (s₀, a) ∈ C := ⟨hs₀, (mem_fibreRoots hF s₀ a).1 ha⟩
    obtain ⟨δ, hδ, hδg⟩ := Metric.continuousWithinAt_iff.1 (hg _ haC) _ hη'
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hδ)] with ε hε p hp hpd
    exact hδg hp (hpd.trans hε)
  have h3 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ a ∈ R₀, ∀ b ∈ R₀,
      a ≠ b → 2 * ε < ‖a - b‖ := by
    refine (Filter.eventually_all_finset R₀).2 fun a _ => ?_
    refine (Filter.eventually_all_finset R₀).2 fun b _ => ?_
    by_cases hab : a = b
    · exact Filter.Eventually.of_forall fun _ h => absurd hab h
    · have hpos : 0 < ‖a - b‖ / 2 := half_pos (norm_pos_iff.2 (sub_ne_zero.2 hab))
      filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hpos)] with ε hε _
      linarith
  obtain ⟨ε, hε0, hεg, hεsep⟩ := (h1.and (h2.and h3)).exists
  have hnear : ∀ a ∈ R₀, ∀ᶠ s in nhds s₀, ‖evalPair F s a‖ < ε ^ n := by
    intro a ha
    have hcont : Continuous fun s => evalPair F s a :=
      (continuous_evalPair F).comp (continuous_id.prodMk continuous_const)
    have h0 : ‖evalPair F s₀ a‖ < ε ^ n := by
      rw [(mem_fibreRoots hF s₀ a).1 ha, norm_zero]
      exact pow_pos hε0 n
    exact (hcont.norm.tendsto s₀).eventually (eventually_lt_nhds h0)
  filter_upwards [hU.mem_nhds hs₀, Metric.ball_mem_nhds s₀ hε0,
    (Filter.eventually_all_finset R₀).2 hnear] with s hs hsb hsn
  have hsepS := hsep s hs
  have hsep₀ := hsep s₀ hs₀
  choose! τ hτmem hτnear using fun a (ha : a ∈ R₀) =>
    exists_near_root hF hsepS hε0.le (hsn a ha)
  have hinj : ∀ a ∈ R₀, ∀ b ∈ R₀, τ a = τ b → a = b := by
    intro a ha b hb hab
    by_contra hne
    have hlt := hεsep a ha b hb hne
    have : ‖a - b‖ < 2 * ε := by
      calc ‖a - b‖ = ‖(a - τ a) - (b - τ b)‖ := by rw [hab]; congr 1; ring
        _ ≤ ‖a - τ a‖ + ‖b - τ b‖ := norm_sub_le _ _
        _ < 2 * ε := by linarith [hτnear a ha, hτnear b hb]
    linarith
  have himage : R₀.image τ = fibreRoots F s := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hr
      exact hτmem a ha
    · rw [Finset.card_image_of_injOn (fun a ha b hb h => hinj a ha b hb h),
        card_fibreRoots hF hsepS, hR₀, card_fibreRoots hF hsep₀]
  have hsum : fibreTrace F v k s = ∑ a ∈ R₀, g (s, τ a) := by
    rw [fibreTrace, ← himage, Finset.sum_image hinj]
  have hsum₀ : fibreTrace F v k s₀ = ∑ a ∈ R₀, g (s₀, a) := rfl
  have hterm : ∀ a ∈ R₀, ‖g (s, τ a) - g (s₀, a)‖ ≤ η / (n + 1) := by
    intro a ha
    rw [← dist_eq_norm]
    have hmemC : (s, τ a) ∈ C := ⟨hs, (mem_fibreRoots hF s (τ a)).1 (hτmem a ha)⟩
    refine (hεg a ha (s, τ a) hmemC ?_).le
    rw [Prod.dist_eq]
    refine max_lt (Metric.mem_ball.1 hsb) ?_
    rw [dist_eq_norm, ← norm_neg, neg_sub]
    exact hτnear a ha
  rw [dist_eq_norm, hsum, hsum₀, ← Finset.sum_sub_distrib]
  calc ‖∑ a ∈ R₀, (g (s, τ a) - g (s₀, a))‖ ≤ ∑ a ∈ R₀, ‖g (s, τ a) - g (s₀, a)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _a ∈ R₀, η / (n + 1) := Finset.sum_le_sum hterm
    _ = n * (η / (n + 1)) := by
        rw [Finset.sum_const, hR₀, card_fibreRoots hF hsep₀, nsmul_eq_mul]
    _ < η := by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith

private def evalOnComplement (D : MvPolynomial (Fin d) ℂ) :
    MvPolynomial (Fin d) ℂ →+* ({s : Fin d → ℂ // eval s D ≠ 0} → ℂ) :=
  RingHom.pi fun s => MvPolynomial.eval s.1

private theorem eval₂_evalOnComplement_apply {D : MvPolynomial (Fin d) ℂ}
    (P : Polynomial (MvPolynomial (Fin d) ℂ)) (x : {s : Fin d → ℂ // eval s D ≠ 0} → ℂ)
    (s : {s : Fin d → ℂ // eval s D ≠ 0}) :
    P.eval₂ (evalOnComplement D) x s = (P.map (MvPolynomial.eval s.1)).eval (x s) := by
  rw [Polynomial.eval_map]
  change Pi.evalRingHom (fun _ => ℂ) s (P.eval₂ (evalOnComplement D) x) = _
  rw [Polynomial.hom_eval₂]
  have h : (Pi.evalRingHom (fun _ => ℂ) s).comp (evalOnComplement D) = MvPolynomial.eval s.1 :=
    RingHom.ext fun _ => rfl
  rw [h]
  rfl

private theorem exists_monic_fibreTrace {F : Polynomial (MvPolynomial (Fin d) ℂ)}
    {D : MvPolynomial (Fin d) ℂ} (hF : F.Monic)
    (hsep : ∀ s : Fin d → ℂ, eval s D ≠ 0 → (F.map (MvPolynomial.eval s)).Separable)
    {Q : Polynomial (Polynomial (MvPolynomial (Fin d) ℂ))} {v : (Fin d → ℂ) × ℂ → ℂ}
    (hQ : Q.Monic)
    (hroot : ∀ p : (Fin d → ℂ) × ℂ, eval p.1 D ≠ 0 → evalPair F p.1 p.2 = 0 →
      (Q.map (Polynomial.eval₂RingHom (MvPolynomial.eval p.1) p.2)).eval (v p) = 0)
    (k : ℕ) : ∃ P : Polynomial (MvPolynomial (Fin d) ℂ), P.Monic ∧
      ∀ s : Fin d → ℂ, eval s D ≠ 0 →
        (P.map (MvPolynomial.eval s)).eval (fibreTrace F v k s) = 0 := by
  let U := {s : Fin d → ℂ // eval s D ≠ 0}
  let _ : Algebra (MvPolynomial (Fin d) ℂ) (U → ℂ) := (evalOnComplement D).toAlgebra
  have halg : algebraMap (MvPolynomial (Fin d) ℂ) (U → ℂ) = evalOnComplement D := rfl
  let σ : ∀ s : U, Fin F.natDegree ≃ fibreRoots F s.1 := fun s =>
    (Finset.equivFinOfCardEq (card_fibreRoots hF (hsep s.1 s.2))).symm
  let Y : Fin F.natDegree → U → ℂ := fun i s => (σ s i : ℂ)
  let W : Fin F.natDegree → U → ℂ := fun i s => v (s.1, Y i s)
  have hYroot : ∀ i s, evalPair F s.1 (Y i s) = 0 := fun i s =>
    (mem_fibreRoots hF _ _).1 (σ s i).2
  have hY : ∀ i, IsIntegral (MvPolynomial (Fin d) ℂ) (Y i) := fun i =>
    ⟨F, hF, funext fun s => by
      rw [halg, eval₂_evalOnComplement_apply]
      exact hYroot i s⟩
  have hW : ∀ i, IsIntegral (MvPolynomial (Fin d) ℂ) (W i) := by
    intro i
    let S := integralClosure (MvPolynomial (Fin d) ℂ) (U → ℂ)
    let φ : Polynomial (MvPolynomial (Fin d) ℂ) →+* S :=
      (Polynomial.aeval (⟨Y i, (mem_integralClosure_iff _ _).2 (hY i)⟩ : S)).toRingHom
    refine isIntegral_trans (A := S) _ ⟨Q.map φ, hQ.map φ, funext fun s => ?_⟩
    rw [Polynomial.eval₂_map]
    change Pi.evalRingHom (fun _ => ℂ) s (Q.eval₂ ((algebraMap S (U → ℂ)).comp φ) (W i)) = 0
    rw [Polynomial.hom_eval₂]
    have hφ : (Pi.evalRingHom (fun _ : U => ℂ) s).comp ((algebraMap S (U → ℂ)).comp φ) =
        Polynomial.eval₂RingHom (MvPolynomial.eval s.1) (Y i s) := by
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · simp only [RingHom.comp_apply, φ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          Polynomial.aeval_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        rfl
      · simp [φ]
    rw [hφ]
    have h := hroot (s.1, Y i s) s.2 (hYroot i s)
    rwa [Polynomial.eval_map] at h
  have hE : (fun s : U => fibreTrace F v k s.1) = ∑ i, W i * Y i ^ k := by
    funext s
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply]
    rw [fibreTrace, ← Finset.sum_coe_sort (fibreRoots F s.1)]
    exact ((σ s).sum_comp (fun r : fibreRoots F s.1 => v (s.1, r) * (r : ℂ) ^ k)).symm
  have hEint : IsIntegral (MvPolynomial (Fin d) ℂ) (fun s : U => fibreTrace F v k s.1) := by
    rw [hE, ← mem_integralClosure_iff]
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _
      ((mem_integralClosure_iff _ _).2 (hW i))
      (Subalgebra.pow_mem _ ((mem_integralClosure_iff _ _).2 (hY i)) k)
  obtain ⟨P, hPm, hP⟩ := hEint
  refine ⟨P, hPm, fun s hs => ?_⟩
  have h := congrFun hP ⟨s, hs⟩
  rw [halg, eval₂_evalOnComplement_apply] at h
  exact h

private theorem exists_bezout {F : Polynomial (MvPolynomial (Fin d) ℂ)} (hF : F.Monic)
    (hirr : Irreducible F) :
    ∃ (H K : Polynomial (MvPolynomial (Fin d) ℂ)) (B : MvPolynomial (Fin d) ℂ), B ≠ 0 ∧
      H * Polynomial.derivative F + K * F = Polynomial.C B := by
  let L := FractionRing (MvPolynomial (Fin d) ℂ)
  have hirrL : Irreducible (F.map (algebraMap (MvPolynomial (Fin d) ℂ) L)) :=
    (hF.irreducible_iff_irreducible_map_fraction_map).1 hirr
  obtain ⟨a, b, hab⟩ := hirrL.separable
  obtain ⟨α, hα, ha⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors (MvPolynomial (Fin d) ℂ)) a
  obtain ⟨β, hβ, hb⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors (MvPolynomial (Fin d) ℂ)) b
  refine ⟨Polynomial.C α *
      IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial (Fin d) ℂ)) b,
    Polynomial.C β *
      IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial (Fin d) ℂ)) a, α * β,
    mul_ne_zero (nonZeroDivisors.ne_zero hα) (nonZeroDivisors.ne_zero hβ), ?_⟩
  apply Polynomial.map_injective (algebraMap (MvPolynomial (Fin d) ℂ) L)
    (IsFractionRing.injective (MvPolynomial (Fin d) ℂ) L)
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at ha hb
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ha, hb,
    ← Polynomial.derivative_map, map_mul]
  linear_combination (Polynomial.C (algebraMap _ L α) * Polynomial.C (algebraMap _ L β)) * hab

private def quotientCoeff (F : Polynomial (MvPolynomial (Fin d) ℂ)) (k : ℕ) :
    Polynomial (MvPolynomial (Fin d) ℂ) :=
  ∑ j ∈ range (F.natDegree + 1),
    if k < j then Polynomial.C (F.coeff j) * Polynomial.X ^ (j - 1 - k) else 0

private theorem evalPair_mul (P R : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y : ℂ) : evalPair (P * R) s y = evalPair P s y * evalPair R s y := by
  simp [evalPair]

private theorem evalPair_add (P R : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y : ℂ) : evalPair (P + R) s y = evalPair P s y + evalPair R s y := by
  simp [evalPair]

private theorem evalPair_C (c : MvPolynomial (Fin d) ℂ) (s : Fin d → ℂ) (y : ℂ) :
    evalPair (Polynomial.C c) s y = eval s c := by
  simp [evalPair]

private theorem evalPair_sum (t : Finset ℕ) (P : ℕ → Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y : ℂ) : evalPair (∑ k ∈ t, P k) s y = ∑ k ∈ t, evalPair (P k) s y := by
  simp only [evalPair, Polynomial.eval_map, Polynomial.eval₂_finsetSum]

private theorem evalPair_quotientCoeff (F : Polynomial (MvPolynomial (Fin d) ℂ)) (k : ℕ)
    (s : Fin d → ℂ) (y : ℂ) : evalPair (quotientCoeff F k) s y =
      ∑ j ∈ range (F.natDegree + 1),
        if k < j then eval s (F.coeff j) * y ^ (j - 1 - k) else 0 := by
  rw [quotientCoeff, evalPair_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [evalPair_mul, evalPair_C]
    simp [evalPair]
  · simp [evalPair]

private theorem sum_fibreTrace_mul_quotientCoeff {F : Polynomial (MvPolynomial (Fin d) ℂ)}
    (hF : F.Monic) {s : Fin d → ℂ} (v : (Fin d → ℂ) × ℂ → ℂ) {y : ℂ}
    (hy : y ∈ fibreRoots F s) :
    ∑ k ∈ range F.natDegree, fibreTrace F v k s * evalPair (quotientCoeff F k) s y =
      v (s, y) * evalPair (Polynomial.derivative F) s y := by
  set n := F.natDegree
  let cross : ℂ → ℂ := fun r => ∑ j ∈ range (n + 1),
    eval s (F.coeff j) * ∑ i ∈ range j, r ^ i * y ^ (j - 1 - i)
  have hcross : ∀ r, ∑ k ∈ range n, r ^ k * evalPair (quotientCoeff F k) s y = cross r := by
    intro r
    simp_rw [evalPair_quotientCoeff, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hfilter : (range n).filter (· < j) = range j := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    simp_rw [mul_ite, mul_zero]
    rw [← Finset.sum_filter, hfilter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hmul : ∀ r, cross r * (r - y) = evalPair F s r - evalPair F s y := by
    intro r
    rw [evalPair_eq_sum, evalPair_eq_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, Commute.geom_sum₂_mul (Commute.all r y), mul_sub]
  have hself : cross y = evalPair (Polynomial.derivative F) s y := by
    rw [evalPair, ← Polynomial.derivative_map,
      Polynomial.derivative_eval, Polynomial.sum_over_range' _ (fun _ => by simp) (n + 1)
        (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [geom_sum₂_self, Polynomial.coeff_map]
    ring
  have hzero : ∀ r ∈ fibreRoots F s, r ≠ y → cross r = 0 := by
    intro r hr hne
    have h := hmul r
    rw [(mem_fibreRoots hF s r).1 hr, (mem_fibreRoots hF s y).1 hy, sub_zero] at h
    exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hne)
  calc ∑ k ∈ range n, fibreTrace F v k s * evalPair (quotientCoeff F k) s y
      = ∑ r ∈ fibreRoots F s, v (s, r) *
          ∑ k ∈ range n, r ^ k * evalPair (quotientCoeff F k) s y := by
        simp_rw [fibreTrace, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ r ∈ fibreRoots F s, v (s, r) * cross r := by simp_rw [hcross]
    _ = v (s, y) * cross y := Finset.sum_eq_single_of_mem y hy fun r hr hne => by
        rw [hzero r hr hne, mul_zero]
    _ = v (s, y) * evalPair (Polynomial.derivative F) s y := by rw [hself]

theorem coverContinuousRootRationalOf_holds : CoverContinuousRootRationalOf := by
  intro hbase d F D hF hirr hD hsep Q v hQ hroot hv
  obtain ⟨H, K, B, hB, hHK⟩ := exists_bezout hF hirr
  have hc : ∀ k, ∃ c : MvPolynomial (Fin d) ℂ,
      ∀ s : Fin d → ℂ, eval s D ≠ 0 → fibreTrace F v k s = eval s c := by
    intro k
    obtain ⟨P, hP, hProot⟩ := exists_monic_fibreTrace hF hsep hQ hroot k
    exact hbase d D P (fibreTrace F v k) hD hP hProot (continuousOn_fibreTrace hF hsep hv k)
  choose c hc using hc
  refine ⟨B, H * ∑ k ∈ range F.natDegree, Polynomial.C (c k) * quotientCoeff F k, hB, ?_⟩
  rintro ⟨s, y⟩ hs hy
  dsimp only at hs hy ⊢
  have key := sum_fibreTrace_mul_quotientCoeff hF v ((mem_fibreRoots hF s y).2 hy)
  have h1 := congrArg (fun P => evalPair P s y) hHK
  simp only [evalPair_add, evalPair_mul, evalPair_C, hy, mul_zero, add_zero] at h1
  rw [← h1, evalPair_mul, evalPair_sum, mul_assoc, mul_comm (evalPair _ s y) (v (s, y)), ← key]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [evalPair_mul, evalPair_C, hc k s hs]

end AbcNumberFields.ThetaHeights
