import Ising.Shared.DifferentialEquations.Frobenius.BridgeDefs

/-!
# From `AckRegularSingularAt` / `ackIndicialPoly` to the `θ`-normal form (stage G5)

For `q : ℕ →₀ ℚ[X]` regular singular at the real point `a` with rational indicial roots, the
`θ`-operator with coefficients `frobBridgeCoeff q a` (file `FrobBridgeDefs`) is Fuchsian with
rational exponents, and it annihilates `s ↦ g (a - s)` whenever `q` annihilates `g` on
`(a - ε, a)`.

* `frobBridgeCoeff_indicial_map` (locked, B.5 + B.6a) — the `θ`-indicial polynomial is
  `(-1)^{e+n}` times `ackIndicialPoly q a`;
* `frobFuchsRat_of_roots_rational` (locked, B.6b–d) — lifting rational complex roots to a
  multiset of rationals;
* `frobBridgeCoeff_lead_ne`, `frobBridge_fuchsRat`, `frobBridge_thetaOp_eq_zero`, `frob_bridge`
  (proved).
-/

open Polynomial Filter Topology

namespace Ising3D

/-- **B.5 (exchange of sums).** The `θ`-indicial polynomial of the bridge is
`Σ_{i ∈ supp q} β_i(0) · x (x - 1) ⋯ (x - i + 1)`. -/
theorem frobBridge_indicial_eq_sum (q : ℕ →₀ ℚ[X]) (a : ℝ) :
    frobIndicial (frobBridgeCoeff q a) (ackOrd q) =
      ∑ i ∈ q.support, C (frobBridgeBeta q a i 0) * descPochhammer ℝ i := by
  ext j
  rw [frobIndicial_coeff, finsetSum_coeff]
  simp only [coeff_C_mul]
  split_ifs with hj
  · rfl
  · symm
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hin : i ≤ ackOrd q := frob_le_ackOrd q hi
    rw [coeff_eq_zero_of_natDegree_lt (by rw [descPochhammer_natDegree]; omega), mul_zero]

/-- The value at a real point of a Hasse derivative of a rational polynomial, cast to `ℂ`. -/
theorem frobBridge_hasseDeriv_eval_cast (p : ℚ[X]) (k : ℕ) (a : ℝ) :
    algebraMap ℝ ℂ ((hasseDeriv k (p.map (algebraMap ℚ ℝ))).eval a) =
      ((hasseDeriv k p).map (algebraMap ℚ ℂ)).eval (a : ℂ) := by
  rw [hasseDeriv_map, ← eval₂_hom, ← eval_map, Polynomial.map_map]
  rfl

/-- **B.5 + B.6a (the sign of the bridge).** The indicial polynomial of the `θ`-operator
`Σ_j m_j θ^j`, `m_j = frobBridgeCoeff q a j`, is `(-1)^{e+n}` times the indicial polynomial
`ackIndicialPoly q a` of `q` at `a` (`n = ackOrd q`, `e` the order of vanishing of the leading
coefficient at `a`).  No hypothesis on `q` is needed. -/
theorem frobBridgeCoeff_indicial_map (q : ℕ →₀ ℚ[X]) (a : ℝ) :
    (frobIndicial (frobBridgeCoeff q a) (ackOrd q)).map (algebraMap ℝ ℂ) =
      C ((-1 : ℂ) ^ (frobBridgeOrd q a + ackOrd q)) * ackIndicialPoly q (a : ℂ) := by
  rw [frobBridge_indicial_eq_sum, Polynomial.map_sum, ackIndicialPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.map_mul, map_C, descPochhammer_map, frobBridgeBeta_zero]
  unfold frobBridgeOrd
  split_ifs with h
  · rw [map_mul, map_pow, map_neg, map_one, frobBridgePoly, frobBridge_hasseDeriv_eval_cast,
      C_mul, mul_assoc]
  · simp

/-- **B.6b–d (lifting the roots).** If the coefficients of `Σ_{j ≤ n} m_j θ^j` are analytic at
`0`, `m_n(0) ≠ 0`, and every complex root of the indicial polynomial is rational, then the
operator is Fuchsian with rational exponents: the indicial polynomial is
`m_n(0) Π_{r ∈ R} (X - r)` for a multiset `R` of `n` rationals. -/
theorem frobFuchsRat_of_roots_rational (m : ℕ → ℝ → ℝ) (n : ℕ)
    (hm : ∀ j ≤ n, AnalyticAt ℝ (m j) 0) (hlead : m n 0 ≠ 0)
    (hrat : ∀ z ∈ ((frobIndicial m n).map (algebraMap ℝ ℂ)).roots, ∃ r : ℚ, (r : ℂ) = z) :
    ∃ R : Multiset ℚ, FrobFuchsRat m n R := by
  classical
  have hdeg : (frobIndicial m n).natDegree = n := frobIndicial_natDegree m n hlead
  have hlc : (frobIndicial m n).leadingCoeff = m n 0 := by
    rw [leadingCoeff, hdeg, frobIndicial_coeff]
    simp
  have hsplit : C ((frobIndicial m n).map (algebraMap ℝ ℂ)).leadingCoeff *
      (((frobIndicial m n).map (algebraMap ℝ ℂ)).roots.map fun z ↦ X - C z).prod =
        (frobIndicial m n).map (algebraMap ℝ ℂ) :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  let lift : ℂ → ℚ := fun z ↦ if hz : ∃ r : ℚ, (r : ℂ) = z then hz.choose else 0
  have hlift : ∀ z ∈ ((frobIndicial m n).map (algebraMap ℝ ℂ)).roots, ((lift z : ℚ) : ℂ) = z := by
    intro z hz
    have hz' := hrat z hz
    simp only [lift, hz', ↓reduceDIte]
    exact hz'.choose_spec
  refine ⟨((frobIndicial m n).map (algebraMap ℝ ℂ)).roots.map lift, hm, hlead, ?_, ?_⟩
  · rw [Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree, natDegree_map, hdeg]
  · apply map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
    conv_lhs => rw [← hsplit]
    rw [Polynomial.map_mul, map_C, Polynomial.map_multiset_prod, Multiset.map_map,
      Multiset.map_map, leadingCoeff_map, hlc]
    congr 2
    refine Multiset.map_congr rfl fun z hz ↦ ?_
    simp [hlift z hz]

/-- The leading `θ`-coefficient at `0`: `m_n(0) = (-1)^{e+n} c_n^{[e]}(a)`. -/
theorem frobBridgeCoeff_lead (q : ℕ →₀ ℚ[X]) (a : ℝ) (hq : q ≠ 0) :
    frobBridgeCoeff q a (ackOrd q) 0 =
      (-1) ^ (frobBridgeOrd q a + ackOrd q) *
        (taylor a (frobBridgePoly q (ackOrd q))).coeff (frobBridgeOrd q a) := by
  unfold frobBridgeCoeff
  rw [Finset.sum_eq_single (ackOrd q)]
  · have hmon : (descPochhammer ℝ (ackOrd q)).coeff (ackOrd q) = 1 := by
      have h := (monic_descPochhammer ℝ (ackOrd q)).coeff_natDegree
      rwa [descPochhammer_natDegree] at h
    rw [hmon, mul_one, frobBridgeBeta_zero, taylor_coeff]
    simp
  · intro i hi hne
    have hlt : i < ackOrd q := lt_of_le_of_ne (frob_le_ackOrd q hi) hne
    rw [coeff_eq_zero_of_natDegree_lt (by rwa [descPochhammer_natDegree]), mul_zero]
  · intro h
    exact absurd (frob_ackOrd_mem_support q hq) h

/-- For `q ≠ 0` the leading `θ`-coefficient does not vanish at `0`. -/
theorem frobBridgeCoeff_lead_ne (q : ℕ →₀ ℚ[X]) (a : ℝ) (hq : q ≠ 0) :
    frobBridgeCoeff q a (ackOrd q) 0 ≠ 0 := by
  rw [frobBridgeCoeff_lead q a hq, frobBridgeOrd_eq]
  have hqn : q (ackOrd q) ≠ 0 := Finsupp.mem_support_iff.mp (frob_ackOrd_mem_support q hq)
  have hc : frobBridgePoly q (ackOrd q) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr hqn
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (frob_taylor_coeff_rootMultiplicity_ne_zero _ hc a)

/-- **G5, Fuchs structure.** For `q ≠ 0` whose indicial polynomial at `a` has only rational
roots, the `θ`-operator with coefficients `frobBridgeCoeff q a` is Fuchsian with rational
exponents. -/
theorem frobBridge_fuchsRat (q : ℕ →₀ ℚ[X]) (a : ℝ) (hq : q ≠ 0)
    (hrat : ∀ ρ ∈ (ackIndicialPoly q (a : ℂ)).roots, ∃ r : ℚ, (r : ℂ) = ρ) :
    ∃ R : Multiset ℚ, FrobFuchsRat (frobBridgeCoeff q a) (ackOrd q) R := by
  refine frobFuchsRat_of_roots_rational _ _ (fun j _ ↦ frobBridgeCoeff_analyticAt q a j 0)
    (frobBridgeCoeff_lead_ne q a hq) ?_
  rw [frobBridgeCoeff_indicial_map,
    roots_C_mul _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))]
  exact hrat

/-- **B.7 (reflection).** If `q` is regular singular at `a` and annihilates `g` on
`(a - ε, a)`, then the `θ`-operator with coefficients `frobBridgeCoeff q a` annihilates
`s ↦ g (a - s)` on `(0, ε)`. -/
theorem frobBridge_thetaOp_eq_zero (q : ℕ →₀ ℚ[X]) (a : ℝ)
    (hreg : AckRegularSingularAt q (a : ℂ)) (g : ℝ → ℝ) (ε : ℝ)
    (hg : AnalyticOnNhd ℝ g (Set.Ioo (a - ε) a))
    (hode : ∀ t ∈ Set.Ioo (a - ε) a,
      ∑ i ∈ q.support, ((q i).map (algebraMap ℚ ℝ)).eval t * iteratedDeriv i g t = 0) :
    ∀ s ∈ Set.Ioo 0 ε, frobThetaOp (frobBridgeCoeff q a) (ackOrd q) (fun x ↦ g (a - x)) s = 0 := by
  intro s hs
  have hmem : a - s ∈ Set.Ioo (a - ε) a := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hsub : AnalyticAt ℝ (fun x : ℝ ↦ a - x) s := analyticAt_const.sub analyticAt_id
  have hf : AnalyticAt ℝ (fun x ↦ g (a - x)) s := AnalyticAt.comp_of_eq (hg _ hmem) hsub rfl
  have h := frobBridge_thetaOp q a hreg hf
  have hderiv : ∀ i : ℕ,
      (-1 : ℝ) ^ i * iteratedDeriv i (fun x ↦ g (a - x)) s = iteratedDeriv i g (a - s) := by
    intro i
    rw [iteratedDeriv_comp_const_sub i g a]
    simp only [smul_eq_mul]
    rw [← mul_assoc, ← mul_pow]
    simp
  simp only [hderiv] at h
  have h0 : ∑ i ∈ q.support, (frobBridgePoly q i).eval (a - s) * iteratedDeriv i g (a - s) = 0 :=
    hode _ hmem
  rw [h0, mul_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hs.1.ne')

/-- **G5 (bridge).** Let `q ≠ 0` be regular singular at the real point `a` with rational
indicial roots.  Then there is a `θ`-operator of order `ackOrd q`, Fuchsian at `0` with rational
exponents, annihilating `s ↦ g (a - s)` on `(0, ε)` for every `g` analytic on `(a - ε, a)`
which `q` annihilates there. -/
theorem frob_bridge (q : ℕ →₀ ℚ[X]) (a : ℝ) (hq : q ≠ 0)
    (hreg : AckRegularSingularAt q (a : ℂ))
    (hrat : ∀ ρ ∈ (ackIndicialPoly q (a : ℂ)).roots, ∃ r : ℚ, (r : ℂ) = ρ) :
    ∃ (m : ℕ → ℝ → ℝ) (R : Multiset ℚ), FrobFuchsRat m (ackOrd q) R ∧
      ∀ (g : ℝ → ℝ) (ε : ℝ), AnalyticOnNhd ℝ g (Set.Ioo (a - ε) a) →
        (∀ t ∈ Set.Ioo (a - ε) a,
          ∑ i ∈ q.support, ((q i).map (algebraMap ℚ ℝ)).eval t * iteratedDeriv i g t = 0) →
        ∀ s ∈ Set.Ioo 0 ε, frobThetaOp m (ackOrd q) (fun x ↦ g (a - x)) s = 0 := by
  obtain ⟨R, hR⟩ := frobBridge_fuchsRat q a hq hrat
  exact ⟨frobBridgeCoeff q a, R, hR, fun g ε hg hode ↦
    frobBridge_thetaOp_eq_zero q a hreg g ε hg hode⟩

end Ising3D
