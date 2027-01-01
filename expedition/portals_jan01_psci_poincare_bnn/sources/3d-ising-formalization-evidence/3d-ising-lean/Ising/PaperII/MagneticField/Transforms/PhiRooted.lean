import Ising.PaperII.MagneticField.Transforms.PhiStab

/-!
# Stage ExAI (first part): the thermal derivative as a sum of rooted edge ratios

`cubic_ising_onsager.tex`, appendix "Locality and the high-temperature domain" (tex l.4001-4004,
inventory J117):

`N^{-1} ∂_v log P_L(v, q) = ∑_{i=1}^{3} (∂_{v_{{0, e_i}}} P_L / P_L)|_{v_e = v}`, `N = L³`,

and "each rooted ratio has integer coefficients".

* `exAI_rootedRatio L i`: the rooted ratio of the edge `{0, e_i}`, an integer power series in
  `(v, q)`: the derivative of the polynomial with independent edge activities
  (`exAI_edgeP (infraEdges L)`) with respect to the activity of `{0, e_i}`, specialised at
  `x_e = v`, times the inverse of the unit `P_L(v, q)` in `ℤ[[v, q]]`;
* `exAI_rooted_ratio`: for `L ≥ 3`, `∂_v log P_L = L³ ∑_i` (rooted ratio of `{0, e_i}`), by the
  translation invariance of the torus.

Steps of the proof: `exAI_rt_pderiv_rename` (chain rule for a renaming of the variables),
`exAI_rt_pderiv_edgeP_notMem` (no dependence on the activities of the non-edges),
`exAI_rt_translate` (translation invariance of the specialised edge derivatives) and
`exAI_rt_pderiv_P` (the polynomial identity `∂_v P_L = L³ ∑_i (∂_{x_{{0, e_i}}} P)|_{x_e = v}`).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- The rooted edge ratio `(∂_{v_{{0, e_i}}} P_L / P_L)|_{v_e = v}` of the torus `T_L`
(tex l.4002-4003), as a power series with integer coefficients in `(v, q)`. -/
def exAI_rootedRatio (L : ℕ) [NeZero L] (i : Fin 3) : MvPowerSeries (Fin 2) ℤ :=
  ((MvPolynomial.rename exAI_spec
      (MvPolynomial.pderiv (some s((0 : InfraSite L), infraUnit L i))
        (exAI_edgeP (infraEdges L))) : MvPolynomial (Fin 2) ℤ) : MvPowerSeries (Fin 2) ℤ) *
    MvPowerSeries.invOfUnit ((exAI_P L : MvPolynomial (Fin 2) ℤ) : MvPowerSeries (Fin 2) ℤ) 1

/-- Chain rule for a renaming of finitely many variables: the derivative of `p(x_{f(i)})` with
respect to the variable `j` is the sum of the renamed derivatives `∂_i p` over the variables
`i` with `f i = j`. -/
theorem exAI_rt_pderiv_rename {σ τ : Type*} [Fintype σ] [DecidableEq τ] (f : σ → τ) (j : τ)
    (p : MvPolynomial σ ℤ) :
    MvPolynomial.pderiv j (MvPolynomial.rename f p) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ f i = j),
        MvPolynomial.rename f (MvPolynomial.pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib]
  | mul_X p a h =>
    have h1 : ∑ i ∈ Finset.univ.filter (fun i ↦ f i = j),
        MvPolynomial.rename f (MvPolynomial.pderiv i (MvPolynomial.X a : MvPolynomial σ ℤ)) =
        MvPolynomial.pderiv j (MvPolynomial.X (f a)) := by
      by_cases hj : f a = j
      · rw [Finset.sum_eq_single a]
        · rw [← hj, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_self, map_one]
        · intro b _ hb
          rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hb), map_zero]
        · intro ha
          exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ a, hj⟩) ha
      · rw [MvPolynomial.pderiv_X_of_ne hj]
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        have hab : a ≠ b := by
          rintro rfl
          exact hj (Finset.mem_filter.1 hb).2
        rw [MvPolynomial.pderiv_X_of_ne hab, map_zero]
    rw [map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_mul, h, ← h1, Finset.sum_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.rename_X]

/-- The polynomial with independent edge activities does not depend on the activity of an
edge outside the graph: `∂_{x_e} P_E = 0` for `e ∉ E`. -/
theorem exAI_rt_pderiv_edgeP_notMem {V : Type*} [DecidableEq V] (E : Finset (Sym2 V))
    {e : Sym2 V} (he : e ∉ E) : MvPolynomial.pderiv (some e) (exAI_edgeP E) = 0 := by
  have hprod : ∀ A : Finset (Sym2 V), e ∉ A → MvPolynomial.pderiv (some e)
      (∏ a ∈ A, (MvPolynomial.X (some a) : MvPolynomial (Option (Sym2 V)) ℤ)) = 0 := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.prod_empty, MvPolynomial.pderiv_one]
    | insert a s ha ih =>
      intro hA
      have hne : some a ≠ some e := fun h ↦ hA (by
        rw [Option.some.inj h]
        exact Finset.mem_insert_self _ _)
      rw [Finset.prod_insert ha, MvPolynomial.pderiv_mul,
        ih fun h ↦ hA (Finset.mem_insert_of_mem h), MvPolynomial.pderiv_X_of_ne hne, zero_mul,
        mul_zero, add_zero]
  rw [exAI_edgeP, map_sum]
  refine Finset.sum_eq_zero fun A hA ↦ ?_
  rw [MvPolynomial.pderiv_mul, hprod A fun h ↦ he (Finset.mem_powerset.1 hA h),
    MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne (Option.some_ne_none e).symm, zero_mul,
    mul_zero, mul_zero, add_zero]

/-- Translation invariance of the torus: the specialised derivative of the polynomial with
independent edge activities with respect to the activity of the translated edge `e + a` is that
of the edge `e`. -/
theorem exAI_rt_translate (L : ℕ) [NeZero L] (a : InfraSite L) (e : Sym2 (InfraSite L)) :
    MvPolynomial.rename exAI_spec (MvPolynomial.pderiv (some (Sym2.map (· + a) e))
      (exAI_edgeP (infraEdges L))) =
    MvPolynomial.rename exAI_spec (MvPolynomial.pderiv (some e) (exAI_edgeP (infraEdges L))) := by
  have hinj : Function.Injective (Option.map (Sym2.map (· + a))) :=
    Option.map_injective (Sym2.map.injective (add_left_injective a))
  have h1 : MvPolynomial.rename (Option.map (Sym2.map (· + a))) (exAI_edgeP (infraEdges L)) =
      exAI_edgeP (infraEdges L) := by
    rw [← exAI_edgeP_image _ (add_left_injective a), infraEdges_image_add]
  have h2 := MvPolynomial.pderiv_rename hinj (some e) (exAI_edgeP (infraEdges L))
  rw [h1] at h2
  have h3 : (exAI_spec : Option (Sym2 (InfraSite L)) → Fin 2) ∘
      Option.map (Sym2.map (· + a)) = exAI_spec := by
    funext s
    cases s <;> rfl
  change MvPolynomial.rename exAI_spec
    (MvPolynomial.pderiv (Option.map (Sym2.map (· + a)) (some e)) _) = _
  rw [h2, MvPolynomial.rename_rename, h3]

/-- The polynomial form of the rooted ratio identity: for `L ≥ 3`,
`∂_v P_L = L³ ∑_i (∂_{x_{{0, e_i}}} P)|_{x_e = v}`, where `P` is the polynomial with
independent edge activities of the torus. -/
theorem exAI_rt_pderiv_P {L : ℕ} [NeZero L] (hL : 3 ≤ L) :
    MvPolynomial.pderiv 0 (exAI_P L) =
      (L ^ 3) • ∑ i : Fin 3, MvPolynomial.rename exAI_spec
        (MvPolynomial.pderiv (some s((0 : InfraSite L), infraUnit L i))
          (exAI_edgeP (infraEdges L))) := by
  classical
  have h1 : ∀ e : Sym2 (InfraSite L), exAI_spec (some e) = 0 := fun _ ↦ rfl
  have h2 : exAI_spec (none : Option (Sym2 (InfraSite L))) ≠ 0 := by
    change (1 : Fin 2) ≠ 0
    exact one_ne_zero
  rw [exAI_P_eq_rename, exAI_rt_pderiv_rename, Finset.sum_filter, Fintype.sum_option]
  simp only [h1, h2, ↓reduceIte, zero_add]
  rw [← Finset.sum_subset (Finset.subset_univ (infraEdges L)) fun e _ he ↦ by
    rw [exAI_rt_pderiv_edgeP_notMem _ he, map_zero]]
  have hsum : ∀ G : Sym2 (InfraSite L) → MvPolynomial (Fin 2) ℤ,
      ∑ e ∈ infraEdges L, G e = ∑ x : InfraSite L, ∑ i, G s(x, x + infraUnit L i) := by
    intro G
    rw [infraEdges, Finset.sum_image fun p _ q _ h ↦ infra_bond_injective L hL h,
      ← Finset.univ_product_univ, Finset.sum_product]
  rw [hsum]
  have h3 : ∀ (x : InfraSite L) (i : Fin 3),
      MvPolynomial.rename exAI_spec (MvPolynomial.pderiv (some s(x, x + infraUnit L i))
        (exAI_edgeP (infraEdges L))) =
      MvPolynomial.rename exAI_spec (MvPolynomial.pderiv
        (some s((0 : InfraSite L), infraUnit L i)) (exAI_edgeP (infraEdges L))) := by
    intro x i
    rw [← exAI_rt_translate L x s((0 : InfraSite L), infraUnit L i), Sym2.map_mk, zero_add,
      add_comm]
  simp only [h3]
  rw [Finset.sum_const, Finset.card_univ, bulkModTwo_card_site]

/-- **Rooted edge ratios** (tex l.4001-4004): for `L ≥ 3`,
`∂_v log P_L(v, q) = L³ ∑_{i} (∂_{v_{{0, e_i}}} P_L / P_L)|_{v_e = v}`, and the three rooted
ratios have integer coefficients (they are images of integer series). -/
theorem exAI_rooted_ratio {L : ℕ} [NeZero L] (hL : 3 ≤ L) :
    MvPowerSeries.pderiv 0 (exAI_logP L) =
      ((L : ℚ) ^ 3) • ∑ i : Fin 3,
        MvPowerSeries.map (Int.castRingHom ℚ) (exAI_rootedRatio L i) := by
  rw [exAI_logP, exAI_fm_pderiv_log (exAI_P L) (exAI_constantCoeff_P L) 0,
    MvPowerSeries.pderiv_coe, exAI_rt_pderiv_P hL,
    ← MvPolynomial.coeToMvPowerSeries.ringHom_apply (_ • _), map_nsmul, map_sum, mul_smul_comm,
    map_nsmul, Finset.mul_sum, map_sum, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [exAI_rootedRatio, mul_comm, MvPolynomial.coeToMvPowerSeries.ringHom_apply]

end

end Ising3D
