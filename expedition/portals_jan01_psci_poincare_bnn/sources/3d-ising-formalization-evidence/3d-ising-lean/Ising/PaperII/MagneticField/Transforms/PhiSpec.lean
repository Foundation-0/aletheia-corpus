import Ising.PaperII.MagneticField.Transforms.PhiEdge

/-!
# Stage ExAI (first part): relabelling and specialisation of the edge activities

`cubic_ising_onsager.tex`, tex l.4000 (inventory J116). Two operations on the polynomial
`exAI_edgeP E = ∑_{A ⊆ E} (∏_{e ∈ A} x_e) q^{|∂A|/2}` with independent edge activities:

* relabelling the vertices by an injective map `f`: `exAI_edgeP_image`, and the invariance of
  the connected coefficients, `exAI_edgeLam_mapDomain`;
* the specialisation `x_e ↦ v` of all edge activities (`exAI_spec`): every coefficient of
  `v^m q^k` in the logarithm of the specialised polynomial is the finite sum of the connected
  coefficients `exAI_edgeLam μ k` over the edge multiplicities `μ` on `E` of total degree `m`
  (`exAI_coeff_log_spec`). In particular a coefficient of thermal degree `m` uses at most `m`
  distinct edges.

The proofs are coefficient computations for polynomials: `exAI_coeff_log_rename` (renaming the
variables by an injective map) and `exAI_coeff_log_rename_sum` (renaming by an arbitrary map,
for a polynomial in finitely many variables).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

/-! ### Logarithms and renaming of variables -/

section Rename

variable {σ τ : Type*}

/-- The constant term of `p - 1`, viewed as a power series, vanishes when `p` has constant
term `1`. -/
theorem exAI_constantCoeff_coe_sub_one (p : MvPolynomial σ ℚ)
    (hp : MvPolynomial.constantCoeff p = 1) :
    MvPowerSeries.constantCoeff ((p : MvPowerSeries σ ℚ) - 1) = 0 := by
  rw [map_sub, map_one, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
    ← MvPolynomial.constantCoeff_eq, hp, sub_self]

/-- The power series `p - 1` is the polynomial `p - 1`. -/
theorem exAI_coe_sub_one (p : MvPolynomial σ ℚ) :
    (p : MvPowerSeries σ ℚ) - 1 = ((p - 1 : MvPolynomial σ ℚ) : MvPowerSeries σ ℚ) := by
  simp only [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_one]

/-- Renaming the variables by an injective map `g` renames the monomials of the logarithm:
`[x^{g_* n}] log (p ∘ g) = [x^n] log p`. -/
theorem exAI_coeff_log_rename (g : σ → τ) (hg : Function.Injective g) (p : MvPolynomial σ ℚ)
    (hp : MvPolynomial.constantCoeff p = 1) (n : σ →₀ ℕ) :
    MvPowerSeries.coeff (n.mapDomain g) ((PowerSeries.log ℚ).subst
      ((MvPolynomial.rename g p : MvPowerSeries τ ℚ) - 1)) =
    MvPowerSeries.coeff n ((PowerSeries.log ℚ).subst ((p : MvPowerSeries σ ℚ) - 1)) := by
  have hp2 : MvPolynomial.constantCoeff (MvPolynomial.rename g p) = 1 := by
    rw [MvPolynomial.constantCoeff_rename, hp]
  rw [cubAA_coeff_log_subst (exAI_constantCoeff_coe_sub_one _ hp2),
    cubAA_coeff_log_subst (exAI_constantCoeff_coe_sub_one _ hp), Finsupp.degree_mapDomain]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [exAI_coe_sub_one, exAI_coe_sub_one, ← MvPolynomial.coe_pow, ← MvPolynomial.coe_pow,
    MvPolynomial.coeff_coe, MvPolynomial.coeff_coe]
  have h1 : (MvPolynomial.rename g p - 1) ^ j = MvPolynomial.rename g ((p - 1) ^ j) := by
    rw [map_pow, map_sub, map_one]
  rw [h1, MvPolynomial.coeff_rename_mapDomain g hg]

variable [DecidableEq σ] [DecidableEq τ]

/-- The coefficients of a renamed polynomial: if every monomial of `Q` is supported in the
finite set `T` of variables, `[x^α] (Q ∘ s) = ∑ [x^n] Q` over the exponents `n` supported in `T`
with `s_* n = α` (they have total degree `|α|`). -/
theorem exAI_coeff_rename_eq_sum (s : σ → τ) (T : Finset σ) (Q : MvPolynomial σ ℚ)
    (hQ : ∀ n ∈ Q.support, n.support ⊆ T) (α : τ →₀ ℕ) :
    (MvPolynomial.rename s Q).coeff α =
      ∑ n ∈ (T.finsuppAntidiag α.degree).filter (fun n ↦ n.mapDomain s = α), Q.coeff n := by
  have h1 : MvPolynomial.rename s Q =
      ∑ v ∈ Q.support, MvPolynomial.monomial (v.mapDomain s) (Q.coeff v) := by
    conv_lhs => rw [Q.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun v _ ↦ MvPolynomial.rename_monomial _ _ _
  rw [h1, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [← Finset.sum_filter]
  refine Finset.sum_subset ?_ ?_
  · intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_filter.1 hn
    have hsub : n.support ⊆ T := hQ n hn1
    refine Finset.mem_filter.2 ⟨Finset.mem_finsuppAntidiag.2 ⟨?_, hsub⟩, hn2⟩
    rw [← hn2, Finsupp.degree_mapDomain, Finsupp.degree_apply]
    exact (Finset.sum_subset hsub fun e _ he ↦ Finsupp.notMem_support_iff.1 he).symm
  · intro n hn hn2
    by_contra h
    exact hn2 (Finset.mem_filter.2 ⟨MvPolynomial.mem_support_iff.2 h,
      (Finset.mem_filter.1 hn).2⟩)

/-- The monomials of a polynomial that is fixed by the truncation at `T` are supported
in `T`. -/
theorem exAI_support_subset_of_trunc (T : Finset σ) (Q : MvPolynomial σ ℚ)
    (hQ : cubAA_trunc T (Q : MvPowerSeries σ ℚ) = Q) : ∀ n ∈ Q.support, n.support ⊆ T := by
  intro n hn
  by_contra h
  have h2 := congrArg (MvPowerSeries.coeff n) hQ
  rw [cubAA_coeff_trunc] at h2
  simp only [h, ↓reduceIte, MvPolynomial.coeff_coe] at h2
  exact MvPolynomial.mem_support_iff.1 hn h2.symm

/-- **Specialisation of the variables and logarithms.** Let `p` be a polynomial with constant
term `1` in the finitely many variables `T`. For every map `s` of the variables,
`[x^α] log (p ∘ s) = ∑ [x^n] log p` over the exponents `n` supported in `T` with `s_* n = α`. -/
theorem exAI_coeff_log_rename_sum (s : σ → τ) (T : Finset σ) (p : MvPolynomial σ ℚ)
    (hp : MvPolynomial.constantCoeff p = 1)
    (hT : cubAA_trunc T (p : MvPowerSeries σ ℚ) = p) (α : τ →₀ ℕ) :
    MvPowerSeries.coeff α ((PowerSeries.log ℚ).subst
      ((MvPolynomial.rename s p : MvPowerSeries τ ℚ) - 1)) =
    ∑ n ∈ (T.finsuppAntidiag α.degree).filter (fun n ↦ n.mapDomain s = α),
      MvPowerSeries.coeff n ((PowerSeries.log ℚ).subst ((p : MvPowerSeries σ ℚ) - 1)) := by
  have hp2 : MvPolynomial.constantCoeff (MvPolynomial.rename s p) = 1 := by
    rw [MvPolynomial.constantCoeff_rename, hp]
  have hn : ∀ n ∈ (T.finsuppAntidiag α.degree).filter (fun n ↦ n.mapDomain s = α),
      MvPowerSeries.coeff n ((PowerSeries.log ℚ).subst ((p : MvPowerSeries σ ℚ) - 1)) =
        ∑ j ∈ Finset.Icc 1 α.degree, algebraMap ℚ ℚ ((-1 : ℚ) ^ (j + 1) / j) *
          MvPowerSeries.coeff n (((p : MvPowerSeries σ ℚ) - 1) ^ j) := by
    intro n hn
    have hdeg : n.degree = α.degree := by
      rw [← (Finset.mem_filter.1 hn).2, Finsupp.degree_mapDomain]
    rw [cubAA_coeff_log_subst (exAI_constantCoeff_coe_sub_one _ hp), hdeg]
  rw [cubAA_coeff_log_subst (exAI_constantCoeff_coe_sub_one _ hp2), Finset.sum_congr rfl hn,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  have h1 : (MvPolynomial.rename s p - 1) ^ j = MvPolynomial.rename s ((p - 1) ^ j) := by
    rw [map_pow, map_sub, map_one]
  have htr : cubAA_trunc T (((p - 1) ^ j : MvPolynomial σ ℚ) : MvPowerSeries σ ℚ) =
      (((p - 1) ^ j : MvPolynomial σ ℚ) : MvPowerSeries σ ℚ) := by
    rw [MvPolynomial.coe_pow, ← exAI_coe_sub_one, map_pow, map_sub, map_one, hT]
  rw [exAI_coe_sub_one, exAI_coe_sub_one, ← MvPolynomial.coe_pow, MvPolynomial.coeff_coe, h1,
    exAI_coeff_rename_eq_sum s T _ (exAI_support_subset_of_trunc T _ htr) α]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← MvPolynomial.coe_pow, MvPolynomial.coeff_coe]

end Rename

variable {V : Type*} [DecidableEq V]

/-! ### Relabelling the vertices -/

section Relabel

variable {W : Type*} [DecidableEq W]

/-- An injective vertex map preserves degrees: `deg_{f(A)}(f v) = deg_A(v)`. -/
theorem exAI_deg_image (f : V → W) (hf : Function.Injective f) (A : Finset (Sym2 V)) (v : V) :
    cubAA_deg (A.image (Sym2.map f)) (f v) = cubAA_deg A v := by
  rw [cubAA_deg, cubAA_deg, Finset.filter_image,
    Finset.card_image_of_injective _ (Sym2.map.injective hf)]
  congr 1
  refine Finset.filter_congr fun e _ ↦ ?_
  rw [Sym2.mem_map]
  exact ⟨fun ⟨a, ha, hfa⟩ ↦ hf hfa ▸ ha, fun h ↦ ⟨v, h, rfl⟩⟩

/-- An injective vertex map maps the odd boundary to the odd boundary: `∂ f(A) = f(∂A)`. -/
theorem exAI_bdry_image (f : V → W) (hf : Function.Injective f) (A : Finset (Sym2 V)) :
    cubAA_bdry (A.image (Sym2.map f)) = (cubAA_bdry A).image f := by
  ext w
  rw [cubAA_mem_bdry, Finset.mem_image]
  constructor
  · intro hodd
    have hpos : 0 < cubAA_deg (A.image (Sym2.map f)) w := hodd.pos
    rw [cubAA_deg, Finset.card_pos] at hpos
    obtain ⟨e2, he2⟩ := hpos
    obtain ⟨he2A, hw⟩ := Finset.mem_filter.1 he2
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 he2A
    obtain ⟨v, -, rfl⟩ := Sym2.mem_map.1 hw
    rw [exAI_deg_image f hf] at hodd
    exact ⟨v, cubAA_mem_bdry.2 hodd, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    rw [exAI_deg_image f hf]
    exact cubAA_mem_bdry.1 hv

/-- Relabelling the vertices by an injective map `f` relabels the polynomial:
`P_{f(E)} = P_E` with the activity `x_e` renamed to `x_{f(e)}`. -/
theorem exAI_edgeP_image (f : V → W) (hf : Function.Injective f) (E : Finset (Sym2 V)) :
    exAI_edgeP (E.image (Sym2.map f)) =
      MvPolynomial.rename (Option.map (Sym2.map f)) (exAI_edgeP E) := by
  have hg : Function.Injective (Sym2.map f) := Sym2.map.injective hf
  rw [exAI_edgeP, exAI_edgeP, Finset.powerset_image,
    Finset.sum_image (Finset.image_injective hg).injOn, map_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [map_mul, map_prod, map_pow, Finset.prod_image fun _ _ _ _ h ↦ hg h,
    exAI_bdry_image f hf, Finset.card_image_of_injective _ hf]
  simp [MvPolynomial.rename_X]

omit [DecidableEq V] [DecidableEq W] in
/-- Renaming the edge activities of the monomial `x^μ q^k`. -/
theorem exAI_mapDomain_mon (g : Sym2 V → Sym2 W) (μ : Sym2 V →₀ ℕ) (k : ℕ) :
    (exAI_mon μ k).mapDomain (Option.map g) = exAI_mon (μ.mapDomain g) k := by
  rw [exAI_mon, exAI_mon, Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp,
    Finsupp.mapDomain_single, ← Finsupp.mapDomain_comp]
  rfl

/-- **Relabelling invariance of the connected coefficient**: for an injective vertex map `f`,
the coefficient of `x^{f_* μ} q^k` is the coefficient of `x^μ q^k`. -/
theorem exAI_edgeLam_mapDomain (f : V → W) (hf : Function.Injective f) (μ : Sym2 V →₀ ℕ)
    (k : ℕ) : exAI_edgeLam (μ.mapDomain (Sym2.map f)) k = exAI_edgeLam μ k := by
  have hg : Function.Injective (Sym2.map f) := Sym2.map.injective hf
  have hsupp : (μ.mapDomain (Sym2.map f)).support = μ.support.image (Sym2.map f) :=
    Finsupp.mapDomain_support_of_injective hg μ
  rw [exAI_edgeLam, hsupp, exAI_edgeLog, exAI_edgeP_image f hf, ← exAI_mapDomain_mon,
    MvPolynomial.map_rename, exAI_edgeLam, exAI_edgeLog]
  exact exAI_coeff_log_rename _ (Option.map_injective hg) _
    (by rw [MvPolynomial.constantCoeff_map, exAI_constantCoeff_edgeP, map_one]) _

end Relabel

/-! ### Specialisation of the edge activities -/

omit [DecidableEq V] in
/-- The specialisation of the monomial `x^μ q^k` is `v^{|μ|} q^k`. -/
theorem exAI_mapDomain_spec_mon (μ : Sym2 V →₀ ℕ) (k : ℕ) :
    (exAI_mon μ k).mapDomain exAI_spec = Finsupp.single 0 μ.degree + Finsupp.single 1 k := by
  have h1 : μ.mapDomain (exAI_spec ∘ some) = Finsupp.single (0 : Fin 2) μ.degree := by
    rw [Finsupp.mapDomain, Finsupp.degree_apply]
    exact (Finsupp.single_sum μ (fun _ n ↦ n) (0 : Fin 2)).symm
  rw [exAI_mon, Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp, Finsupp.mapDomain_single, h1]
  rfl

/-- **Specialisation** (tex l.4000): in the logarithm of the polynomial
`∑_{A ⊆ E} v^{|A|} q^{|∂A|/2}` the coefficient of `v^m q^k` is the sum of the connected
coefficients of `x^μ q^k` over the edge multiplicities `μ` on `E` of total degree `m`. -/
theorem exAI_coeff_log_spec (E : Finset (Sym2 V)) (m k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) ((PowerSeries.log ℚ).subst
      ((MvPolynomial.map (Int.castRingHom ℚ) (MvPolynomial.rename exAI_spec (exAI_edgeP E)) :
        MvPowerSeries (Fin 2) ℚ) - 1)) =
    ∑ μ ∈ E.finsuppAntidiag m, exAI_edgeLam μ k := by
  have hT : cubAA_trunc (Finset.insertNone E)
      ((MvPolynomial.map (Int.castRingHom ℚ) (exAI_edgeP E) : MvPolynomial _ ℚ) :
        MvPowerSeries (Option (Sym2 V)) ℚ) =
      ((MvPolynomial.map (Int.castRingHom ℚ) (exAI_edgeP E) : MvPolynomial _ ℚ) :
        MvPowerSeries (Option (Sym2 V)) ℚ) := by
    rw [exAI_trunc_edgeP, Finset.filter_true_of_mem fun _ h ↦ h]
  have hdeg : (Finsupp.single (0 : Fin 2) m + Finsupp.single 1 k).degree = m + k := by
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
  rw [MvPolynomial.map_rename, exAI_coeff_log_rename_sum exAI_spec (Finset.insertNone E) _
    (by rw [MvPolynomial.constantCoeff_map, exAI_constantCoeff_edgeP, map_one]) hT, hdeg]
  -- the exponents of the fibre are the monomials `x^μ q^k`
  have key : ∀ n ∈ ((Finset.insertNone E).finsuppAntidiag (m + k)).filter
      (fun n : Option (Sym2 V) →₀ ℕ ↦
        n.mapDomain exAI_spec = Finsupp.single 0 m + Finsupp.single 1 k),
      n.some.support ⊆ E ∧ n.some.degree = m ∧ n none = k := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_filter.1 hn
    obtain ⟨-, hn3⟩ := Finset.mem_finsuppAntidiag.1 hn1
    rw [← exAI_mon_some_none n] at hn3 hn2
    rw [exAI_mapDomain_spec_mon] at hn2
    have h0 := DFunLike.congr_fun hn2 0
    have h1 := DFunLike.congr_fun hn2 1
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, ne_eq, zero_ne_one, not_false_eq_true,
      Finsupp.single_eq_of_ne, one_ne_zero, add_zero, zero_add] at h0 h1
    exact ⟨(exAI_support_mon_subset _ _ E).1 hn3, h0, h1⟩
  refine Finset.sum_nbij' (fun n ↦ n.some) (fun μ ↦ exAI_mon μ k) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨h1, h2, -⟩ := key n hn
    refine Finset.mem_finsuppAntidiag.2 ⟨?_, h1⟩
    rw [← h2, Finsupp.degree_apply]
    exact (Finset.sum_subset h1 fun e _ he ↦ Finsupp.notMem_support_iff.1 he).symm
  · intro μ hμ
    obtain ⟨h1, h2⟩ := Finset.mem_finsuppAntidiag.1 hμ
    have hd : μ.degree = m := by
      rw [← h1, Finsupp.degree_apply]
      exact Finset.sum_subset h2 fun e _ he ↦ Finsupp.notMem_support_iff.1 he
    refine Finset.mem_filter.2 ⟨Finset.mem_finsuppAntidiag.2 ⟨?_, ?_⟩, ?_⟩
    · rw [Finset.sum_insertNone, exAI_mon_none]
      simp only [exAI_mon_some]
      rw [h1, add_comm]
    · exact (exAI_support_mon_subset μ k E).2 h2
    · rw [exAI_mapDomain_spec_mon, hd]
  · intro n hn
    obtain ⟨-, -, h3⟩ := key n hn
    rw [← h3, exAI_mon_some_none]
  · intro μ _
    exact exAI_some_mon μ k
  · intro n hn
    obtain ⟨h1, -, h3⟩ := key n hn
    rw [← exAI_coeff_edgeLog h1 k, ← h3, exAI_mon_some_none, exAI_edgeLog]

end

end Ising3D
