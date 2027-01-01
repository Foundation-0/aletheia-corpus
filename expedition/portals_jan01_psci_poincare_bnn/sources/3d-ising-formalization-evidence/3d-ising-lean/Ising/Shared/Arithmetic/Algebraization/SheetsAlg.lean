import Ising.Shared.Arithmetic.Algebraization.Definitions

/-!
# Proposition 9.3, Stage S: algebra of the monic minimal relation

Helpers for Step 0 of Route P (`ArtAlgSheets.lean`).

* `artAlgS_mer_isField`: the ring `artMerMer` of meromorphic germs at `0` is a field.
* `artAlgS_polyR a`: the polynomial `Yⁿ + Σ_j a_j Yʲ` over the ring of functions `ℂ → ℂ`; its
  images under evaluation at `z` and under the germ map at `0` are `P_z` and
  `artAlgGermPoly a`.
* `artAlgS_exists_minRel`: a germ that is not transcendental has a monic minimal relation.
* `artAlgS_germPoly_irreducible`: the polynomial of a minimal relation of a germ analytic at `0`
  is irreducible over `artMerMer`.
* `artAlgS_bezout`: the Bezout identity `A P + B P' = 1` with meromorphic `A_k, B_k`, valid at
  every point where all coefficients are analytic (identity theorem on `ℂ`).
-/

noncomputable section

open Filter Topology
open scoped Polynomial PowerSeries

namespace Ising3D

/-! ## The field of meromorphic germs -/

/-- A germ at `0` of a function meromorphic at `0` is zero, or the function has no zero on a
punctured neighbourhood of `0`. -/
theorem artAlgS_germ_eq_zero_or {φ : ℂ → ℂ} (hφ : MeromorphicAt φ 0) :
    (φ : Germ (𝓝[≠] (0 : ℂ)) ℂ) = 0 ∨ ∀ᶠ z in 𝓝[≠] (0 : ℂ), φ z ≠ 0 :=
  hφ.eventually_eq_zero_or_eventually_ne_zero.imp artMer_coe_eq_zero_iff.mpr id

/-- `Mer(ℂ)` (germs at `0`) is a field: a nonzero germ of a function `c` meromorphic on `ℂ` has
the inverse germ of `c⁻¹`, again meromorphic on `ℂ`. -/
theorem artAlgS_mer_isField : IsField artMerMer := by
  refine ⟨⟨0, 1, fun h ↦ ?_⟩, mul_comm, fun {g} hg ↦ ?_⟩
  · have h' : ((fun _ : ℂ ↦ (0 : ℂ)) : Germ (𝓝[≠] (0 : ℂ)) ℂ) = ((fun _ : ℂ ↦ (1 : ℂ)) : _) :=
      congrArg Subtype.val h
    exact zero_ne_one (Germ.const_inj.mp h')
  · obtain ⟨_, c, hc, rfl⟩ := g
    have hne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), c z ≠ 0 := by
      refine ((artAlgS_germ_eq_zero_or (hc 0 (Set.mem_univ _))).resolve_left fun h0 ↦ hg ?_)
      exact Subtype.ext h0
    refine ⟨⟨(c⁻¹ : ℂ → ℂ), artMer_coe_mem_mer hc.inv⟩, Subtype.ext ?_⟩
    change ((c * c⁻¹ : ℂ → ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) = ((fun _ : ℂ ↦ (1 : ℂ)) : _)
    refine Germ.coe_eq.mpr ?_
    filter_upwards [hne] with z hz
    exact mul_inv_cancel₀ hz

/-- `Mer(ℂ)` has characteristic zero: distinct natural numbers give distinct constant germs. -/
theorem artAlgS_charZero : CharZero artMerMer := by
  refine ⟨fun m k h ↦ ?_⟩
  have h' : ((fun _ : ℂ ↦ (m : ℂ)) : Germ (𝓝[≠] (0 : ℂ)) ℂ) = ((fun _ : ℂ ↦ (k : ℂ)) : _) :=
    congrArg Subtype.val h
  exact_mod_cast Germ.const_inj.mp h'

/-! ## Polynomials over the ring of functions -/

/-- The polynomial `Σ_{j<k} A_j Yʲ` over the ring of functions `ℂ → ℂ`. -/
def artAlgS_coeffPolyR {k : ℕ} (A : Fin k → ℂ → ℂ) : (ℂ → ℂ)[X] :=
  ∑ j : Fin k, Polynomial.C (A j) * Polynomial.X ^ (j : ℕ)

/-- The monic polynomial `Yⁿ + Σ_{j<n} a_j Yʲ` over the ring of functions `ℂ → ℂ`. -/
def artAlgS_polyR {n : ℕ} (a : Fin n → ℂ → ℂ) : (ℂ → ℂ)[X] :=
  Polynomial.X ^ n + artAlgS_coeffPolyR a

/-- Evaluating the coefficients of `Σ_j A_j Yʲ` at `z` gives `artAlgCoeffPoly A z`. -/
theorem artAlgS_map_eval_coeffPolyR {k : ℕ} (A : Fin k → ℂ → ℂ) (z : ℂ) :
    (artAlgS_coeffPolyR A).map (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) z) = artAlgCoeffPoly A z := by
  simp [artAlgS_coeffPolyR, artAlgCoeffPoly, Polynomial.map_sum]

/-- Evaluating the coefficients of `artAlgS_polyR a` at `z` gives `P_z`. -/
theorem artAlgS_map_eval_polyR {n : ℕ} (a : Fin n → ℂ → ℂ) (z : ℂ) :
    (artAlgS_polyR a).map (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) z) = artAlgPoly a z := by
  rw [artAlgS_polyR, Polynomial.map_add, artAlgS_map_eval_coeffPolyR, Polynomial.map_pow,
    Polynomial.map_X, artAlgPoly]

/-- Taking germs at `0` of the coefficients of `artAlgS_polyR a` gives `artAlgGermPoly a`. -/
theorem artAlgS_map_germ_polyR {n : ℕ} (a : Fin n → ℂ → ℂ)
    (ha : ∀ j, MeromorphicOn (a j) Set.univ) :
    (artAlgS_polyR a).map (Germ.coeRingHom (𝓝[≠] (0 : ℂ))) =
      (artAlgGermPoly a ha).map artMerMer.subtype := by
  simp only [artAlgS_polyR, artAlgS_coeffPolyR, artAlgGermPoly, Polynomial.map_add,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C]
  rfl

/-- `(Σ_j c_j Fʲ)(z) = P_z(F(z))` for `c = artAlgS_polyR a`. -/
theorem artAlgS_eval_polyR_apply {n : ℕ} (a : Fin n → ℂ → ℂ) (F : ℂ → ℂ) (z : ℂ) :
    (artAlgS_polyR a).eval F z = (artAlgPoly a z).eval (F z) := by
  rw [← artAlgS_map_eval_polyR, Polynomial.eval_map]
  exact (Polynomial.eval₂_at_apply (p := artAlgS_polyR a) (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) z)
    F).symm

/-- The germ polynomial evaluated at the germ of `F` is the germ of `z ↦ P_z(F(z))`. -/
theorem artAlgS_aeval_germPoly {n : ℕ} (a : Fin n → ℂ → ℂ)
    (ha : ∀ j, MeromorphicOn (a j) Set.univ) (F : ℂ → ℂ) :
    Polynomial.aeval (F : Germ (𝓝[≠] (0 : ℂ)) ℂ) (artAlgGermPoly a ha) =
      ((fun z ↦ (artAlgPoly a z).eval (F z) : ℂ → ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) := by
  have e : Polynomial.aeval (F : Germ (𝓝[≠] (0 : ℂ)) ℂ) (artAlgGermPoly a ha) =
      ((artAlgGermPoly a ha).map artMerMer.subtype).eval (F : Germ (𝓝[≠] (0 : ℂ)) ℂ) := by
    rw [Polynomial.eval_map, Polynomial.aeval_def]
    rfl
  rw [e, ← artAlgS_map_germ_polyR a ha, Polynomial.eval_map]
  rw [show (F : Germ (𝓝[≠] (0 : ℂ)) ℂ) = Germ.coeRingHom (𝓝[≠] (0 : ℂ)) F from rfl,
    Polynomial.eval₂_at_apply]
  exact congrArg (fun φ : ℂ → ℂ ↦ (φ : Germ (𝓝[≠] (0 : ℂ)) ℂ))
    (funext (artAlgS_eval_polyR_apply a F))

/-- A polynomial over `artMerMer` of degree `< k` lifts to `Σ_{j<k} A_j Yʲ` with `A_j`
meromorphic on `ℂ`. -/
theorem artAlgS_exists_lift (p : artMerMer[X]) {k : ℕ} (hk : p.natDegree < k) :
    ∃ A : Fin k → ℂ → ℂ, (∀ j, MeromorphicOn (A j) Set.univ) ∧
      (artAlgS_coeffPolyR A).map (Germ.coeRingHom (𝓝[≠] (0 : ℂ))) =
        p.map artMerMer.subtype := by
  have h : ∀ j : Fin k, ∃ c : ℂ → ℂ, MeromorphicOn c Set.univ ∧
      (c : Germ (𝓝[≠] (0 : ℂ)) ℂ) = (p.coeff j : Germ (𝓝[≠] (0 : ℂ)) ℂ) :=
    fun j ↦ (p.coeff j).2
  choose A hA hAp using h
  refine ⟨A, hA, ?_⟩
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow' hk]
  rw [artAlgS_coeffPolyR, Polynomial.map_sum, Polynomial.map_sum, Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  congr 2
  exact hAp j

/-! ## Monic relations -/

/-- There is no monic relation of degree `0`: `P_z = 1` has no root. -/
theorem artAlgS_not_rel_zero (b : Fin 0 → ℂ → ℂ) (F : ℂ → ℂ) :
    ¬ ∀ᶠ z in 𝓝[≠] (0 : ℂ), (artAlgPoly b z).IsRoot (F z) := by
  intro h
  obtain ⟨z, hz⟩ := h.exists
  simp [Polynomial.IsRoot, artAlgPoly_eval] at hz

/-- The germ polynomial `artAlgGermPoly a` is monic. -/
theorem artAlgS_germPoly_monic {n : ℕ} (a : Fin n → ℂ → ℂ)
    (ha : ∀ j, MeromorphicOn (a j) Set.univ) : (artAlgGermPoly a ha).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

/-- The germ polynomial `artAlgGermPoly a` has degree `n`. -/
theorem artAlgS_germPoly_natDegree {n : ℕ} (a : Fin n → ℂ → ℂ)
    (ha : ∀ j, MeromorphicOn (a j) Set.univ) : (artAlgGermPoly a ha).natDegree = n := by
  rw [artAlgGermPoly, Polynomial.natDegree_add_eq_left_of_degree_lt, Polynomial.natDegree_X_pow]
  rw [Polynomial.degree_X_pow]
  exact Polynomial.degree_sum_fin_lt _

/-- A monic polynomial `f` over `artMerMer` vanishing at the germ of `F` gives a monic relation
of `F` of degree `deg f` with coefficients meromorphic on `ℂ`. -/
theorem artAlgS_exists_rel_of_monic {F : ℂ → ℂ} {f : artMerMer[X]} (hf : f.Monic)
    (h0 : Polynomial.aeval (F : Germ (𝓝[≠] (0 : ℂ)) ℂ) f = 0) :
    ∃ b : Fin f.natDegree → ℂ → ℂ, (∀ j, MeromorphicOn (b j) Set.univ) ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), (artAlgPoly b z).IsRoot (F z) := by
  have h : ∀ j : Fin f.natDegree, ∃ c : ℂ → ℂ, MeromorphicOn c Set.univ ∧
      (c : Germ (𝓝[≠] (0 : ℂ)) ℂ) = (f.coeff j : Germ (𝓝[≠] (0 : ℂ)) ℂ) :=
    fun j ↦ (f.coeff j).2
  choose b hb hbf using h
  have hP : artAlgGermPoly b hb = f := by
    conv_rhs => rw [hf.as_sum]
    rw [artAlgGermPoly, Finset.sum_range]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2
    exact Subtype.ext (hbf j)
  refine ⟨b, hb, ?_⟩
  have e := artAlgS_aeval_germPoly b hb F
  rw [hP, h0] at e
  exact artMer_coe_eq_zero_iff.mp e.symm

/-- **Step 0.** A germ that is not transcendental over `Mer(ℂ)` has a monic relation of minimal
degree `n ≥ 1` (normalise a nonzero annihilating polynomial over the field `artMerMer`, then take
the least degree). -/
theorem artAlgS_exists_minRel (h : ℂ⟦X⟧) (hnt : ¬ artMerTranscendental h) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ a : Fin n → ℂ → ℂ, artAlgMinRel (artMerSum h) n a := by
  classical
  let _ : Field artMerMer := artAlgS_mer_isField.toField
  rw [artMer_transcendental_iff] at hnt
  obtain ⟨p, hp0, hp⟩ := not_not.mp hnt
  have hq : (p * Polynomial.C p.leadingCoeff⁻¹).Monic := Polynomial.monic_mul_leadingCoeff_inv hp0
  have hq0 : Polynomial.aeval (artMerSum h : Germ (𝓝[≠] (0 : ℂ)) ℂ)
      (p * Polynomial.C p.leadingCoeff⁻¹) = 0 := by
    rw [map_mul]
    exact mul_eq_zero_of_left hp _
  have hex : ∃ m : ℕ, ∃ b : Fin m → ℂ → ℂ, (∀ j, MeromorphicOn (b j) Set.univ) ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), (artAlgPoly b z).IsRoot (artMerSum h z) :=
    ⟨_, artAlgS_exists_rel_of_monic hq hq0⟩
  obtain ⟨b, hb, hrb⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, ?_, b, hb, hrb, fun m hm c hc hrc ↦ Nat.find_min hex hm ⟨c, hc, hrc⟩⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
  · obtain ⟨c, -, hrc⟩ := h0 ▸ Nat.find_spec hex
    exact absurd hrc (artAlgS_not_rel_zero c _)
  · exact h0

/-! ## Irreducibility -/

/-- `Σ cᵢ Fⁱ` with `cᵢ ∈ artMerMer` and `F` analytic at `0` is the germ of a function meromorphic
at `0`. -/
theorem artAlgS_aeval_meromorphicAt {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (p : artMerMer[X]) :
    ∃ φ : ℂ → ℂ, MeromorphicAt φ 0 ∧
      (φ : Germ (𝓝[≠] (0 : ℂ)) ℂ) = Polynomial.aeval (F : Germ (𝓝[≠] (0 : ℂ)) ℂ) p := by
  induction p using Polynomial.induction_on with
  | C c =>
    obtain ⟨_, φ, hφ, rfl⟩ := c
    exact ⟨φ, hφ 0 (Set.mem_univ _), by rw [Polynomial.aeval_C]; rfl⟩
  | add p q hp hq =>
    obtain ⟨φ, hφ, e⟩ := hp
    obtain ⟨ψ, hψ, e'⟩ := hq
    exact ⟨φ + ψ, hφ.add hψ, by rw [map_add, ← e, ← e']; rfl⟩
  | monomial k c ih =>
    obtain ⟨φ, hφ, e⟩ := ih
    refine ⟨φ * F, hφ.mul hF.meromorphicAt, ?_⟩
    rw [pow_succ, ← mul_assoc, map_mul, ← e, Polynomial.aeval_X]
    rfl

/-- **Step 0 (irreducibility).** The polynomial of a monic minimal relation of a germ `F` analytic
at `0` is irreducible over `artMerMer`: in a factorisation into monic factors one factor vanishes
at `F` (the germs `Σ cᵢ Fⁱ` have no zero divisors), and by minimality its complement has degree
`0`. -/
theorem artAlgS_germPoly_irreducible {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) {n : ℕ}
    {a : Fin n → ℂ → ℂ} (hrel : artAlgMinRel F n a) :
    Irreducible (artAlgGermPoly a hrel.1) := by
  have hmon := artAlgS_germPoly_monic a hrel.1
  have hdeg := artAlgS_germPoly_natDegree a hrel.1
  have hmin : ∀ f : artMerMer[X], f.Monic →
      Polynomial.aeval (F : Germ (𝓝[≠] (0 : ℂ)) ℂ) f = 0 → n ≤ f.natDegree := by
    intro f hf h0
    by_contra hlt
    obtain ⟨b, hb, hrb⟩ := artAlgS_exists_rel_of_monic hf h0
    exact hrel.2.2 _ (not_le.mp hlt) b hb hrb
  have hP0 : Polynomial.aeval (F : Germ (𝓝[≠] (0 : ℂ)) ℂ) (artAlgGermPoly a hrel.1) = 0 := by
    rw [artAlgS_aeval_germPoly]
    exact artMer_coe_eq_zero_iff.mpr hrel.2.1
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd hrel.2.1 (artAlgS_not_rel_zero a F)
    · exact h
  rw [hmon.irreducible_iff_natDegree]
  refine ⟨fun h1 ↦ ?_, fun f g hf hg hfg ↦ ?_⟩
  · have e := congrArg Polynomial.natDegree h1
    rw [hdeg, Polynomial.natDegree_one] at e
    omega
  · have hsum : f.natDegree + g.natDegree = n := by rw [← hdeg, ← hfg, hf.natDegree_mul hg]
    have hprod : Polynomial.aeval (F : Germ (𝓝[≠] (0 : ℂ)) ℂ) f *
        Polynomial.aeval (F : Germ (𝓝[≠] (0 : ℂ)) ℂ) g = 0 := by
      rw [← map_mul, hfg, hP0]
    obtain ⟨φ, hφ, eφ⟩ := artAlgS_aeval_meromorphicAt hF f
    obtain ⟨ψ, hψ, eψ⟩ := artAlgS_aeval_meromorphicAt hF g
    rcases artAlgS_germ_eq_zero_or hφ with h1 | h1
    · have := hmin f hf (eφ ▸ h1)
      right
      omega
    rcases artAlgS_germ_eq_zero_or hψ with h2 | h2
    · have := hmin g hg (eψ ▸ h2)
      left
      omega
    exfalso
    rw [← eφ, ← eψ, ← Germ.coe_mul, artMer_coe_eq_zero_iff] at hprod
    obtain ⟨z, hz, h1z, h2z⟩ := (hprod.and (h1.and h2)).exists
    exact mul_ne_zero h1z h2z hz

/-! ## The Bezout identity -/

/-- **Separability with degree bounds.** For a monic minimal relation of a germ analytic at `0`
there are `u, v` over `artMerMer` of degree `< n` with `u P + v P' = 1` (`P` is irreducible over
the field `artMerMer` of characteristic zero, hence separable; reduce `v` modulo `P`). -/
theorem artAlgS_coprime {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) {n : ℕ} {a : Fin n → ℂ → ℂ}
    (hrel : artAlgMinRel F n a) :
    ∃ u v : artMerMer[X], u.natDegree < n ∧ v.natDegree < n ∧
      u * artAlgGermPoly a hrel.1 + v * Polynomial.derivative (artAlgGermPoly a hrel.1) = 1 := by
  classical
  let _ : Field artMerMer := artAlgS_mer_isField.toField
  have _ : CharZero artMerMer := artAlgS_charZero
  set P := artAlgGermPoly a hrel.1 with hPdef
  have hmon : P.Monic := artAlgS_germPoly_monic a hrel.1
  have hdeg : P.natDegree = n := artAlgS_germPoly_natDegree a hrel.1
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd hrel.2.1 (artAlgS_not_rel_zero a F)
    · exact h
  obtain ⟨u, v, huv⟩ := (artAlgS_germPoly_irreducible hF hrel).separable
  rw [← hPdef] at huv
  have hbez : (u + (v /ₘ P) * Polynomial.derivative P) * P +
      (v %ₘ P) * Polynomial.derivative P = 1 := by
    rw [← huv]
    have e := Polynomial.modByMonic_add_div v P
    conv_rhs => rw [← e]
    ring
  refine ⟨u + (v /ₘ P) * Polynomial.derivative P, v %ₘ P, ?_, ?_, hbez⟩
  · set u' := u + (v /ₘ P) * Polynomial.derivative P
    by_cases hu0 : u' = 0
    · rw [hu0, Polynomial.natDegree_zero]
      omega
    have h1 : (u' * P).natDegree = u'.natDegree + n := by
      rw [Polynomial.natDegree_mul hu0 hmon.ne_zero, hdeg]
    have h2 : (u' * P).natDegree ≤ (n - 1) + (n - 1) := by
      rw [show u' * P = 1 - (v %ₘ P) * Polynomial.derivative P by rw [← hbez]; ring]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      refine Polynomial.natDegree_mul_le.trans (add_le_add ?_ ?_)
      · by_cases hv0 : v %ₘ P = 0
        · rw [hv0, Polynomial.natDegree_zero]
          omega
        have := Polynomial.degree_modByMonic_lt v hmon
        rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg] at this
        have := (Polynomial.natDegree_lt_iff_degree_lt hv0).mpr this
        omega
      · exact (Polynomial.natDegree_derivative_le P).trans (by rw [hdeg])
    omega
  · by_cases hv0 : v %ₘ P = 0
    · rw [hv0, Polynomial.natDegree_zero]
      omega
    have := Polynomial.degree_modByMonic_lt v hmon
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg] at this
    exact (Polynomial.natDegree_lt_iff_degree_lt hv0).mpr this

/-- The subring of functions `ℂ → ℂ` meromorphic on `ℂ`. -/
def artAlgS_merFun : Subring (ℂ → ℂ) where
  carrier := {f | MeromorphicOn f Set.univ}
  zero_mem' := MeromorphicOn.const 0
  one_mem' := MeromorphicOn.const 1
  add_mem' := fun hf hg ↦ hf.add hg
  neg_mem' := fun hf ↦ hf.neg
  mul_mem' := fun hf hg ↦ hf.mul hg

/-- The subring of functions `ℂ → ℂ` analytic at `z`. -/
def artAlgS_anFun (z : ℂ) : Subring (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f z}
  zero_mem' := analyticAt_const
  one_mem' := analyticAt_const
  add_mem' := fun hf hg ↦ hf.add hg
  neg_mem' := fun hf ↦ hf.neg
  mul_mem' := fun hf hg ↦ hf.mul hg

/-- If all `a_j, A_k, B_k` lie in a subring `S` of `ℂ → ℂ`, so do all coefficients of
`A P + B P' - 1` (computed over `S` and mapped to `ℂ → ℂ`). -/
theorem artAlgS_coeff_mem (S : Subring (ℂ → ℂ)) {n : ℕ} {a A B : Fin n → ℂ → ℂ}
    (ha : ∀ j, a j ∈ S) (hA : ∀ k, A k ∈ S) (hB : ∀ k, B k ∈ S) (m : ℕ) :
    (artAlgS_coeffPolyR A * artAlgS_polyR a +
      artAlgS_coeffPolyR B * Polynomial.derivative (artAlgS_polyR a) - 1).coeff m ∈ S := by
  set cA : S[X] := ∑ k : Fin n, Polynomial.C (⟨A k, hA k⟩ : S) * Polynomial.X ^ (k : ℕ)
  set cB : S[X] := ∑ k : Fin n, Polynomial.C (⟨B k, hB k⟩ : S) * Polynomial.X ^ (k : ℕ)
  set P : S[X] := Polynomial.X ^ n +
    ∑ j : Fin n, Polynomial.C (⟨a j, ha j⟩ : S) * Polynomial.X ^ (j : ℕ)
  have hcA : cA.map S.subtype = artAlgS_coeffPolyR A := by
    simp [cA, artAlgS_coeffPolyR, Polynomial.map_sum]
  have hcB : cB.map S.subtype = artAlgS_coeffPolyR B := by
    simp [cB, artAlgS_coeffPolyR, Polynomial.map_sum]
  have hP : P.map S.subtype = artAlgS_polyR a := by
    simp [P, artAlgS_polyR, artAlgS_coeffPolyR, Polynomial.map_sum]
  have e : artAlgS_coeffPolyR A * artAlgS_polyR a +
      artAlgS_coeffPolyR B * Polynomial.derivative (artAlgS_polyR a) - 1 =
      (cA * P + cB * Polynomial.derivative P - 1).map S.subtype := by
    rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_one, ← Polynomial.derivative_map, hcA, hcB, hP]
  rw [e, Polynomial.coeff_map]
  exact Subtype.prop _

/-- **Identity theorem.** A function meromorphic on `ℂ` that vanishes on a punctured
neighbourhood of `0` vanishes at every point where it is analytic. -/
theorem artAlgS_eq_zero_of_germ {e : ℂ → ℂ} (he : MeromorphicOn e Set.univ)
    (h0 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), e z = 0) {z : ℂ} (hz : AnalyticAt ℂ e z) : e z = 0 := by
  have htop := he.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ 0) (Set.mem_univ z) (meromorphicOrderAt_eq_top_iff.mpr h0)
  have hev := meromorphicOrderAt_eq_top_iff.mp htop
  exact tendsto_nhds_unique (hz.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (hev.mono fun w hw ↦ hw.symm))

/-- **Step 0 (Bezout).** For a monic minimal relation of a germ `F` analytic at `0` there are
`A_k, B_k` meromorphic on `ℂ` with `A_z P_z + B_z P_z' = 1` wherever all `a_j, A_k, B_k` are
analytic: lift the identity `u P + v P' = 1` over `artMerMer`; each coefficient of the defect is
meromorphic on `ℂ` and vanishes near `0`, hence vanishes at its points of analyticity. -/
theorem artAlgS_bezout {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) {n : ℕ} {a : Fin n → ℂ → ℂ}
    (hrel : artAlgMinRel F n a) :
    ∃ A B : Fin n → ℂ → ℂ, (∀ k, MeromorphicOn (A k) Set.univ) ∧
      (∀ k, MeromorphicOn (B k) Set.univ) ∧
      ∀ z, (∀ j, AnalyticAt ℂ (a j) z) → (∀ k, AnalyticAt ℂ (A k) z) →
        (∀ k, AnalyticAt ℂ (B k) z) →
        artAlgCoeffPoly A z * artAlgPoly a z +
          artAlgCoeffPoly B z * Polynomial.derivative (artAlgPoly a z) = 1 := by
  obtain ⟨u, v, hu, hv, huv⟩ := artAlgS_coprime hF hrel
  obtain ⟨A, hA, hAu⟩ := artAlgS_exists_lift u hu
  obtain ⟨B, hB, hBv⟩ := artAlgS_exists_lift v hv
  refine ⟨A, B, hA, hB, fun z haz hAz hBz ↦ ?_⟩
  set E := artAlgS_coeffPolyR A * artAlgS_polyR a +
    artAlgS_coeffPolyR B * Polynomial.derivative (artAlgS_polyR a) - 1 with hE
  have hEg : E.map (Germ.coeRingHom (𝓝[≠] (0 : ℂ))) = 0 := by
    rw [hE, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_one, ← Polynomial.derivative_map, hAu, hBv, artAlgS_map_germ_polyR a hrel.1,
      Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul,
      ← Polynomial.map_add, huv, Polynomial.map_one, sub_self]
  have hcoef : ∀ m, E.coeff m z = 0 := by
    intro m
    have hm0 : ((E.coeff m : ℂ → ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) = 0 := by
      have := congrArg (fun p : (Germ (𝓝[≠] (0 : ℂ)) ℂ)[X] ↦ p.coeff m) hEg
      simpa [Polynomial.coeff_map] using this
    refine artAlgS_eq_zero_of_germ ?_ (artMer_coe_eq_zero_iff.mp hm0) ?_
    · exact artAlgS_coeff_mem artAlgS_merFun (fun j ↦ hrel.1 j) hA hB m
    · exact artAlgS_coeff_mem (artAlgS_anFun z) haz hAz hBz m
  have hEz : E.map (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) z) = 0 := by
    ext m
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    exact hcoef m
  rw [hE, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_one, ← Polynomial.derivative_map, artAlgS_map_eval_coeffPolyR,
    artAlgS_map_eval_coeffPolyR, artAlgS_map_eval_polyR] at hEz
  exact sub_eq_zero.mp hEz

end Ising3D
