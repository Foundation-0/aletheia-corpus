import Ising.Shared.Foundations.CollectedResults

/-!
# Descent of linear dimensions from `ℂ` to `ℚ`

The first assertion of Lemma `lem:descent` of `manuscript/ising_obstructions_combined.tex`
(l.2162-2173) and its constant-field version: for Laurent series `f_1, …, f_s ∈ ℚ⸨z⸩`,

* `combR_descent_finrank`: `dim_{ℂ(z)} Span_{ℂ(z)} {f_i} = dim_{ℚ(z)} Span_{ℚ(z)} {f_i}`;
* `combR_descent_finrank_const`: `dim_ℂ Span_ℂ {f_i} = dim_ℚ Span_ℚ {f_i}`.

Both reduce to the corresponding statements for linear independence of subfamilies
(`combR_descent_finrank_eq`: the dimension of a span is the size of a maximal linearly
independent subfamily). Independence over the small field gives independence over the large one
by applying a `ℚ`-linear functional `λ : ℂ → ℚ` coefficientwise: a `ℂ(z)`-relation, after
clearing denominators (`combR_descent_linIndep_iff`), has polynomial coefficients `p_i ∈ ℂ[z]`,
and `λ` maps it to the `ℚ(z)`-relation with coefficients `polyFunctional λ p_i`, which is
nontrivial for a suitable `λ` (`combR_descent_linIndep_ratFunc`; the constant-field version
`combR_descent_linIndep_const` is the same with constant coefficients). This is the
functional-descent argument of `functional_descent` (FunctionalDescent), in place of the
choice of a `ℚ`-basis of the complex coefficients in the manuscript.
-/

open scoped PowerSeries Polynomial LaurentSeries
open Filter Topology

namespace Ising3D

noncomputable section

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)
local notation "𝔸" => Polynomial (ZMod 2)

/-- The field `ℚ⸨z⸩` of Laurent series as an algebra over `ℚ(z)` (Mathlib's scoped
`RatFunc.liftAlgebra`, specialised as in `comb_laurentAlgebraC`). -/
instance combR_laurentAlgebraQ : Algebra (RatFunc ℚ) (LaurentSeries ℚ) :=
  RatFunc.liftAlgebra ℚ (LaurentSeries ℚ)

/-- Extension of coefficients `ℚ⸨z⸩ → ℂ⸨z⸩`, `f ↦ f.map (algebraMap ℚ ℂ)`, as a ring
homomorphism. -/
def combR_descentMap : LaurentSeries ℚ →+* LaurentSeries ℂ where
  toFun x := x.map (algebraMap ℚ ℂ)
  map_one' := by ext n; simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul (algebraMap ℚ ℂ : ℚ →ₙ+* ℂ)
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp

/-- Coefficientwise application of a `ℚ`-linear functional `λ : ℂ → ℚ`, as an additive map
`ℂ⸨z⸩ → ℚ⸨z⸩`. -/
def combR_descentFun (lam : ℂ →ₗ[ℚ] ℚ) : LaurentSeries ℂ →+ LaurentSeries ℚ where
  toFun x := x.map lam
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp

/-- Extending the coefficients of the Laurent expansion of a rational polynomial `p` gives the
Laurent expansion of `p` viewed in `ℂ[z]`. -/
theorem combR_descentMap_poly (p : ℚ[X]) :
    combR_descentMap (algebraMap ℚ[X] (LaurentSeries ℚ) p) =
      algebraMap ℂ[X] (LaurentSeries ℂ) (p.map (algebraMap ℚ ℂ)) := by
  ext n
  change (algebraMap ℚ ℂ) ((((p : PowerSeries ℚ) : LaurentSeries ℚ)).coeff n) =
    (((p.map (algebraMap ℚ ℂ) : PowerSeries ℂ) : LaurentSeries ℂ)).coeff n
  rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs <;> simp [Polynomial.coeff_coe]

/-- Applying `λ` coefficientwise to `φ(g) F`, with `g ∈ ℚ⸨z⸩` and `φ` the extension of
coefficients, gives `g λ(F)`. -/
theorem combR_descentFun_mul (lam : ℂ →ₗ[ℚ] ℚ) (g : LaurentSeries ℚ) (F : LaurentSeries ℂ) :
    combR_descentFun lam (combR_descentMap g * F) = g * combR_descentFun lam F := by
  have hg : (combR_descentMap g).support ⊆ g.support :=
    Function.support_comp_subset (map_zero _) _
  have hF : (combR_descentFun lam F).support ⊆ F.support :=
    Function.support_comp_subset (map_zero _) _
  ext a
  change lam ((combR_descentMap g * F).coeff a) = _
  rw [HahnSeries.coeff_mul_left' g.isPWO_support hg,
    HahnSeries.coeff_mul_right' F.isPWO_support hF, map_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  change lam (algebraMap ℚ ℂ (g.coeff ij.1) * F.coeff ij.2) = g.coeff ij.1 * lam (F.coeff ij.2)
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

/-- Applying `λ` coefficientwise to the Laurent expansion of a complex polynomial `p` gives the
Laurent expansion of the rational polynomial `polyFunctional λ p`. -/
theorem combR_descentFun_poly (lam : ℂ →ₗ[ℚ] ℚ) (p : ℂ[X]) :
    combR_descentFun lam (algebraMap ℂ[X] (LaurentSeries ℂ) p) =
      algebraMap ℚ[X] (LaurentSeries ℚ) (polyFunctional lam p) := by
  ext n
  change lam ((((p : PowerSeries ℂ) : LaurentSeries ℂ)).coeff n) =
    (((polyFunctional lam p : PowerSeries ℚ) : LaurentSeries ℚ)).coeff n
  rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs <;> simp [Polynomial.coeff_coe, coeff_polyFunctional]

/-- A finite family of Laurent series over a field `K` is linearly independent over `K(z)` iff it
satisfies no nontrivial linear relation with polynomial coefficients. -/
theorem combR_descent_linIndep_iff {K : Type*} [Field K]
    [Algebra (RatFunc K) (LaurentSeries K)] [IsScalarTower K[X] (RatFunc K) (LaurentSeries K)]
    {ι : Type*} [Fintype ι] (F : ι → LaurentSeries K) :
    LinearIndependent (RatFunc K) F ↔
      ∀ p : ι → K[X], ∑ i, algebraMap K[X] (LaurentSeries K) (p i) * F i = 0 →
        ∀ i, p i = 0 := by
  classical
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h p hp i
    have h1 := h (fun i ↦ algebraMap K[X] (RatFunc K) (p i)) (by
      simpa only [Algebra.smul_def, ← IsScalarTower.algebraMap_apply] using hp) i
    exact IsFractionRing.injective K[X] (RatFunc K) (by rw [h1, map_zero])
  · intro h c hc i
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors K[X]) c
    have hb' : ∀ i, ∃ q : K[X], algebraMap K[X] (RatFunc K) q = (b : K[X]) • c i :=
      fun i ↦ RingHom.mem_rangeS.mp (hb i)
    choose p hp using hb'
    have hrel : ∑ i, algebraMap K[X] (LaurentSeries K) (p i) * F i = 0 := by
      have h1 : ∀ i, algebraMap K[X] (LaurentSeries K) (p i) * F i =
          (b : K[X]) • (c i • F i) := by
        intro i
        rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (LaurentSeries K), ← Algebra.smul_def,
          hp, smul_assoc]
      simp only [h1, ← Finset.smul_sum, hc, smul_zero]
    have h0 := hp i
    rw [h p hrel i, map_zero, eq_comm, Algebra.smul_def, mul_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact absurd ((map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mp h0)
        (nonZeroDivisors.coe_ne_zero b)
    · exact h0

/-- **Descent of linear independence over the rational function fields.** A finite family of
Laurent series with rational coefficients is linearly independent over `ℚ(z)` iff its image in
`ℂ⸨z⸩` is linearly independent over `ℂ(z)`. -/
theorem combR_descent_linIndep_ratFunc {ι : Type*} [Fintype ι] (g : ι → LaurentSeries ℚ) :
    LinearIndependent (RatFunc ℂ) (fun i ↦ combR_descentMap (g i)) ↔
      LinearIndependent (RatFunc ℚ) g := by
  rw [combR_descent_linIndep_iff, combR_descent_linIndep_iff]
  constructor
  · intro h p hp i
    have h1 := h (fun i ↦ (p i).map (algebraMap ℚ ℂ)) (by
      simp only [← combR_descentMap_poly, ← map_mul, ← map_sum, hp, map_zero]) i
    exact Polynomial.map_injective _ (algebraMap ℚ ℂ).injective (by rw [h1, Polynomial.map_zero])
  · intro h P hP i
    by_contra hi
    obtain ⟨lam, hlam⟩ : ∃ lam : ℂ →ₗ[ℚ] ℚ, polyFunctional lam (P i) ≠ 0 :=
      not_forall.mp fun hall ↦ hi (eq_zero_of_forall_polyFunctional (P i) hall)
    refine hlam (h (fun j ↦ polyFunctional lam (P j)) ?_ i)
    have h1 := congrArg (combR_descentFun lam) hP
    rw [map_sum, map_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm (algebraMap ℂ[X] _ _), combR_descentFun_mul, combR_descentFun_poly, mul_comm]

/-- Extension of coefficients commutes with rational scalars. -/
theorem combR_descentMap_smul (q : ℚ) (g : LaurentSeries ℚ) :
    combR_descentMap (q • g) = (q : ℂ) • combR_descentMap g := by
  ext n
  change algebraMap ℚ ℂ ((q • g).coeff n) = (q : ℂ) • algebraMap ℚ ℂ (g.coeff n)
  rw [HahnSeries.coeff_smul, smul_eq_mul, smul_eq_mul, map_mul, eq_ratCast]

/-- Applying `λ` coefficientwise to `c φ(g)`, with `c ∈ ℂ` and `g ∈ ℚ⸨z⸩`, gives `λ(c) g`. -/
theorem combR_descentFun_smul (lam : ℂ →ₗ[ℚ] ℚ) (c : ℂ) (g : LaurentSeries ℚ) :
    combR_descentFun lam (c • combR_descentMap g) = lam c • g := by
  ext n
  change lam (c • algebraMap ℚ ℂ (g.coeff n)) = lam c • g.coeff n
  rw [smul_eq_mul, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

/-- **Descent of linear independence over the constant fields.** A finite family of Laurent
series with rational coefficients is linearly independent over `ℚ` iff its image in `ℂ⸨z⸩` is
linearly independent over `ℂ`. -/
theorem combR_descent_linIndep_const {ι : Type*} [Fintype ι] (g : ι → LaurentSeries ℚ) :
    LinearIndependent ℂ (fun i ↦ combR_descentMap (g i)) ↔ LinearIndependent ℚ g := by
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  constructor
  · intro h c hc i
    have h1 := h (fun i ↦ (c i : ℂ)) (by
      simp only [← combR_descentMap_smul, ← map_sum, hc, map_zero]) i
    exact_mod_cast h1
  · intro h c hc i
    by_contra hi
    obtain ⟨lam, hlam⟩ : ∃ lam : ℂ →ₗ[ℚ] ℚ, lam (c i) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hi ((Module.forall_dual_apply_eq_zero_iff ℚ (c i)).mp hall)
    refine hlam (h (fun j ↦ lam (c j)) ?_ i)
    have h1 := congrArg (combR_descentFun lam) hc
    rw [map_sum, map_zero] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun j _ ↦ (combR_descentFun_smul lam (c j) (g j)).symm

/-- A family `v` indexed by a finite type has a linearly independent subfamily `v|_b` whose
cardinality is the dimension of the span of `v`. -/
theorem combR_descent_exists_basis {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {ι : Type*} [Finite ι] (v : ι → M) :
    ∃ b : Set ι, LinearIndepOn K v b ∧
      Module.finrank K (Submodule.span K (Set.range v)) = Nat.card b := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨b, -, -, hspan, hli⟩ := exists_linearIndepOn_extension (K := K) (v := v)
    (linearIndepOn_empty K v) (Set.empty_subset Set.univ)
  refine ⟨b, hli, ?_⟩
  have he : Submodule.span K (Set.range v) = Submodule.span K (Set.range fun x : b ↦ v x) := by
    rw [← Set.image_eq_range]
    refine le_antisymm (Submodule.span_le.mpr ?_)
      (Submodule.span_mono (Set.image_subset_range v b))
    rw [← Set.image_univ]
    exact hspan
  rw [he, finrank_span_eq_card hli, Nat.card_eq_fintype_card]

/-- A linearly independent subfamily `v|_b` of a family indexed by a finite type has at most
`dim span v` members. -/
theorem combR_descent_card_le {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {ι : Type*} [Finite ι] (v : ι → M) {b : Set ι} (hb : LinearIndepOn K v b) :
    Nat.card b ≤ Module.finrank K (Submodule.span K (Set.range v)) := by
  classical
  have := Fintype.ofFinite ι
  have : FiniteDimensional K (Submodule.span K (Set.range v)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range v)
  let w : b → Submodule.span K (Set.range v) := fun x ↦ ⟨v x, Submodule.subset_span ⟨x, rfl⟩⟩
  have hw : LinearIndependent K w :=
    LinearIndependent.of_comp (Submodule.span K (Set.range v)).subtype hb
  rw [Nat.card_eq_fintype_card]
  exact hw.fintype_card_le_finrank

/-- Two families indexed by the same finite type whose subfamilies are linearly independent
simultaneously (over fields `S` and `R` respectively) span spaces of the same dimension. -/
theorem combR_descent_finrank_eq {R S M N : Type*} [Field R] [Field S] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module S N] {ι : Type*} [Finite ι] (f : ι → M) (g : ι → N)
    (h : ∀ b : Set ι, LinearIndepOn S g b ↔ LinearIndepOn R f b) :
    Module.finrank S (Submodule.span S (Set.range g)) =
      Module.finrank R (Submodule.span R (Set.range f)) := by
  obtain ⟨b, hb, hgb⟩ := combR_descent_exists_basis (K := S) g
  obtain ⟨c, hc, hfc⟩ := combR_descent_exists_basis (K := R) f
  refine le_antisymm ?_ ?_
  · rw [hgb]
    exact combR_descent_card_le f ((h b).mp hb)
  · rw [hfc]
    exact combR_descent_card_le g ((h c).mpr hc)

/-- **Lemma `lem:descent`, first assertion** (l.2163-2166): for `f_1, …, f_s ∈ ℚ((z))` the
`ℂ(z)`-span and the `ℚ(z)`-span have the same dimension. -/
theorem combR_descent_finrank {s : ℕ} (f : Fin s → LaurentSeries ℚ) :
    Module.finrank (RatFunc ℂ) (Submodule.span (RatFunc ℂ)
        (Set.range fun i ↦ (f i).map (algebraMap ℚ ℂ))) =
      Module.finrank (RatFunc ℚ) (Submodule.span (RatFunc ℚ) (Set.range f)) := by
  refine combR_descent_finrank_eq f _ fun b ↦ ?_
  have := Fintype.ofFinite b
  exact combR_descent_linIndep_ratFunc (fun x : b ↦ f x)

/-- **Lemma `lem:descent`, constant-field version of the first assertion** (l.2173): the
`ℂ`-span and the `ℚ`-span of `f_1, …, f_s ∈ ℚ((z))` have the same dimension. -/
theorem combR_descent_finrank_const {s : ℕ} (f : Fin s → LaurentSeries ℚ) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun i ↦ (f i).map (algebraMap ℚ ℂ))) =
      Module.finrank ℚ (Submodule.span ℚ (Set.range f)) := by
  refine combR_descent_finrank_eq f _ fun b ↦ ?_
  have := Fintype.ofFinite b
  exact combR_descent_linIndep_const (fun x : b ↦ f x)

end

end Ising3D
