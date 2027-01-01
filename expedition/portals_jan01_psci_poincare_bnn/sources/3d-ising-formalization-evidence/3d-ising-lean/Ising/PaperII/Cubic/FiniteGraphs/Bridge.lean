import Ising.PaperII.Cubic.FiniteGraphs.Log
import Ising.Shared.Lattice.Determinants.Definitions
import Ising.Shared.Lattice.Series.TorusHtBridge
import Ising.Shared.Lattice.Series.HtLogBridge

/-!
# Specialisations of the per-edge polynomials and bridges to the library (stage AA)

`manuscript/cubic_ising_ams.tex`, tex 142-147: the directional specialisation `x_e = t_{dir e}`
of a lattice graph and the isotropic specialisation `x_e = z`.

* `cubAA_isoSpec_P_eq_evenDetEnum`, `cubAA_isoSpec_P_eq_torusHtGraphSeries`: the isotropic
  specialisation of `P_G` is the library's one-variable even-subgraph enumerator;
* `cubAA_isoSubst_logP_eq_torusHtGraphLog`: the same for `log P_G` (the logarithm commutes with
  the specialisation);
* `cubAA_dirSpec_P_eq_htPolynomial`, `cubAA_dirSubst_logP_eq_htLog`: the directional
  specialisation of `P_G` and of `log P_G` for the lattice graph of a region `Λ ⊂ ℤ³` is the
  library's `htPolynomial Λ`, respectively `htLog Λ`;
* `cubAA_coeff_subst_restrict`, `cubAA_coeff_htLog_eq_sum_lam`: the coefficients of such a
  specialisation are finite sums of per-edge coefficients; in particular
  `[t^α] log P_Λ(t) = Σ λ(ν)` over the multiplicities `ν` supported on the edges of `Λ` with
  directional degrees `α`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

variable {V : Type*} [DecidableEq V]

/-- `∂A = ∅` iff every vertex has even degree in `A` (the library's `torusHtIsEven`). -/
theorem cubAA_bdry_eq_empty_iff (A : Finset (Sym2 V)) :
    cubAA_bdry A = ∅ ↔ torusHtIsEven A := by
  rw [Finset.eq_empty_iff_forall_notMem, torusHtIsEven]
  refine forall_congr' fun v ↦ ?_
  rw [cubAA_mem_bdry, Nat.not_odd_iff_even]
  rfl

/-- Evaluating `P_G` at `x` depends only on the values of `x` on the edges of `G`. -/
theorem cubAA_aeval_map_P_congr {S : Type*} [CommRing S] [Algebra ℚ S] (E : Finset (Sym2 V))
    {a b : Sym2 V → S} (h : ∀ e ∈ E, a e = b e) :
    MvPolynomial.aeval a (MvPolynomial.map (Int.castRingHom ℚ) (cubAA_P E)) =
      MvPolynomial.aeval b (MvPolynomial.map (Int.castRingHom ℚ) (cubAA_P E)) := by
  rw [← cubAA_N_empty, cubAA_map_N, map_sum, map_sum]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun e he ↦ ?_
  rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  exact h e (Finset.mem_powerset.1 (Finset.mem_filter.1 hA).1 he)

/-- The isotropic specialisation `x_e = z` of `P_G` is the library's even-subgraph enumerator
`evenDetEnum ℤ E` (tex 142-147). -/
theorem cubAA_isoSpec_P_eq_evenDetEnum [Fintype V] (E : Finset (Sym2 V)) :
    MvPolynomial.aeval (fun _ ↦ (Polynomial.X : Polynomial ℤ)) (cubAA_P E) =
      evenDetEnum ℤ E := by
  rw [cubAA_P, evenDetEnum, map_sum]
  refine Finset.sum_congr (Finset.filter_congr fun A _ ↦ cubAA_bdry_eq_empty_iff A) fun A _ ↦ ?_
  rw [map_prod]
  simp

/-- The isotropic specialisation `x_e = z` of `P_G`, as a power series over `ℚ`, is the
library's `torusHtGraphSeries E` (tex 142-147). -/
theorem cubAA_isoSpec_P_eq_torusHtGraphSeries (E : Finset (Sym2 V)) :
    MvPolynomial.aeval (fun _ ↦ (PowerSeries.X : PowerSeries ℚ)) (cubAA_P E) =
      torusHtGraphSeries E := by
  classical
  rw [cubAA_P, torusHtGraphSeries, map_sum]
  refine Finset.sum_congr ?_ fun A _ ↦ ?_
  · ext A
    simp only [Finset.mem_filter, cubAA_bdry_eq_empty_iff]
  · rw [map_prod]
    simp

/-- The substitution `x_e ↦ z` for the edges of `E` (and `x_e ↦ 0` otherwise) is admissible. -/
theorem cubAA_hasSubst_restrict {τ : Type*} {R : Type*} [CommRing R] (E : Finset (Sym2 V))
    (w : Sym2 V → MvPowerSeries τ R) (hw : ∀ e, MvPowerSeries.constantCoeff (w e) = 0) :
    MvPowerSeries.HasSubst (fun e ↦ if e ∈ E then w e else 0) := by
  refine ⟨fun e ↦ ?_, fun d ↦ ?_⟩
  · split_ifs
    · rw [hw]
      exact IsNilpotent.zero
    · rw [map_zero]
      exact IsNilpotent.zero
  · refine (E.finite_toSet).subset fun e he ↦ ?_
    by_contra h
    simp only [Finset.mem_coe] at h
    exact he (by simp [h])

/-- Substituting `a` into `log P_E` substitutes `a` into `P_E`. -/
theorem cubAA_subst_logP {τ : Type*} (E : Finset (Sym2 V)) {a : Sym2 V → MvPowerSeries τ ℚ}
    (ha : MvPowerSeries.HasSubst a) :
    MvPowerSeries.subst a (cubAA_logP E) = (PowerSeries.log ℚ).subst
      (MvPolynomial.aeval a (MvPolynomial.map (Int.castRingHom ℚ) (cubAA_P E)) - 1) := by
  have hU : MvPowerSeries.constantCoeff
      ((MvPolynomial.map (Int.castRingHom ℚ) (cubAA_P E) : MvPowerSeries (Sym2 V) ℚ) - 1) = 0 := by
    rw [map_sub, map_one, cubAA_constantCoeff_coe_map_P, sub_self]
  rw [cubAA_logP, PowerSeries.subst, MvPowerSeries.subst_comp_subst_apply
    (PowerSeries.HasSubst.of_constantCoeff_zero hU).const ha]
  congr 2
  funext _
  rw [← MvPowerSeries.coe_substAlgHom ha, map_sub, map_one, MvPowerSeries.coe_substAlgHom,
    MvPowerSeries.subst_coe]

/-- The logarithm commutes with the isotropic specialisation: substituting `x_e = z` for the
edges of `E` (and `0` for the other variables) in `log P_G` gives the library's
`torusHtGraphLog E = log D_E(z)`. -/
theorem cubAA_isoSubst_logP_eq_torusHtGraphLog (E : Finset (Sym2 V)) :
    MvPowerSeries.subst (fun e ↦ if e ∈ E then (PowerSeries.X : PowerSeries ℚ) else 0)
      (cubAA_logP E) = torusHtGraphLog E := by
  have ha := cubAA_hasSubst_restrict E (fun _ ↦ (PowerSeries.X : PowerSeries ℚ))
    fun _ ↦ PowerSeries.constantCoeff_X
  rw [cubAA_subst_logP E ha, cubAA_aeval_map_P_congr E (b := fun _ ↦ PowerSeries.X)
    fun e he ↦ by simp only [he, ↓reduceIte], ← algebraMap_int_eq,
    MvPolynomial.aeval_map_algebraMap, cubAA_isoSpec_P_eq_torusHtGraphSeries, torusHtGraphLog]

/-- The directional specialisation `x_e = t_{dir e}` of the even-subgraph polynomial of the
lattice graph of a finite region `Λ ⊂ ℤ³` is the library's `htPolynomial Λ` (tex 142-147). -/
theorem cubAA_dirSpec_P_eq_htPolynomial (Λ : Finset Site) :
    MvPolynomial.rename cubAA_dir (cubAA_P (latticeEdges Λ)) = htPolynomial Λ := by
  classical
  rw [cubAA_P, htPolynomial, evenSubgraphs_eq_evenSubsets, evenSubsets, latticeEdges,
    Finset.powerset_image, Finset.filter_image,
    Finset.sum_image (Finset.image_injective bond_sym2_injective).injOn, map_sum]
  refine Finset.sum_congr (Finset.filter_congr fun B _ ↦ ?_) fun B _ ↦ ?_
  · rw [cubAA_bdry_eq_empty_iff, torusHtIsEven_image_bond]
  · rw [map_prod, Finset.prod_image fun _ _ _ _ h ↦ bond_sym2_injective h]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [MvPolynomial.rename_X, cubAA_dir_bond]

/-- The logarithm commutes with the directional specialisation: substituting `x_e = t_{dir e}`
for the lattice edges of `Λ` (and `0` for the other variables) in `log P_Λ(x)` gives the
library's `htLog Λ = log Z_Λ^{HT}(t)`. -/
theorem cubAA_dirSubst_logP_eq_htLog (Λ : Finset Site) :
    MvPowerSeries.subst (fun e ↦ if e ∈ latticeEdges Λ then
        (MvPowerSeries.X (cubAA_dir e) : MvPowerSeries (Fin 3) ℚ) else 0)
      (cubAA_logP (latticeEdges Λ)) = htLog Λ := by
  have ha := cubAA_hasSubst_restrict (latticeEdges Λ)
    (fun e ↦ (MvPowerSeries.X (cubAA_dir e) : MvPowerSeries (Fin 3) ℚ))
    fun _ ↦ MvPowerSeries.constantCoeff_X _
  have hcoe : ∀ q : MvPolynomial (Sym2 Site) ℚ,
      MvPolynomial.aeval (fun e ↦ (MvPowerSeries.X (cubAA_dir e) : MvPowerSeries (Fin 3) ℚ)) q =
        ((MvPolynomial.rename cubAA_dir q : MvPolynomial (Fin 3) ℚ) :
          MvPowerSeries (Fin 3) ℚ) := by
    intro q
    have h : (MvPolynomial.aeval fun e ↦
        (MvPowerSeries.X (cubAA_dir e) : MvPowerSeries (Fin 3) ℚ)) =
        (MvPolynomial.coeToMvPowerSeries.algHom (σ := Fin 3) (R := ℚ) ℚ).comp
          (MvPolynomial.rename cubAA_dir) := by
      refine MvPolynomial.algHom_ext fun e ↦ ?_
      simp [MvPolynomial.coeToMvPowerSeries.algHom_apply]
    rw [h]
    simp [MvPolynomial.coeToMvPowerSeries.algHom_apply]
  rw [cubAA_subst_logP _ ha, cubAA_aeval_map_P_congr _
    (b := fun e ↦ (MvPowerSeries.X (cubAA_dir e) : MvPowerSeries (Fin 3) ℚ))
    fun e he ↦ by simp only [he, ↓reduceIte], hcoe, ← MvPolynomial.map_rename,
    cubAA_dirSpec_P_eq_htPolynomial, htLog]

/-- The product `∏_{e} a_e^{d_e}` for the restricted substitution `a_e = X (w e)` on `E` and `0`
off `E` is the monomial `x^{w_* d}` if `supp d ⊆ E`, and `0` otherwise. -/
theorem cubAA_prod_restrict {τ : Type*} [DecidableEq τ] (E : Finset (Sym2 V)) (w : Sym2 V → τ)
    (d : Sym2 V →₀ ℕ) :
    (d.prod fun s n ↦ (if s ∈ E then (MvPowerSeries.X (w s) : MvPowerSeries τ ℚ) else 0) ^ n) =
      if d.support ⊆ E then
        ((MvPolynomial.monomial (d.mapDomain w) (1 : ℚ) : MvPolynomial τ ℚ) :
          MvPowerSeries τ ℚ)
      else 0 := by
  split_ifs with hd
  · rw [← MvPolynomial.rename_monomial, ← MvPolynomial.prod_X_pow_eq_monomial, map_prod,
      Finsupp.prod, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_prod]
    refine Finset.prod_congr rfl fun s hs ↦ ?_
    simp [hd hs, MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  · obtain ⟨s, hs, hsE⟩ := Finset.not_subset.1 hd
    rw [Finsupp.prod]
    refine Finset.prod_eq_zero hs ?_
    simp only [hsE, ↓reduceIte]
    exact zero_pow (Finsupp.mem_support_iff.1 hs)

/-- Coefficients of the restricted substitution `x_e ↦ t_{w e}` on `E` (`0` off `E`):
`[t^α] f(t) = Σ [x^ν] f` over the multiplicities `ν` supported on `E` with `w_* ν = α`; such `ν`
have total degree `|α|`, so the sum is finite. -/
theorem cubAA_coeff_subst_restrict {τ : Type*} [DecidableEq τ] (E : Finset (Sym2 V))
    (w : Sym2 V → τ) (f : MvPowerSeries (Sym2 V) ℚ) (α : τ →₀ ℕ) :
    MvPowerSeries.coeff α (MvPowerSeries.subst
        (fun e ↦ if e ∈ E then (MvPowerSeries.X (w e) : MvPowerSeries τ ℚ) else 0) f) =
      ∑ ν ∈ (E.finsuppAntidiag α.degree).filter (fun ν ↦ ν.mapDomain w = α),
        MvPowerSeries.coeff ν f := by
  have ha := cubAA_hasSubst_restrict E (fun e ↦ (MvPowerSeries.X (w e) : MvPowerSeries τ ℚ))
    fun _ ↦ MvPowerSeries.constantCoeff_X _
  rw [MvPowerSeries.coeff_subst ha]
  have hterm : ∀ d : Sym2 V →₀ ℕ, MvPowerSeries.coeff d f •
      MvPowerSeries.coeff α (d.prod fun s n ↦
        (if s ∈ E then (MvPowerSeries.X (w s) : MvPowerSeries τ ℚ) else 0) ^ n) =
      if d ∈ (E.finsuppAntidiag α.degree).filter (fun ν ↦ ν.mapDomain w = α) then
        MvPowerSeries.coeff d f else 0 := by
    intro d
    rw [cubAA_prod_restrict]
    simp only [Finset.mem_filter, Finset.mem_finsuppAntidiag]
    by_cases hd : d.support ⊆ E
    · simp only [hd, ↓reduceIte, MvPolynomial.coeff_coe, MvPolynomial.coeff_monomial,
        smul_eq_mul, mul_ite, mul_one, mul_zero, and_true]
      by_cases hα : d.mapDomain w = α
      · have hdeg : E.sum d = α.degree := by
          rw [← hα, Finsupp.degree_mapDomain, Finsupp.degree_apply]
          exact (Finset.sum_subset hd fun e _ he ↦ Finsupp.notMem_support_iff.1 he).symm
        simp [hα, hdeg]
      · simp [hα]
    · simp [hd]
  simp_rw [hterm]
  rw [finsum_eq_sum_of_support_subset _ (s := (E.finsuppAntidiag α.degree).filter
    (fun ν ↦ ν.mapDomain w = α)) fun d hd ↦ by
      by_contra h
      exact hd (by simp only [Finset.mem_coe] at h; simp only [h, ↓reduceIte])]
  exact Finset.sum_congr rfl fun d hd ↦ by simp only [hd, ↓reduceIte]

/-- The coefficients of `log Z_Λ^{HT}(t)` are sums of connected coefficients:
`[t^α] htLog Λ = Σ λ(ν)` over the edge multiplicities `ν` supported on the lattice edges of `Λ`
with directional degrees `α` (`α_i(ν) = Σ_{dir e = i} ν_e`), a finite set of multiplicities of
total degree `|α|`. -/
theorem cubAA_coeff_htLog_eq_sum_lam (Λ : Finset Site) (α : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff α (htLog Λ) =
      ∑ ν ∈ ((latticeEdges Λ).finsuppAntidiag α.degree).filter
        (fun ν ↦ ν.mapDomain cubAA_dir = α), cubAA_lam ν := by
  rw [← cubAA_dirSubst_logP_eq_htLog, cubAA_coeff_subst_restrict]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  exact cubAA_coeff_logP_eq_lam
    (Finset.mem_finsuppAntidiag.1 (Finset.mem_filter.1 hν).1).2

end

end Ising3D
