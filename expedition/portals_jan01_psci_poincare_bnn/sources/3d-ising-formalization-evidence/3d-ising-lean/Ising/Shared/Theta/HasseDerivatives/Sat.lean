import Ising.Shared.Foundations.Prelude

/-!
# Saturation of submodules and differential modules of finite rank

Linear algebra over the fraction field of a domain `R`, phrased without leaving `R`: the
*saturation* `hasseObsSat N` of a submodule `N` of an `R`-module `M` consists of the `x` with
`d • x ∈ N` for some `d ≠ 0` (for torsion-free `M` these are the elements of `M` lying in the
`Frac R`-span of `N`).

* `hasseObsSat_exists_relation`: more vectors in the saturation of a submodule than the
  submodule has generators are linearly dependent over `R` (the rank bound).
* `hasseObsSat_derivative_mem`: for power series over a domain `k`, with `R = k[X]`, if the
  derivatives of a generating set `S` lie in the saturation of `span S`, then that saturation is
  stable under the derivative.
* `hasseObs_exists_closed_of_annihilator`: a power series annihilated by a nonzero differential
  operator with polynomial coefficients lies in such a differentially closed saturation with `S`
  finite (the span of its derivatives of order below the order of the operator).
* `hasseObs_annihilator_of_sat`: conversely, if `A ≠ 0` and all `A · f^{(n)}` lie in the
  saturation of one finitely generated submodule, then `f` is annihilated by a nonzero operator.
-/

noncomputable section

open scoped Polynomial PowerSeries

namespace Ising3D

section Saturation

variable {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]

/-- The saturation of a submodule `N` of a module over a domain `R`: the elements `x` with
`d • x ∈ N` for some nonzero `d ∈ R`. -/
def hasseObsSat (N : Submodule R M) : Submodule R M where
  carrier := {x | ∃ d : R, d ≠ 0 ∧ d • x ∈ N}
  add_mem' := by
    rintro x y ⟨d, hd, hx⟩ ⟨e, he, hy⟩
    refine ⟨d * e, mul_ne_zero hd he, ?_⟩
    have h1 : (d * e) • x = e • d • x := by rw [mul_comm, mul_smul]
    have h2 : (d * e) • y = d • e • y := mul_smul d e y
    rw [smul_add, h1, h2]
    exact N.add_mem (N.smul_mem e hx) (N.smul_mem d hy)
  zero_mem' := ⟨1, one_ne_zero, by rw [smul_zero]; exact N.zero_mem⟩
  smul_mem' := by
    rintro c x ⟨d, hd, hx⟩
    exact ⟨d, hd, by rw [smul_comm]; exact N.smul_mem c hx⟩

/-- Membership in the saturation: `x ∈ hasseObsSat N` iff `d • x ∈ N` for some `d ≠ 0`. -/
theorem hasseObsSat_mem_iff {N : Submodule R M} {x : M} :
    x ∈ hasseObsSat N ↔ ∃ d : R, d ≠ 0 ∧ d • x ∈ N :=
  Iff.rfl

/-- A submodule is contained in its saturation. -/
theorem hasseObsSat_le (N : Submodule R M) : N ≤ hasseObsSat N := fun x hx ↦
  ⟨1, one_ne_zero, by rwa [one_smul]⟩

/-- The saturation is saturated: if `d • x` lies in it with `d ≠ 0`, so does `x`. -/
theorem hasseObsSat_of_smul {N : Submodule R M} {d : R} (hd : d ≠ 0) {x : M}
    (h : d • x ∈ hasseObsSat N) : x ∈ hasseObsSat N := by
  obtain ⟨e, he, hx⟩ := h
  exact ⟨e * d, mul_ne_zero he hd, by rwa [mul_smul]⟩

/-- The saturation is monotone. -/
theorem hasseObsSat_mono {N N' : Submodule R M} (h : N ≤ N') :
    hasseObsSat N ≤ hasseObsSat N' := fun _ ⟨d, hd, hx⟩ ↦ ⟨d, hd, h hx⟩

/-- **Rank bound.** A family of vectors in the saturation of the span of a finite set `s`, with
more members than `s` has elements, satisfies a nontrivial linear relation over `R`. -/
theorem hasseObsSat_exists_relation {ι : Type*} [Fintype ι] (s : Finset M) (v : ι → M)
    (hv : ∀ i, v i ∈ hasseObsSat (Submodule.span R (s : Set M)))
    (hcard : s.card < Fintype.card ι) :
    ∃ g : ι → R, g ≠ 0 ∧ ∑ i, g i • v i = 0 := by
  classical
  choose d hd hdv using hv
  have hli : ¬ LinearIndependent R (fun i ↦ d i • v i) := by
    intro hli
    have h1 := linearIndependent_le_span' _ hli (s : Set M)
      (by rintro _ ⟨i, rfl⟩; exact hdv i)
    have h2 : Fintype.card ((s : Set M) : Type _) = s.card := by simp
    rw [Cardinal.mk_fintype, h2, Nat.cast_le] at h1
    omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hli
  refine ⟨fun i ↦ g i * d i, fun h ↦ mul_ne_zero hi (hd i) (congrFun h i), ?_⟩
  rw [← hg]
  exact Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _

/-- **Rank bound for sequences.** A sequence all of whose members lie in the saturation of a
finitely generated submodule satisfies a nontrivial finite linear relation over `R`. -/
theorem hasseObsSat_exists_finsupp (N : Submodule R M) (hN : N.FG) (x : ℕ → M)
    (hx : ∀ n, x n ∈ hasseObsSat N) :
    ∃ c : ℕ →₀ R, c ≠ 0 ∧ (c.sum fun i a ↦ a • x i) = 0 := by
  classical
  obtain ⟨s, rfl⟩ := hN
  obtain ⟨g, hg, hsum⟩ := hasseObsSat_exists_relation s (fun i : Fin (s.card + 1) ↦ x i)
    (fun i ↦ hx i) (by simp)
  refine ⟨Finsupp.mapDomain Fin.val (Finsupp.equivFunOnFinite.symm g), fun h ↦ hg ?_, ?_⟩
  · have h0 : Finsupp.equivFunOnFinite.symm g = 0 :=
      Finsupp.mapDomain_injective Fin.val_injective (by rw [h, Finsupp.mapDomain_zero])
    funext i
    simpa using DFunLike.congr_fun h0 i
  · rw [Finsupp.sum_mapDomain_index (h := fun i a ↦ a • x i) (fun _ ↦ zero_smul _ _)
      (fun _ _ _ ↦ add_smul _ _ _),
      Finsupp.sum_fintype _ (fun (a : Fin (s.card + 1)) (m : R) ↦ m • x a)
        (fun _ ↦ zero_smul _ _)]
    simpa using hsum

/-- Products: in a commutative algebra, the product of an element of the saturation of `N₁` and
an element of the saturation of `N₂` lies in the saturation of `N₁ * N₂`. -/
theorem hasseObsSat_mul_mem {A : Type*} [CommRing A] [Algebra R A] {N₁ N₂ : Submodule R A}
    {x y : A} (hx : x ∈ hasseObsSat N₁) (hy : y ∈ hasseObsSat N₂) :
    x * y ∈ hasseObsSat (N₁ * N₂) := by
  obtain ⟨d, hd, hx⟩ := hx
  obtain ⟨e, he, hy⟩ := hy
  refine ⟨d * e, mul_ne_zero hd he, ?_⟩
  rw [← smul_mul_smul_comm]
  exact Submodule.mul_mem_mul hx hy

end Saturation

section PowerSeriesModule

variable {k : Type*} [CommRing k]

/-- The action of a polynomial on a power series is multiplication by the polynomial, viewed as
a power series. -/
theorem hasseObs_smul_eq_mul (c : k[X]) (x : k⟦X⟧) : c • x = (c : k⟦X⟧) * x := by
  rw [Algebra.smul_def, PowerSeries.algebraMap_apply', Algebra.algebraMap_self,
    PowerSeries.map_id]
  rfl

/-- Leibniz rule for the action of polynomials on power series:
`(c • x)' = c' • x + c • x'`. -/
theorem hasseObs_derivative_smul (c : k[X]) (x : k⟦X⟧) :
    PowerSeries.derivative (c • x) =
      Polynomial.derivative c • x + c • PowerSeries.derivative x := by
  rw [hasseObs_smul_eq_mul, hasseObs_smul_eq_mul, hasseObs_smul_eq_mul, Derivation.leibniz,
    PowerSeries.derivative_coe, smul_eq_mul, smul_eq_mul]
  ring

variable [IsDomain k]

/-- If the derivatives of the elements of `S` lie in the saturation of the `k[X]`-span of `S`,
then this saturation is stable under the derivative. -/
theorem hasseObsSat_derivative_mem (S : Set k⟦X⟧)
    (hS : ∀ w ∈ S, PowerSeries.derivative w ∈ hasseObsSat (Submodule.span k[X] S))
    {y : k⟦X⟧} (hy : y ∈ hasseObsSat (Submodule.span k[X] S)) :
    PowerSeries.derivative y ∈ hasseObsSat (Submodule.span k[X] S) := by
  have key : ∀ z ∈ Submodule.span k[X] S,
      PowerSeries.derivative z ∈ hasseObsSat (Submodule.span k[X] S) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem w hw => exact hS w hw
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x hx ih =>
      rw [hasseObs_derivative_smul]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hasseObsSat_le _ hx))
        (Submodule.smul_mem _ _ ih)
  obtain ⟨d, hd, hdy⟩ := hy
  have h1 := key _ hdy
  rw [hasseObs_derivative_smul] at h1
  have h2 : Polynomial.derivative d • y ∈ hasseObsSat (Submodule.span k[X] S) :=
    Submodule.smul_mem _ _ ⟨d, hd, hdy⟩
  exact hasseObsSat_of_smul hd ((Submodule.add_mem_iff_right _ h2).mp h1)

/-- All iterated derivatives of an element of a differentially closed saturation stay in it. -/
theorem hasseObsSat_iterate_derivative_mem (S : Set k⟦X⟧)
    (hS : ∀ w ∈ S, PowerSeries.derivative w ∈ hasseObsSat (Submodule.span k[X] S))
    {y : k⟦X⟧} (hy : y ∈ hasseObsSat (Submodule.span k[X] S)) (n : ℕ) :
    (fun H : k⟦X⟧ ↦ PowerSeries.derivative H)^[n] y ∈
      hasseObsSat (Submodule.span k[X] S) := by
  induction n with
  | zero => exact hy
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hasseObsSat_derivative_mem S hS ih

/-- A power series `f` annihilated by a nonzero differential operator `Σ_i a_i ∂^i` with
polynomial coefficients lies in the saturation of the span of a finite set `S` whose derivatives
stay in that saturation: `S` consists of the derivatives of `f` of order below the order of the
operator. -/
theorem hasseObs_exists_closed_of_annihilator (f : k⟦X⟧) (a : ℕ →₀ k[X]) (ha : a ≠ 0)
    (h : (a.sum fun i c ↦ c • (fun H : k⟦X⟧ ↦ PowerSeries.derivative H)^[i] f) = 0) :
    ∃ S : Finset k⟦X⟧, f ∈ hasseObsSat (Submodule.span k[X] (S : Set k⟦X⟧)) ∧
      ∀ w ∈ S, PowerSeries.derivative w ∈ hasseObsSat (Submodule.span k[X] (S : Set k⟦X⟧)) := by
  classical
  set D : ℕ → k⟦X⟧ := fun i ↦ (fun H : k⟦X⟧ ↦ PowerSeries.derivative H)^[i] f with hD
  have hne : a.support.Nonempty := Finsupp.support_nonempty_iff.mpr ha
  obtain ⟨m, hm⟩ : ∃ m, m = a.support.max' hne := ⟨_, rfl⟩
  have hmem : m ∈ a.support := hm ▸ Finset.max'_mem _ _
  have ham : a m ≠ 0 := Finsupp.mem_support_iff.mp hmem
  have hle : ∀ i ∈ a.support, i ≤ m := fun i hi ↦ hm ▸ Finset.le_max' _ i hi
  obtain ⟨S, hS⟩ : ∃ S : Finset k⟦X⟧, S = (Finset.range m).image D := ⟨_, rfl⟩
  have hSmem : ∀ i, i < m → D i ∈ Submodule.span k[X] (S : Set k⟦X⟧) := fun i hi ↦
    Submodule.subset_span (Finset.mem_coe.mpr
      (hS ▸ Finset.mem_image_of_mem D (Finset.mem_range.mpr hi)))
  have htop : D m ∈ hasseObsSat (Submodule.span k[X] (S : Set k⟦X⟧)) := by
    refine ⟨a m, ham, ?_⟩
    have h1 : a m • D m + ∑ i ∈ a.support.erase m, a i • D i = 0 := by
      rw [Finset.add_sum_erase a.support (fun i ↦ a i • D i) hmem]
      exact h
    rw [eq_neg_of_add_eq_zero_left h1]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (hSmem i ?_))
    have h2 := Finset.mem_erase.mp hi
    exact lt_of_le_of_ne (hle i h2.2) h2.1
  refine ⟨S, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos m with h0 | h0
    · have h1 : D m = f := by rw [h0]; rfl
      rw [← h1]
      exact htop
    · exact hasseObsSat_le _ (hSmem 0 h0)
  · intro w hw
    rw [hS] at hw
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
    rw [Finset.mem_range] at hi
    have hstep : PowerSeries.derivative (D i) = D (i + 1) :=
      (Function.iterate_succ_apply' _ i f).symm
    rw [hstep]
    rcases Nat.lt_or_ge (i + 1) m with h1 | h1
    · exact hasseObsSat_le _ (hSmem _ h1)
    · have h2 : i + 1 = m := by omega
      rw [h2]
      exact htop

/-- If `A ≠ 0` and all the products `A · f^{(n)}` lie in the saturation of one finitely generated
`k[X]`-submodule, then `f` is annihilated by a nonzero differential operator with polynomial
coefficients. -/
theorem hasseObs_annihilator_of_sat (A f : k⟦X⟧) (hA : A ≠ 0) (N : Submodule k[X] k⟦X⟧)
    (hN : N.FG)
    (h : ∀ n, A * (fun H : k⟦X⟧ ↦ PowerSeries.derivative H)^[n] f ∈ hasseObsSat N) :
    ∃ a : ℕ →₀ k[X], a ≠ 0 ∧
      (a.sum fun i c ↦ c • (fun H : k⟦X⟧ ↦ PowerSeries.derivative H)^[i] f) = 0 := by
  obtain ⟨a, ha, hsum⟩ := hasseObsSat_exists_finsupp N hN _ h
  refine ⟨a, ha, ?_⟩
  have h1 : A * (a.sum fun i c ↦ c • (fun H : k⟦X⟧ ↦ PowerSeries.derivative H)^[i] f) = 0 := by
    rw [← hsum, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_smul_comm _ _ _
  exact (mul_eq_zero.mp h1).resolve_left hA

end PowerSeriesModule

end Ising3D
