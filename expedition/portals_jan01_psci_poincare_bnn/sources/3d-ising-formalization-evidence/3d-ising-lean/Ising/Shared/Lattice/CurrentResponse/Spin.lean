import Ising.Shared.Lattice.CurrentResponse.Definitions

/-!
# Random-current responses: spin-side calculus (stage U2, first half)

Finite spin-sum facts used throughout the module `curResp_`.

* `curResp_Zspin_pos`, `curResp_corr_empty`, `curResp_corr_eq`: positivity of the partition
  function, `⟨1⟩ = 1`, and `⟨σ_A⟩ = Z_A / Z_∅` (random-current expansion).
* `curResp_pairSpin_eq_prod`, `curResp_prod_mul_pairSpin`: `σ_u σ_v` as a product over
  `{u, v}` and `σ_A σ_u σ_v = σ_{A Δ {u,v}}`.
* `curResp_hasDerivAt_corr` (locked): `∂_{J_f} ⟨σ_A⟩ = ⟨σ_{A Δ f}⟩ - ⟨σ_A⟩⟨σ_f⟩`.
* `curResp_hasDerivAt_corr_homog`: along the homogeneous direction the derivative of a
  correlation is the sum over the bonds of these covariances.
-/

open Filter Topology Finset

namespace Ising3D

noncomputable section

variable {V : Type*} [DecidableEq V]

/-- The spin partition function is positive. -/
theorem curResp_Zspin_pos (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) :
    0 < curResp_Zspin Vs E J :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨∅, Finset.empty_mem_powerset Vs⟩

/-- The correlation is the ratio of the spin sum of `σ_A` to the partition function. -/
theorem curResp_corr_def (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (A : Finset V) :
    curResp_corr Vs E J A =
      (∑ S ∈ Vs.powerset, (∏ x ∈ A, spin S x) * Real.exp (∑ e ∈ E, J e * pairSpin S e)) /
        curResp_Zspin Vs E J := rfl

/-- The empty correlation is one: `⟨σ_∅⟩ = 1`. -/
theorem curResp_corr_empty (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) :
    curResp_corr Vs E J ∅ = 1 := by
  rw [curResp_corr_def]
  simp only [Finset.prod_empty, one_mul]
  exact div_self (curResp_Zspin_pos Vs E J).ne'

/-- Random-current expansion of a correlation: `⟨σ_A⟩ = Z_A / Z_∅` for `A ⊆ Vs`. -/
theorem curResp_corr_eq (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (hJ : ∀ e ∈ E, 0 ≤ J e) (A : Finset V)
    (hA : A ⊆ Vs) :
    curResp_corr Vs E J A = currentSum E J (A : Set V) / currentSum E J ∅ :=
  graphGibbs_prod_spin_eq Vs E J hE hJ A hA

omit [DecidableEq V] in
/-- The ends of a bond of `E` lie in `Vs` and are distinct. -/
theorem curResp_ends (Vs : Finset V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) {u v : V} (hf : s(u, v) ∈ E) :
    u ≠ v ∧ u ∈ Vs ∧ v ∈ Vs :=
  ⟨fun h ↦ (hE _ hf).1 (Sym2.mk_isDiag_iff.2 h), (hE _ hf).2 u (Sym2.mem_mk_left u v),
    (hE _ hf).2 v (Sym2.mem_mk_right u v)⟩

/-- A pair of vertices of `Vs` is a subset of `Vs`. -/
theorem curResp_pair_subset {Vs : Finset V} {u v : V} (hu : u ∈ Vs) (hv : v ∈ Vs) :
    ({u, v} : Finset V) ⊆ Vs := by
  intro x hx
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact hu
  · rw [Finset.mem_singleton.1 hx]
    exact hv

/-- A symmetric difference of two subsets of `Vs` is a subset of `Vs`. -/
theorem curResp_symmDiff_subset {Vs A B : Finset V} (hA : A ⊆ Vs) (hB : B ⊆ Vs) :
    symmDiff A B ⊆ Vs := by
  intro x hx
  rcases Finset.mem_symmDiff.1 hx with ⟨h, _⟩ | ⟨h, _⟩
  · exact hA h
  · exact hB h

/-- The bond spin `σ_u σ_v` of a non-diagonal bond is the product over `{u, v}`. -/
theorem curResp_pairSpin_eq_prod (S : Finset V) {u v : V} (huv : u ≠ v) :
    pairSpin S s(u, v) = ∏ x ∈ ({u, v} : Finset V), spin S x := by
  rw [Finset.prod_pair huv]
  rfl

/-- `σ_A σ_u σ_v = σ_{A Δ {u, v}}`. -/
theorem curResp_prod_mul_pairSpin (S A : Finset V) {u v : V} (huv : u ≠ v) :
    (∏ x ∈ A, spin S x) * pairSpin S s(u, v) = ∏ x ∈ symmDiff A {u, v}, spin S x := by
  rw [curResp_pairSpin_eq_prod S huv, prod_spin_mul_prod_spin]

/-! ### Derivatives in the couplings -/

/-- The derivative of the bond energy `Σ_e J_e σ_e` in the coupling of one bond `f ∈ E` is
`σ_f`. -/
theorem curResp_hasDerivAt_energy (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) {f : Sym2 V}
    (hf : f ∈ E) (S : Finset V) (x : ℝ) :
    HasDerivAt (fun y ↦ ∑ e ∈ E, Function.update J f y e * pairSpin S e) (pairSpin S f) x := by
  have h : (fun y ↦ ∑ e ∈ E, Function.update J f y e * pairSpin S e) =
      fun y ↦ y * pairSpin S f + ∑ e ∈ E.erase f, J e * pairSpin S e := by
    funext y
    rw [← Finset.add_sum_erase E _ hf, Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
  rw [h]
  simpa using ((hasDerivAt_id x).mul_const (pairSpin S f)).add_const
    (∑ e ∈ E.erase f, J e * pairSpin S e)

/-- The derivative of a weighted spin sum `Σ_S g(S) exp(Σ_e J_e σ_e)` in the coupling of one
bond `f ∈ E`. -/
theorem curResp_hasDerivAt_num (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    {f : Sym2 V} (hf : f ∈ E) (g : Finset V → ℝ) (x : ℝ) :
    HasDerivAt (fun y ↦ ∑ S ∈ Vs.powerset,
        g S * Real.exp (∑ e ∈ E, Function.update J f y e * pairSpin S e))
      (∑ S ∈ Vs.powerset, g S * pairSpin S f *
        Real.exp (∑ e ∈ E, Function.update J f x e * pairSpin S e)) x := by
  have h := HasDerivAt.sum (u := Vs.powerset) (x := x) fun S _ ↦
    ((curResp_hasDerivAt_energy E J hf S x).exp).const_mul (g S)
  convert h using 1
  · funext y
    simp
  · refine Finset.sum_congr rfl fun S _ ↦ ?_
    ring

/-- The derivative of the spin sum `Σ_S g(S) exp(y Σ_e σ_e)` in the homogeneous coupling `y`. -/
theorem curResp_hasDerivAt_num_homog (Vs : Finset V) (E : Finset (Sym2 V)) (g : Finset V → ℝ)
    (x : ℝ) :
    HasDerivAt (fun y ↦ ∑ S ∈ Vs.powerset,
        g S * Real.exp (∑ e ∈ E, (fun _ ↦ y) e * pairSpin S e))
      (∑ S ∈ Vs.powerset, g S * (∑ f ∈ E, pairSpin S f) *
        Real.exp (∑ e ∈ E, (fun _ ↦ x) e * pairSpin S e)) x := by
  have hlin : ∀ S : Finset V, HasDerivAt (fun y ↦ ∑ e ∈ E, (fun _ ↦ y) e * pairSpin S e)
      (∑ f ∈ E, pairSpin S f) x := by
    intro S
    have h := HasDerivAt.sum (u := E) (x := x) fun e _ ↦ (hasDerivAt_id x).mul_const
      (pairSpin S e)
    convert h using 1
    · funext y
      simp
    · simp
  have h := HasDerivAt.sum (u := Vs.powerset) (x := x) fun S _ ↦
    ((hlin S).exp).const_mul (g S)
  convert h using 1
  · funext y
    simp
  · refine Finset.sum_congr rfl fun S _ ↦ ?_
    ring

/-- The spin sum of `σ_A σ_f` is the spin sum of `σ_{A Δ f}`. -/
theorem curResp_sum_mul_pairSpin (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (A : Finset V) {u v : V} (huv : u ≠ v) :
    ∑ S ∈ Vs.powerset, (∏ x ∈ A, spin S x) * pairSpin S s(u, v) *
        Real.exp (∑ e ∈ E, J e * pairSpin S e) =
      ∑ S ∈ Vs.powerset, (∏ x ∈ symmDiff A {u, v}, spin S x) *
        Real.exp (∑ e ∈ E, J e * pairSpin S e) := by
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [curResp_prod_mul_pairSpin S A huv]

/-- **The bond derivative.** `∂_{J_f} ⟨σ_A⟩ = ⟨σ_{A △ f}⟩ - ⟨σ_A⟩⟨σ_u σ_v⟩` for `f = s(u, v)`. -/
theorem curResp_hasDerivAt_corr (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) {u v : V} (hf : s(u, v) ∈ E)
    (A : Finset V) :
    HasDerivAt (fun x ↦ curResp_corr Vs E (Function.update J s(u, v) x) A)
      (curResp_corr Vs E J (symmDiff A {u, v}) -
        curResp_corr Vs E J A * curResp_corr Vs E J {u, v}) (J s(u, v)) := by
  have huv := (curResp_ends Vs E hE hf).1
  have hN := curResp_hasDerivAt_num Vs E J hf (fun S ↦ ∏ x ∈ A, spin S x) (J s(u, v))
  have hD := curResp_hasDerivAt_num Vs E J hf (fun _ ↦ 1) (J s(u, v))
  simp only [one_mul, Function.update_eq_self] at hN hD
  have hpos := curResp_Zspin_pos Vs E J
  have hD0 : (∑ S ∈ Vs.powerset,
      Real.exp (∑ e ∈ E, Function.update J s(u, v) (J s(u, v)) e * pairSpin S e)) ≠ 0 := by
    rw [Function.update_eq_self]
    exact hpos.ne'
  have hq := hN.div hD hD0
  have hfun : (fun x ↦ curResp_corr Vs E (Function.update J s(u, v) x) A) =
      fun y ↦ (∑ S ∈ Vs.powerset, (∏ x ∈ A, spin S x) *
          Real.exp (∑ e ∈ E, Function.update J s(u, v) y e * pairSpin S e)) /
        ∑ S ∈ Vs.powerset, Real.exp (∑ e ∈ E, Function.update J s(u, v) y e * pairSpin S e) := by
    funext y
    simp only [curResp_corr, graphGibbs]
  rw [hfun]
  refine hq.congr_deriv ?_
  simp only [Function.update_eq_self]
  rw [curResp_sum_mul_pairSpin Vs E J A huv, curResp_corr_def, curResp_corr_def,
    curResp_corr_def]
  have h2 : ∑ S ∈ Vs.powerset, pairSpin S s(u, v) * Real.exp (∑ e ∈ E, J e * pairSpin S e) =
      ∑ S ∈ Vs.powerset, (∏ x ∈ ({u, v} : Finset V), spin S x) *
        Real.exp (∑ e ∈ E, J e * pairSpin S e) := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [curResp_pairSpin_eq_prod S huv]
  rw [h2]
  unfold curResp_Zspin at hpos ⊢
  field_simp

/-- The covariance `⟨σ_A σ_f⟩ - ⟨σ_A⟩⟨σ_f⟩` of `σ_A` with a bond spin, as a function of the
bond. -/
def curResp_covBond (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (A : Finset V)
    (f : Sym2 V) : ℝ :=
  graphGibbs Vs E J (fun S ↦ (∏ x ∈ A, spin S x) * pairSpin S f) -
    curResp_corr Vs E J A * graphGibbs Vs E J (fun S ↦ pairSpin S f)

/-- On a non-diagonal bond `s(u, v)` the bond covariance is `⟨σ_{A Δ uv}⟩ - ⟨σ_A⟩⟨σ_u σ_v⟩`. -/
theorem curResp_covBond_mk (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (A : Finset V) {u v : V} (huv : u ≠ v) :
    curResp_covBond Vs E J A s(u, v) =
      curResp_corr Vs E J (symmDiff A {u, v}) -
        curResp_corr Vs E J A * curResp_corr Vs E J {u, v} := by
  unfold curResp_covBond curResp_corr
  congr 1
  · congr 1
    funext S
    exact curResp_prod_mul_pairSpin S A huv
  · congr 2
    funext S
    exact curResp_pairSpin_eq_prod S huv

/-- **Homogeneous derivative.** Along the homogeneous direction `J ≡ K`, the derivative of
`⟨σ_A⟩` is the sum over the bonds `f ∈ E` of the covariances of `σ_A` and `σ_f`. -/
theorem curResp_hasDerivAt_corr_homog (Vs : Finset V) (E : Finset (Sym2 V)) (A : Finset V)
    (K : ℝ) :
    HasDerivAt (fun K' ↦ curResp_corr Vs E (fun _ ↦ K') A)
      (∑ f ∈ E, curResp_covBond Vs E (fun _ ↦ K) A f) K := by
  have hN := curResp_hasDerivAt_num_homog Vs E (fun S ↦ ∏ x ∈ A, spin S x) K
  have hD := curResp_hasDerivAt_num_homog Vs E (fun _ ↦ 1) K
  simp only [one_mul] at hN hD
  have hpos := curResp_Zspin_pos Vs E (fun _ ↦ K)
  have hq := hN.div hD hpos.ne'
  have hfun : (fun K' ↦ curResp_corr Vs E (fun _ ↦ K') A) =
      fun y ↦ (∑ S ∈ Vs.powerset, (∏ x ∈ A, spin S x) *
          Real.exp (∑ e ∈ E, (fun _ ↦ y) e * pairSpin S e)) /
        ∑ S ∈ Vs.powerset, Real.exp (∑ e ∈ E, (fun _ ↦ y) e * pairSpin S e) := by
    funext y
    simp only [curResp_corr, graphGibbs]
  rw [hfun]
  refine hq.congr_deriv ?_
  have h1 : ∑ S ∈ Vs.powerset, ((∏ x ∈ A, spin S x) * ∑ f ∈ E, pairSpin S f) *
        Real.exp (∑ e ∈ E, K * pairSpin S e) =
      ∑ f ∈ E, ∑ S ∈ Vs.powerset, (∏ x ∈ A, spin S x) * pairSpin S f *
        Real.exp (∑ e ∈ E, K * pairSpin S e) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  have h2 : ∑ S ∈ Vs.powerset, (∑ f ∈ E, pairSpin S f) * Real.exp (∑ e ∈ E, K * pairSpin S e) =
      ∑ f ∈ E, ∑ S ∈ Vs.powerset, pairSpin S f * Real.exp (∑ e ∈ E, K * pairSpin S e) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.sum_mul]
  rw [h1, h2]
  unfold curResp_covBond curResp_corr graphGibbs
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_div]
  unfold curResp_Zspin at hpos
  field_simp

end

end Ising3D
