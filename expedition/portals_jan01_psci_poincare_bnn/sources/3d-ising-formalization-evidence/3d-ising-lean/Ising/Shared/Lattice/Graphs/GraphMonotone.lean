import Ising.Shared.Lattice.Graphs.GraphGriffiths

/-!
# Monotonicity of ferromagnetic correlations in the graph
-/

namespace Ising3D

variable {V : Type*} [DecidableEq V]

/-- The bond spin `σ_c σ_d` of a configuration is `1` or `-1`. -/
theorem spin_mul_spin_eq_one_or_neg_one (S : Finset V) (c d : V) :
    spin S c * spin S d = 1 ∨ spin S c * spin S d = -1 := by
  unfold spin
  split_ifs <;> norm_num

/-- For a sign `σ = ±1`, `exp (j σ) = cosh j + σ sinh j`. -/
theorem exp_mul_sign_eq_cosh_add (j σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    Real.exp (j * σ) = Real.cosh j + σ * Real.sinh j := by
  rcases hσ with rfl | rfl
  · rw [mul_one, one_mul, Real.cosh_add_sinh]
  · rw [mul_neg_one, neg_one_mul, ← sub_eq_add_neg, Real.cosh_sub_sinh]

/-- Adding a ferromagnetic bond does not decrease `⟨σ_A⟩`. -/
theorem graphGibbs_le_insert (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (c d : V) (hc : c ∈ Vs) (hd : d ∈ Vs) (hcd : c ≠ d) (hnot : s(c, d) ∉ E)
    (hJe : 0 ≤ J s(c, d)) (A : Finset V) (hA : A ⊆ Vs) :
    graphGibbs Vs E J (fun S ↦ ∏ x ∈ A, spin S x) ≤
      graphGibbs Vs (insert s(c, d) E) J (fun S ↦ ∏ x ∈ A, spin S x) := by
  have hsh : 0 ≤ Real.sinh (J s(c, d)) := Real.sinh_nonneg_iff.mpr hJe
  have key : ∀ S : Finset V, Real.exp (∑ e ∈ insert s(c, d) E, J e * pairSpin S e) =
      Real.exp (∑ e ∈ E, J e * pairSpin S e) *
        (Real.cosh (J s(c, d)) + spin S c * spin S d * Real.sinh (J s(c, d))) := by
    intro S
    rw [Finset.sum_insert hnot, Real.exp_add, mul_comm]
    congr 1
    exact exp_mul_sign_eq_cosh_add _ _ (spin_mul_spin_eq_one_or_neg_one S c d)
  have hpos : ∀ F : Finset (Sym2 V),
      0 < ∑ S ∈ Vs.powerset, Real.exp (∑ e ∈ F, J e * pairSpin S e) :=
    fun F ↦ Finset.sum_pos (fun S _ ↦ Real.exp_pos _) ⟨∅, Finset.empty_mem_powerset Vs⟩
  have hG := graphGibbs_prod_spin_mul_le Vs E J hE hJ A hA c d hc hd hcd
  have hZ := hpos E
  have hZ' := hpos (insert s(c, d) E)
  unfold graphGibbs at hG ⊢
  simp only [key] at hZ' ⊢
  have hnum : ∑ S ∈ Vs.powerset, (∏ x ∈ A, spin S x) * (Real.exp (∑ e ∈ E, J e * pairSpin S e) *
      (Real.cosh (J s(c, d)) + spin S c * spin S d * Real.sinh (J s(c, d)))) =
      Real.cosh (J s(c, d)) *
          ∑ S ∈ Vs.powerset, (∏ x ∈ A, spin S x) * Real.exp (∑ e ∈ E, J e * pairSpin S e) +
        Real.sinh (J s(c, d)) * ∑ S ∈ Vs.powerset, (∏ x ∈ A, spin S x) *
          (spin S c * spin S d) * Real.exp (∑ e ∈ E, J e * pairSpin S e) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ ↦ by ring
  have hden : ∑ S ∈ Vs.powerset, Real.exp (∑ e ∈ E, J e * pairSpin S e) *
      (Real.cosh (J s(c, d)) + spin S c * spin S d * Real.sinh (J s(c, d))) =
      Real.cosh (J s(c, d)) * ∑ S ∈ Vs.powerset, Real.exp (∑ e ∈ E, J e * pairSpin S e) +
        Real.sinh (J s(c, d)) * ∑ S ∈ Vs.powerset,
          spin S c * spin S d * Real.exp (∑ e ∈ E, J e * pairSpin S e) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ ↦ by ring
  rw [hden] at hZ'
  rw [hnum, hden]
  beta_reduce at hG
  set Z := ∑ S ∈ Vs.powerset, Real.exp (∑ e ∈ E, J e * pairSpin S e)
  set Na := ∑ S ∈ Vs.powerset, (∏ x ∈ A, spin S x) * Real.exp (∑ e ∈ E, J e * pairSpin S e)
  set Nb := ∑ S ∈ Vs.powerset, spin S c * spin S d * Real.exp (∑ e ∈ E, J e * pairSpin S e)
  set Nm := ∑ S ∈ Vs.powerset,
    (∏ x ∈ A, spin S x) * (spin S c * spin S d) * Real.exp (∑ e ∈ E, J e * pairSpin S e)
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hZ hZ) hZ, ← mul_assoc] at hG
  have h1 : Na * Nb ≤ Nm * Z := le_of_mul_le_mul_right hG hZ
  rw [div_le_div_iff₀ hZ hZ']
  nlinarith [mul_le_mul_of_nonneg_left h1 hsh]

/-- `⟨σ_A⟩` is monotone in the set of ferromagnetic bonds. -/
theorem graphGibbs_mono_edges (Vs : Finset V) (E E' : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE' : ∀ e ∈ E', ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (hJ : ∀ e ∈ E', 0 ≤ J e) (hsub : E ⊆ E')
    (A : Finset V) (hA : A ⊆ Vs) :
    graphGibbs Vs E J (fun S ↦ ∏ x ∈ A, spin S x) ≤
      graphGibbs Vs E' J (fun S ↦ ∏ x ∈ A, spin S x) := by
  suffices h : ∀ D : Finset (Sym2 V), E ∪ D ⊆ E' →
      graphGibbs Vs E J (fun S ↦ ∏ x ∈ A, spin S x) ≤
        graphGibbs Vs (E ∪ D) J (fun S ↦ ∏ x ∈ A, spin S x) by
    have hD : E ∪ (E' \ E) = E' := Finset.union_sdiff_of_subset hsub
    simpa only [hD] using h (E' \ E) hD.le
  intro D
  induction D using Finset.induction_on with
  | empty => intro _; rw [Finset.union_empty]
  | insert e D _ ih =>
    intro hsubD
    have h1 : E ∪ D ⊆ E' :=
      (Finset.union_subset_union_right (Finset.subset_insert e D)).trans hsubD
    refine (ih h1).trans ?_
    rw [Finset.union_insert]
    by_cases heD : e ∈ E ∪ D
    · rw [Finset.insert_eq_of_mem heD]
    · have heE' : e ∈ E' := hsubD (Finset.mem_union_right E (Finset.mem_insert_self e D))
      obtain ⟨hdiag, hmem⟩ := hE' e heE'
      induction e using Sym2.ind with
      | _ c d =>
        exact graphGibbs_le_insert Vs (E ∪ D) J (fun e he ↦ hE' e (h1 he))
          (fun e he ↦ hJ e (h1 he)) c d (hmem c (Sym2.mem_mk_left c d))
          (hmem d (Sym2.mem_mk_right c d)) (fun h ↦ hdiag (Sym2.mk_isDiag_iff.mpr h)) heD
          (hJ _ heE') A hA

/-- Flipping the spin at `a` does not change the spin at any other site `x ≠ a`. -/
theorem spin_insert_of_ne (S : Finset V) {a x : V} (h : x ≠ a) :
    spin (insert a S) x = spin S x := by
  simp only [spin, Finset.mem_insert, h, false_or]

/-- Adding one vertex `a ∉ W` that lies on no bond and not in `A` leaves `⟨σ_A⟩` unchanged. -/
theorem graphGibbs_insert_vertex (W : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (a : V) (ha : a ∉ W) (hE : ∀ e ∈ E, ∀ v ∈ e, v ≠ a) (A : Finset V) (hA : a ∉ A) :
    graphGibbs (insert a W) E J (fun S ↦ ∏ x ∈ A, spin S x) =
      graphGibbs W E J (fun S ↦ ∏ x ∈ A, spin S x) := by
  have hw : ∀ S : Finset V,
      ∑ e ∈ E, J e * pairSpin (insert a S) e = ∑ e ∈ E, J e * pairSpin S e := by
    intro S
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hv := hE e he
    induction e using Sym2.ind with
    | _ x y =>
      change J s(x, y) * (spin (insert a S) x * spin (insert a S) y) =
        J s(x, y) * (spin S x * spin S y)
      rw [spin_insert_of_ne S (hv x (Sym2.mem_mk_left x y)),
        spin_insert_of_ne S (hv y (Sym2.mem_mk_right x y))]
  have ho : ∀ S : Finset V, ∏ x ∈ A, spin (insert a S) x = ∏ x ∈ A, spin S x :=
    fun S ↦ Finset.prod_congr rfl fun x hx ↦ spin_insert_of_ne S fun h ↦ hA (h ▸ hx)
  unfold graphGibbs
  rw [Finset.sum_powerset_insert ha, Finset.sum_powerset_insert ha]
  simp only [hw, ho]
  rw [← two_mul, ← two_mul, mul_div_mul_left _ _ two_ne_zero]

/-- Adding vertices that carry no bond does not change `⟨σ_A⟩`. -/
theorem graphGibbs_superset_vertices (Vs Vs' : Finset V) (E : Finset (Sym2 V))
    (J : Sym2 V → ℝ) (hE : ∀ e ∈ E, ∀ v ∈ e, v ∈ Vs) (hsub : Vs ⊆ Vs') (A : Finset V)
    (hA : A ⊆ Vs) :
    graphGibbs Vs' E J (fun S ↦ ∏ x ∈ A, spin S x) =
      graphGibbs Vs E J (fun S ↦ ∏ x ∈ A, spin S x) := by
  suffices h : ∀ D : Finset V, Disjoint Vs D →
      graphGibbs (Vs ∪ D) E J (fun S ↦ ∏ x ∈ A, spin S x) =
        graphGibbs Vs E J (fun S ↦ ∏ x ∈ A, spin S x) by
    rw [← h (Vs' \ Vs) Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
  intro D
  induction D using Finset.induction_on with
  | empty => intro _; rw [Finset.union_empty]
  | insert a D haD ih =>
    intro hdisj
    have haVs : a ∉ Vs := fun h ↦
      Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self a D)
    rw [Finset.union_insert, graphGibbs_insert_vertex (Vs ∪ D) E J a
      (by simp only [Finset.mem_union, not_or]; exact ⟨haVs, haD⟩)
      (fun e he v hv h ↦ haVs (h ▸ hE e he v hv)) A (fun h ↦ haVs (hA h))]
    exact ih (hdisj.mono_right (Finset.subset_insert a D))

end Ising3D
