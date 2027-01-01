import Ising.PaperII.Numerics.WalkRecursion.Trunc

/-!
# Stage SawT: invariance under the signed permutations of the axes (step 9, last remark)

`evidence/compnote_2026_12_03/ANCHOR.md`, step 9, last sentence. The exact recursion `sawT_R`
visits the neighbours in the fixed order of `sawT_dirs`, so only its coefficients of index at
most `r` (budget `r`) are invariant under the symmetries of the lattice; the values of the
recursion as run, `sawT_Rt`, are invariant, because they are truncations of the occupation
ratio (`sawT_exact_ball`), which is.

* `sawT_isSymm g`: the additive bijection `g` of `ℤ³` maps the set of lattice steps onto
  itself.
* `sawT_bonds_image`, `sawT_Xi_image`, `sawT_nb_image`, `sawT_ratio_image`: the number of
  bonds, the polynomial `Ξ_W(d)`, the boost of the neighbours and the occupation ratio are
  transported by such a `g`.
* `sawT_R_symm_coeff`, `sawT_Rt_symm`: the coefficients of index at most `r` of the exact
  recursion, and the values of the recursion as run, are invariant under `g`.
* `sawT_signedPerm σ ε`: the signed permutation `x ↦ (ε_i x_{σ i})_i` of the three axes
  (`σ` a permutation of the axes, `ε_i = ±1`); `sawT_signedPerm_isSymm`: it maps the lattice
  steps onto themselves; `sawT_Rt_signedPerm`: invariance of the recursion as run under the
  48 signed permutations.
-/

set_option autoImplicit false

open Polynomial
open scoped PowerSeries

namespace Ising3D

noncomputable section

/-! ### Lattice symmetries -/

/-- A symmetry of the lattice: an additive bijection of `ℤ³` that maps the set of the six
lattice steps onto itself. -/
def sawT_isSymm (g : Site ≃+ Site) : Prop := ∀ w : Site, g w ∈ sawT_dirs ↔ w ∈ sawT_dirs

/-- A lattice symmetry preserves the number of bonds of a finite set. -/
theorem sawT_bonds_image (g : Site ≃+ Site) (hg : sawT_isSymm g) (S : Finset Site) :
    (bonds (S.image g)).card = (bonds S).card := by
  induction S using Finset.induction_on with
  | empty => rfl
  | insert x S hx ih =>
    have hgx : g x ∉ S.image g := fun h ↦ hx (g.injective.mem_finset_image.1 h)
    rw [Finset.image_insert, sawT_bonds_insert _ _ hgx, sawT_bonds_insert _ _ hx, ih,
      Finset.sum_image g.injective.injOn]
    refine congrArg ((bonds S).card + ·) (Finset.sum_congr rfl fun v _ ↦ ?_)
    rw [← map_sub, sawT_dirs_count_eq, sawT_dirs_count_eq]
    simp only [hg (v - x)]

/-- The weight of a set is transported by a lattice symmetry. -/
theorem sawT_wt_image (g : Site ≃+ Site) (hg : sawT_isSymm g) (d : Site → ℕ)
    (S : Finset Site) : sawT_wt (fun v ↦ d (g.symm v)) (S.image g) = sawT_wt d S := by
  rw [sawT_wt, sawT_wt, Finset.card_image_of_injective _ g.injective,
    Finset.sum_image g.injective.injOn, sawT_bonds_image g hg S]
  simp only [AddEquiv.symm_apply_apply]

/-- The polynomial `Ξ_W(d)` is transported by a lattice symmetry:
`Ξ_{g W}(d ∘ g⁻¹) = Ξ_W(d)`. -/
theorem sawT_Xi_image (g : Site ≃+ Site) (hg : sawT_isSymm g) (W : Finset Site)
    (d : Site → ℕ) : sawT_Xi (W.image g) (fun v ↦ d (g.symm v)) = sawT_Xi W d := by
  rw [sawT_Xi, sawT_Xi]
  refine (Finset.sum_nbij' (fun S ↦ S.image g) (fun T ↦ T.image g.symm) ?_ ?_ ?_ ?_ ?_).symm
  · intro S hS
    exact Finset.mem_powerset.2 (Finset.image_subset_image (Finset.mem_powerset.1 hS))
  · intro T hT
    rw [Finset.mem_powerset] at hT ⊢
    intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (hT hv)
    rwa [AddEquiv.symm_apply_apply]
  · intro S _
    ext v
    simp
  · intro T _
    ext v
    simp
  · intro S _
    exact (sawT_wt_image g hg d S).symm

/-- The boost of the neighbours is transported by a lattice symmetry. -/
theorem sawT_nb_image (g : Site ≃+ Site) (hg : sawT_isSymm g) (x : Site) (d : Site → ℕ) :
    sawT_nb (g x) (fun v ↦ d (g.symm v)) = fun v ↦ sawT_nb x d (g.symm v) := by
  funext v
  have h : v - g x ∈ sawT_dirs ↔ g.symm v - x ∈ sawT_dirs := by
    rw [← hg (g.symm v - x), map_sub, AddEquiv.apply_symm_apply]
  simp only [sawT_nb, h]

/-- The occupation ratio is transported by a lattice symmetry:
`𝓡_{g W}(g x; d ∘ g⁻¹) = 𝓡_W(x; d)`. -/
theorem sawT_ratio_image (g : Site ≃+ Site) (hg : sawT_isSymm g) (W : Finset Site)
    (d : Site → ℕ) (x : Site) :
    sawT_ratio (W.image g) (fun v ↦ d (g.symm v)) (g x) = sawT_ratio W d x := by
  rw [sawT_ratio, sawT_ratio, ← Finset.image_erase g.injective, sawT_nb_image g hg,
    sawT_Xi_image g hg, sawT_Xi_image g hg, AddEquiv.symm_apply_apply]

/-! ### Invariance of the recursion -/

/-- **Symmetry of the exact recursion, through order `z^r`.** For a lattice symmetry `g`, the
recursion with budget `r` started from the transported data has the same coefficients of
index at most `r`. -/
theorem sawT_R_symm_coeff (g : Site ≃+ Site) (hg : sawT_isSymm g) (r : ℕ) (P : Finset Site)
    (d : Site → ℕ) (u : Site) (k : ℕ) (hk : k ≤ r) :
    PowerSeries.coeff k (sawT_R r (P.image g) (fun v ↦ d (g.symm v)) (g u)) =
      PowerSeries.coeff k (sawT_R r P d u) := by
  set V : Finset Site := exAH_ball u (r - 1) ∪ (exAH_ball (g u) (r - 1)).image g.symm with hV
  have h1 : exAH_ball u (r - 1) ⊆ V := Finset.subset_union_left
  have h2 : exAH_ball (g u) (r - 1) ⊆ V.image g := by
    intro y hy
    exact Finset.mem_image.2 ⟨g.symm y,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy), g.apply_symm_apply y⟩
  rw [sawT_exact_ball r (V.image g) _ _ _ h2 k hk, sawT_exact_ball r V P d u h1 k hk,
    ← Finset.image_sdiff _ _ g.injective, sawT_ratio_image g hg]

/-- **Symmetry of the recursion as run.** For a lattice symmetry `g`, transporting the removed
set, the boosts and the site by `g` does not change the value of the truncated recursion. -/
theorem sawT_Rt_symm (g : Site ≃+ Site) (hg : sawT_isSymm g) (r : ℕ) (P : Finset Site)
    (d : Site → ℕ) (u : Site) :
    sawT_Rt r (P.image g) (fun v ↦ d (g.symm v)) (g u) = sawT_Rt r P d u := by
  rw [sawT_Rt_eq_cut, sawT_Rt_eq_cut]
  refine PowerSeries.ext fun k ↦ ?_
  rw [sawT_coeff_cut, sawT_coeff_cut]
  by_cases hk : k < r + 1
  · simp only [hk, ↓reduceIte]
    exact sawT_R_symm_coeff g hg r P d u k (by omega)
  · simp only [hk, ↓reduceIte]

/-! ### The signed permutations of the axes -/

/-- The signed permutation `x ↦ (ε_i x_{σ i})_i` of the three axes, for a permutation `σ` of
the axes and signs `ε_i = ±1`, as an additive bijection of `ℤ³`. -/
def sawT_signedPerm (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤˣ) : Site ≃+ Site where
  toFun x := fun i ↦ (ε i : ℤ) * x (σ i)
  invFun y := fun j ↦ (ε (σ.symm j) : ℤ) * y (σ.symm j)
  left_inv x := by
    funext j
    simp only [Equiv.apply_symm_apply, ← mul_assoc]
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
  right_inv y := by
    funext i
    simp only [Equiv.symm_apply_apply, ← mul_assoc]
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, mul_add]

/-- A signed permutation maps the unit vector `e_i` to `ε_j e_j`, `j = σ⁻¹ i`. -/
theorem sawT_signedPerm_unitVec (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤˣ) (i : Fin 3) :
    sawT_signedPerm σ ε (unitVec i) = (ε (σ.symm i) : ℤ) • unitVec (σ.symm i) := by
  funext k
  show (ε k : ℤ) * unitVec i (σ k) = ((ε (σ.symm i) : ℤ) • unitVec (σ.symm i)) k
  by_cases h : σ k = i
  · subst h
    simp [unitVec]
  · have h1 : k ≠ σ.symm i := fun hk ↦ h (by rw [hk, Equiv.apply_symm_apply])
    simp [unitVec, h, h1]

/-- A signed permutation maps lattice steps to lattice steps. -/
theorem sawT_signedPerm_mem (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤˣ) {w : Site}
    (hw : w ∈ sawT_dirs) : sawT_signedPerm σ ε w ∈ sawT_dirs := by
  have hunit : ∀ i : Fin 3, sawT_signedPerm σ ε (unitVec i) ∈ sawT_dirs := by
    intro i
    rw [sawT_signedPerm_unitVec]
    rcases Int.units_eq_one_or (ε (σ.symm i)) with h | h
    · exact sawT_mem_dirs.2 ⟨σ.symm i, Or.inl (by rw [h, Units.val_one, one_smul])⟩
    · exact sawT_mem_dirs.2 ⟨σ.symm i,
        Or.inr (by rw [h, Units.val_neg, Units.val_one, neg_smul, one_smul])⟩
  obtain ⟨i, rfl | rfl⟩ := sawT_mem_dirs.1 hw
  · exact hunit i
  · rw [map_neg]
    exact sawT_neg_mem_dirs (hunit i)

/-- The signed permutations of the axes are lattice symmetries: they map the set of lattice
steps onto itself. -/
theorem sawT_signedPerm_isSymm (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤˣ) :
    sawT_isSymm (sawT_signedPerm σ ε) := by
  intro w
  refine ⟨fun h ↦ ?_, sawT_signedPerm_mem σ ε⟩
  have h1 := sawT_signedPerm_mem σ.symm (fun j ↦ ε (σ.symm j)) h
  have h2 : sawT_signedPerm σ.symm (fun j ↦ ε (σ.symm j)) (sawT_signedPerm σ ε w) = w :=
    (sawT_signedPerm σ ε).symm_apply_apply w
  rwa [h2] at h1

/-- **Invariance under the signed permutations of the axes (step 9).** The values of the
recursion as run are invariant under the 48 signed permutations `g` of the three axes:
`sawT_Rt r (g P) (d ∘ g⁻¹) (g u) = sawT_Rt r P d u`. -/
theorem sawT_Rt_signedPerm (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤˣ) (r : ℕ)
    (P : Finset Site) (d : Site → ℕ) (u : Site) :
    sawT_Rt r (P.image (sawT_signedPerm σ ε))
        (fun v ↦ d ((sawT_signedPerm σ ε).symm v)) (sawT_signedPerm σ ε u) =
      sawT_Rt r P d u :=
  sawT_Rt_symm (sawT_signedPerm σ ε) (sawT_signedPerm_isSymm σ ε) r P d u

end

end Ising3D
