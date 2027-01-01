import Ising.Shared.Consequences.Arithmetic.ModRule
import Ising.Shared.Lattice.Coefficients.MixedDifference

/-!
# The reduced free energy is invariant under permutations of the three axes
-/

namespace Ising3D

/-- Permuting the coordinate axes of a site: `permSite σ x (σ d) = x d`. -/
def permSite (σ : Equiv.Perm (Fin 3)) (x : Site) : Site := fun d ↦ x (σ.symm d)

/-- The action of a permutation of the coordinate axes on bonds. -/
def permBond (σ : Equiv.Perm (Fin 3)) (b : Bond) : Bond := (permSite σ b.1, σ b.2)

/-- Permuting the axes back undoes permuting them. -/
theorem permSite_symm_permSite (σ : Equiv.Perm (Fin 3)) (x : Site) :
    permSite σ.symm (permSite σ x) = x := by
  funext d
  simp [permSite]

/-- Permuting the axes is injective on sites. -/
theorem permSite_injective (σ : Equiv.Perm (Fin 3)) : Function.Injective (permSite σ) :=
  Function.LeftInverse.injective (permSite_symm_permSite σ)

/-- Permuting the axes back undoes permuting them, on bonds. -/
theorem permBond_symm_permBond (σ : Equiv.Perm (Fin 3)) (b : Bond) :
    permBond σ.symm (permBond σ b) = b := by
  simp [permBond, permSite_symm_permSite]

/-- Permuting the axes undoes permuting them back, on bonds. -/
theorem permBond_permBond_symm (σ : Equiv.Perm (Fin 3)) (b : Bond) :
    permBond σ (permBond σ.symm b) = b := by
  simpa only [Equiv.symm_symm] using permBond_symm_permBond σ.symm b

/-- The two endpoints of `permBond σ b` are the images of the two endpoints of `b`. -/
theorem permBond_endpoints (σ : Equiv.Perm (Fin 3)) (b : Bond) :
    (permBond σ b).1 = permSite σ b.1 ∧
      (permBond σ b).1 + unitVec (permBond σ b).2 = permSite σ (b.1 + unitVec b.2) := by
  refine ⟨rfl, ?_⟩
  funext c
  simp only [permBond, permSite, unitVec, Pi.add_apply, Pi.single_apply,
    Equiv.symm_apply_eq]

/-- The degree of `permSite σ x` in the permuted bond set is the degree of `x`. -/
theorem bondDegree_image_permBond (σ : Equiv.Perm (Fin 3)) (E : Finset Bond) (x : Site) :
    bondDegree (E.image (permBond σ)) (permSite σ x) = bondDegree E x := by
  unfold bondDegree
  rw [Finset.filter_image, Finset.card_image_of_injective _
    (Function.LeftInverse.injective (permBond_symm_permBond σ))]
  refine congrArg Finset.card (Finset.filter_congr fun b _ ↦ ?_)
  rw [(permBond_endpoints σ b).2, (permBond_endpoints σ b).1,
    (permSite_injective σ).eq_iff, (permSite_injective σ).eq_iff]

/-- A permutation of the axes preserves evenness of bond sets. -/
theorem isEvenSet_image_permBond (σ : Equiv.Perm (Fin 3)) (E : Finset Bond) :
    IsEvenSet (E.image (permBond σ)) ↔ IsEvenSet E := by
  constructor
  · intro h x
    rw [← bondDegree_image_permBond σ E x]
    exact h _
  · intro h y
    rw [← permSite_symm_permSite σ.symm y, Equiv.symm_symm, bondDegree_image_permBond]
    exact h _

/-- A permutation of the axes permutes the direction counts. -/
theorem dirCount_image_permBond (σ : Equiv.Perm (Fin 3)) (E : Finset Bond) (d : Fin 3) :
    dirCount (E.image (permBond σ)) d = dirCount E (σ.symm d) := by
  unfold dirCount
  rw [Finset.filter_image, Finset.card_image_of_injective _
    (Function.LeftInverse.injective (permBond_symm_permBond σ))]
  refine congrArg Finset.card (Finset.filter_congr fun b _ ↦ ?_)
  simp [permBond, Equiv.eq_symm_apply]

/-- A permutation of the axes permutes the half-exponent monomial. -/
theorem halfMonomial_image_permBond (σ : Equiv.Perm (Fin 3)) (E : Finset Bond) :
    halfMonomial (E.image (permBond σ)) = Finsupp.mapDomain σ (halfMonomial E) := by
  ext c
  rw [Finsupp.mapDomain_equiv_apply]
  change dirCount (E.image (permBond σ)) c / 2 = dirCount E (σ.symm c) / 2
  rw [dirCount_image_permBond]

/-- The even subsets of the permuted bond set are the permuted even subsets. -/
theorem evenSubsets_image_permBond (σ : Equiv.Perm (Fin 3)) (G : Finset Bond) :
    evenSubsets (G.image (permBond σ)) = (evenSubsets G).image (Finset.image (permBond σ)) := by
  classical
  unfold evenSubsets
  rw [Finset.powerset_image, Finset.filter_image]
  congr 1
  exact Finset.filter_congr fun E _ ↦ isEvenSet_image_permBond σ E

/-- `halfSeries` as a sum of monomials. -/
theorem halfSeries_eq_sum_monomial (G : Finset Bond) :
    halfSeries G = ∑ E ∈ evenSubsets G, MvPowerSeries.monomial (halfMonomial E) (1 : ℚ) := by
  rw [halfSeries, halfPoly, map_sum, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
  simp [MvPolynomial.coe_monomial]

/-- Permuting the axes of the bond set permutes the variables of `halfSeries`. -/
theorem halfSeries_image_permBond (σ : Equiv.Perm (Fin 3)) (G : Finset Bond) :
    halfSeries (G.image (permBond σ)) = MvPowerSeries.rename σ (halfSeries G) := by
  rw [halfSeries_eq_sum_monomial, halfSeries_eq_sum_monomial, evenSubsets_image_permBond,
    Finset.sum_image fun E _ F _ h ↦ Finset.image_injective
      (Function.LeftInverse.injective (permBond_symm_permBond σ)) h, map_sum]
  refine Finset.sum_congr rfl fun E _ ↦ ?_
  rw [MvPowerSeries.rename_monomial, halfMonomial_image_permBond]

/-- Permuting the axes of the bond set permutes the variables of `logSeries`. -/
theorem logSeries_image_permBond (σ : Equiv.Perm (Fin 3)) (G : Finset Bond) :
    logSeries (G.image (permBond σ)) = MvPowerSeries.rename σ (logSeries G) := by
  rw [logSeries, logSeries, rename_subst_powerSeries _ (PowerSeries.HasSubst.of_constantCoeff_zero
    (by rw [map_sub, constantCoeff_halfSeries, map_one, sub_self])), map_sub, map_one,
    halfSeries_image_permBond]

/-- Permuting the axes maps the bonds of a box onto the bonds of the permuted box. -/
theorem image_permBond_bonds_box (σ : Equiv.Perm (Fin 3)) (L : Fin 3 → ℕ) :
    (bonds (box L)).image (permBond σ) = bonds (box fun d ↦ L (σ.symm d)) := by
  have hbox : ∀ x : Site, permSite σ x ∈ box (fun d ↦ L (σ.symm d)) ↔ x ∈ box L := by
    intro x
    simp only [mem_box, permSite]
    constructor
    · intro h d
      simpa using h (σ d)
    · exact fun h d ↦ h _
  have hmem : ∀ (Λ : Finset Site) (b : Bond), b ∈ bonds Λ ↔ b.1 ∈ Λ ∧ b.1 + unitVec b.2 ∈ Λ :=
    fun Λ b ↦ by simp [bonds]
  ext b'
  rw [Finset.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [hmem] at hb ⊢
    rw [(permBond_endpoints σ b).2, (permBond_endpoints σ b).1, hbox, hbox]
    exact hb
  · intro hb'
    refine ⟨permBond σ.symm b', ?_, ?_⟩
    · rw [hmem] at hb' ⊢
      rw [← hbox, ← hbox, ← (permBond_endpoints σ _).1, ← (permBond_endpoints σ _).2]
      simpa only [permBond_permBond_symm] using hb'
    · exact permBond_permBond_symm σ b'

/-- The coefficient of a renamed series at a permuted exponent. -/
theorem coeff_mapDomain_rename_perm (σ : Equiv.Perm (Fin 3)) (m : Fin 3 →₀ ℕ)
    (F : MvPowerSeries (Fin 3) ℚ) :
    MvPowerSeries.coeff (Finsupp.mapDomain σ m) (MvPowerSeries.rename σ F) =
      MvPowerSeries.coeff m F := by
  have h := MvPowerSeries.coeff_embDomain_rename σ.toEmbedding F m
  rw [Finsupp.embDomain_eq_mapDomain] at h
  exact h

/-- The coefficient of the free energy at a permuted exponent. -/
theorem coeff_mapDomain_htFreeEnergy (σ : Equiv.Perm (Fin 3)) (m : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff (Finsupp.mapDomain σ m) htFreeEnergy =
      MvPowerSeries.coeff m htFreeEnergy := by
  have hdeg : (Finsupp.mapDomain σ m).degree = m.degree := Finsupp.degree_mapDomain _ _
  rw [coeff_htFreeEnergy_eq_mixedDifference (Finsupp.mapDomain σ m)
      (fun _ ↦ 2 * m.degree + 1) (fun _ ↦ hdeg.symm ▸ le_rfl),
    coeff_htFreeEnergy_eq_mixedDifference m (fun _ ↦ 2 * m.degree + 1) (fun _ ↦ le_rfl)]
  have hbox : ∀ ε : Fin 3 → Fin 2,
      bonds (box fun d ↦ 2 * m.degree + 1 - (ε d : ℕ)) =
        (bonds (box fun d ↦ 2 * m.degree + 1 - (ε (σ d) : ℕ))).image (permBond σ) := by
    intro ε
    rw [image_permBond_bonds_box]
    simp
  let e : (Fin 3 → Fin 2) ≃ (Fin 3 → Fin 2) :=
    ⟨fun ε ↦ ε ∘ σ, fun ε ↦ ε ∘ σ.symm, fun ε ↦ by ext; simp, fun ε ↦ by ext; simp⟩
  refine Fintype.sum_equiv e _ _ fun ε ↦ ?_
  rw [hbox, logSeries_image_permBond, coeff_mapDomain_rename_perm]
  congr 2
  exact (Equiv.sum_comp σ fun d ↦ (ε d : ℕ)).symm

/-- `f(q, u, v)` is invariant under every permutation of its three variables. -/
theorem isSymm₃_htFreeEnergy : IsSymm₃ htFreeEnergy := by
  intro σ
  ext n
  have hn : Finsupp.mapDomain σ (Finsupp.mapDomain σ.symm n) = n := by
    rw [← Finsupp.mapDomain_comp]
    simp
  rw [← hn, coeff_mapDomain_rename_perm, coeff_mapDomain_htFreeEnergy, hn]

end Ising3D
