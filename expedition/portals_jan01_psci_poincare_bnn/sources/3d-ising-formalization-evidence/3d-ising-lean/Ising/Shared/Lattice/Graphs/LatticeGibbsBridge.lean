import Ising.Shared.Lattice.Graphs.GraphMonotone
import Ising.Shared.Foundations.BondCovariance
import Ising.Shared.Foundations.BoxSplit
import Ising.Shared.HighField.LatticeGas.GasClusterBasic

/-!
# The lattice Gibbs state as a graph Gibbs state; monotonicity in the region; translations
-/

namespace Ising3D

/-- The lattice edges of `Λ` are non-diagonal and have both ends in `Λ`. -/
theorem latticeEdges_valid (Λ : Finset Site) :
    ∀ e ∈ latticeEdges Λ, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Λ := by
  intro e he
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 he
  rw [mem_bonds_iff] at hb
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [Sym2.mk_isDiag_iff]
    intro h
    have h' := congrFun (left_eq_add.mp h) b.2
    simp [unitVec] at h'
  · rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact hb.1
    · exact hb.2

/-- The lattice edges are monotone in the region. -/
theorem latticeEdges_mono {Λ Λ' : Finset Site} (h : Λ ⊆ Λ') :
    latticeEdges Λ ⊆ latticeEdges Λ' := by
  refine Finset.image_subset_image fun b hb ↦ ?_
  rw [mem_bonds_iff] at hb ⊢
  exact ⟨h hb.1, h hb.2⟩

/-- A bond `(x, d)` is determined by the unordered pair `s(x, x + e_d)` of its ends. -/
theorem bond_sym2_injective :
    Function.Injective fun b : Site × Fin 3 ↦ s(b.1, b.1 + unitVec b.2) := by
  rintro ⟨x, d⟩ ⟨y, e⟩ h
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1
    have h3 := congrFun (add_left_cancel h2) d
    by_cases hde : d = e
    · rw [hde]
    · simp [unitVec, hde] at h3
  · simp only at h1 h2
    subst h1
    have h3 := congrFun h2 e
    by_cases hde : e = d
    · simp [unitVec, hde] at h3
      omega
    · simp [unitVec, hde] at h3

/-- At zero field and isotropic coupling, the Boltzmann weight is the graph Boltzmann weight of
the lattice edges. -/
theorem boltzmann_eq_exp_latticeEdges (Λ : Finset Site) (β : ℝ) (S : Finset Site) :
    boltzmann Λ (fun _ ↦ β) 0 S = Real.exp (∑ e ∈ latticeEdges Λ, β * pairSpin S e) := by
  rw [boltzmann, latticeEdges, Finset.sum_image fun b _ c _ h ↦ bond_sym2_injective h]
  simp [pairSpin, mul_assoc]

/-- The zero-field isotropic Gibbs state on `Λ` is the graph Gibbs state on its lattice edges. -/
theorem gibbs_eq_graphGibbs (Λ : Finset Site) (β : ℝ) (A : Finset Site → ℝ) :
    gibbs Λ (fun _ ↦ β) 0 A = graphGibbs Λ (latticeEdges Λ) (fun _ ↦ β) A := by
  simp only [gibbs, graphGibbs, partitionFn, boltzmann_eq_exp_latticeEdges]

/-- Ferromagnetic correlations increase with the region. -/
theorem gibbs_mono_region (β : ℝ) (hβ : 0 ≤ β) {Λ Λ' : Finset Site} (h : Λ ⊆ Λ')
    (A : Finset Site) (hA : A ⊆ Λ) :
    gibbs Λ (fun _ ↦ β) 0 (fun S ↦ ∏ x ∈ A, spin S x) ≤
      gibbs Λ' (fun _ ↦ β) 0 (fun S ↦ ∏ x ∈ A, spin S x) := by
  rw [gibbs_eq_graphGibbs, gibbs_eq_graphGibbs, ← graphGibbs_superset_vertices Λ Λ'
    (latticeEdges Λ) _ (fun e he ↦ (latticeEdges_valid Λ e he).2) h A hA]
  exact graphGibbs_mono_edges Λ' _ _ _ (latticeEdges_valid Λ') (fun _ _ ↦ hβ)
    (latticeEdges_mono h) A (hA.trans h)

/-- The spin of a translated configuration at a translated site. -/
theorem spin_image_add (S : Finset Site) (a x : Site) :
    spin (S.image (· + a)) (x + a) = spin S x := by
  simp [spin]

/-- Translating both the region and the configuration does not change the Boltzmann weight. -/
theorem boltzmann_image_add (Λ : Finset Site) (K : Fin 3 → ℝ) (h : ℝ) (S : Finset Site)
    (a : Site) :
    boltzmann (Λ.image (· + a)) K h (S.image (· + a)) = boltzmann Λ K h S := by
  have hb : bonds (Λ.image (· + a)) = (bonds Λ).image fun b ↦ (b.1 + a, b.2) := by
    ext b
    simp only [mem_bonds_iff, Finset.mem_image, Prod.exists]
    constructor
    · rintro ⟨⟨x, hx, hxb⟩, ⟨y, hy, hyb⟩⟩
      refine ⟨x, b.2, ⟨hx, ?_⟩, by rw [hxb]⟩
      have : y = x + unitVec b.2 := by
        rw [← add_right_cancel_iff (a := a), hyb, ← hxb, add_right_comm]
      rwa [← this]
    · rintro ⟨x, d, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨x, h1, rfl⟩, ⟨x + unitVec d, h2, add_right_comm _ _ _⟩⟩
  have hinj : Function.Injective fun b : Site × Fin 3 ↦ (b.1 + a, b.2) := by
    rintro ⟨x, d⟩ ⟨y, e⟩ hxy
    simp only [Prod.mk.injEq, add_left_inj] at hxy
    rw [hxy.1, hxy.2]
  rw [boltzmann, boltzmann, hb, Finset.sum_image fun b _ c _ h ↦ hinj h,
    Finset.sum_image fun x _ y _ h ↦ add_right_cancel h]
  simp only [add_right_comm _ a, spin_image_add]

/-- Translation covariance of the finite-volume Gibbs state. -/
theorem gibbs_image_add (Λ : Finset Site) (β : ℝ) (A : Finset Site) (a : Site) :
    gibbs (Λ.image (· + a)) (fun _ ↦ β) 0 (fun S ↦ ∏ x ∈ A.image (· + a), spin S x) =
      gibbs Λ (fun _ ↦ β) 0 (fun S ↦ ∏ x ∈ A, spin S x) := by
  rw [gibbs, gibbs, partitionFn, partitionFn, sum_powerset_image_add, sum_powerset_image_add]
  simp only [boltzmann_image_add, Finset.prod_image fun x _ y _ h ↦ add_right_cancel h,
    spin_image_add]

end Ising3D
