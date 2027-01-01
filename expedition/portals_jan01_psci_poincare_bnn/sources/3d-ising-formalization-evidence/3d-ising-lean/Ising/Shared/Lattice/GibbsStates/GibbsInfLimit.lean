import Ising.Shared.Lattice.Graphs.LatticeGibbsBridge

/-!
# The infinite-volume free state: existence of correlations and translation invariance
-/

open Filter Topology

namespace Ising3D

/-- Membership in the centred cube: every coordinate has absolute value at most `n`. -/
theorem mem_cube_iff_abs_le {n : ℕ} {x : Site} : x ∈ cube n ↔ ∀ d, |x d| ≤ n := by
  simp [cube, Fintype.mem_piFinset, abs_le]

/-- The centred cubes increase with the side. -/
theorem cube_subset_cube {m n : ℕ} (h : m ≤ n) : cube m ⊆ cube n := by
  intro x hx
  rw [mem_cube_iff_abs_le] at hx ⊢
  exact fun d ↦ (hx d).trans (by exact_mod_cast h)

/-- Every finite set of sites lies in some centred cube. -/
theorem exists_subset_cube (A : Finset Site) : ∃ n₀ : ℕ, A ⊆ cube n₀ := by
  refine ⟨A.sup fun x ↦ Finset.univ.sup fun d ↦ (x d).natAbs, fun x hx ↦ ?_⟩
  rw [mem_cube_iff_abs_le]
  intro d
  have h1 : (x d).natAbs ≤ Finset.univ.sup fun d ↦ (x d).natAbs :=
    Finset.le_sup (f := fun d ↦ (x d).natAbs) (Finset.mem_univ d)
  have h2 := Finset.le_sup (f := fun x ↦ Finset.univ.sup fun d ↦ (x d).natAbs) hx
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h1.trans h2

/-- Translating a centred cube by `-a` lands in a cube enlarged by `max_d |a d|`, and conversely
the cube is contained in the translate of the enlarged cube. -/
theorem cube_image_sub_subset (a : Site) (m : ℕ) :
    (cube m).image (· - a) ⊆ cube (m + Finset.univ.sup fun d ↦ (a d).natAbs) ∧
      cube m ⊆ (cube (m + Finset.univ.sup fun d ↦ (a d).natAbs)).image (· - a) := by
  have hk : ∀ d, |a d| ≤ ((Finset.univ.sup fun d ↦ (a d).natAbs : ℕ) : ℤ) := fun d ↦ by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Finset.le_sup (f := fun d ↦ (a d).natAbs) (Finset.mem_univ d)
  constructor
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rw [mem_cube_iff_abs_le] at hx ⊢
    intro d
    have := abs_sub (x d) (a d)
    push_cast
    simp only [Pi.sub_apply]
    linarith [hx d, hk d]
  · intro y hy
    refine Finset.mem_image.2 ⟨y + a, ?_, add_sub_cancel_right y a⟩
    rw [mem_cube_iff_abs_le] at hy ⊢
    intro d
    have := abs_add_le (y d) (a d)
    push_cast
    simp only [Pi.add_apply]
    linarith [hy d, hk d]

/-- For `β ≥ 0` the correlations along the cubes converge (monotone and bounded), so `gibbsInf`
is a genuine limit. -/
theorem tendsto_gibbs_cube (β : ℝ) (hβ : 0 ≤ β) (A : Finset Site) :
    Tendsto (fun n : ℕ ↦ gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ ∏ x ∈ A, spin S x)) atTop
      (𝓝 (gibbsInf β (fun S ↦ ∏ x ∈ A, spin S x))) := by
  obtain ⟨n₀, hA⟩ := exists_subset_cube A
  set g : ℕ → ℝ := fun n ↦ gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ ∏ x ∈ A, spin S x) with hg
  have hmono : Monotone fun m ↦ g (m + n₀) := monotone_nat_of_le_succ fun m ↦
    gibbs_mono_region β hβ (cube_subset_cube (by omega)) A
      (hA.trans (cube_subset_cube (by omega)))
  have hbdd : ∀ n, |g n| ≤ 1 := fun n ↦ by
    simp only [hg]
    rw [gibbs_eq_graphGibbs]
    exact abs_graphGibbs_prod_spin_le_one _ _ _ A
  have hconv : Tendsto (fun m ↦ g (m + n₀)) atTop (𝓝 (⨆ m, g (m + n₀))) :=
    tendsto_atTop_ciSup hmono ⟨1, by
      rintro _ ⟨m, rfl⟩
      exact (le_abs_self _).trans (hbdd _)⟩
  have h' : Tendsto g atTop (𝓝 (⨆ m, g (m + n₀))) := (tendsto_add_atTop_iff_nat n₀).1 hconv
  unfold gibbsInf
  rw [h'.limUnder_eq]
  exact h'

/-- Translation invariance of the infinite-volume free state. -/
theorem gibbsInf_image_add (β : ℝ) (hβ : 0 ≤ β) (A : Finset Site) (a : Site) :
    gibbsInf β (fun S ↦ ∏ x ∈ A.image (· + a), spin S x) =
      gibbsInf β (fun S ↦ ∏ x ∈ A, spin S x) := by
  obtain ⟨n₀, hA⟩ := exists_subset_cube A
  set k : ℕ := Finset.univ.sup fun d ↦ (a d).natAbs
  set g : ℕ → ℝ := fun n ↦ gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ ∏ x ∈ A, spin S x)
  set g' : ℕ → ℝ := fun n ↦
    gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ ∏ x ∈ A.image (· + a), spin S x) with hg'
  have hlim : Tendsto g atTop (𝓝 (gibbsInf β (fun S ↦ ∏ x ∈ A, spin S x))) :=
    tendsto_gibbs_cube β hβ A
  have hlim' : Tendsto g' atTop
      (𝓝 (gibbsInf β (fun S ↦ ∏ x ∈ A.image (· + a), spin S x))) :=
    tendsto_gibbs_cube β hβ (A.image (· + a))
  -- `g' (m + k)` is the correlation of `σ_A` on the translate of `cube (m + k)` by `-a`
  have hshift : ∀ m, g' (m + k) =
      gibbs ((cube (m + k)).image (· - a)) (fun _ ↦ β) 0 (fun S ↦ ∏ x ∈ A, spin S x) := by
    intro m
    have himg : ((cube (m + k)).image (· - a)).image (· + a) = cube (m + k) := by
      rw [Finset.image_image]
      convert Finset.image_id (s := cube (m + k))
      funext x
      simp
    rw [hg', ← gibbs_image_add _ β A a, himg]
  have hlow : ∀ᶠ m in atTop, g m ≤ g' (m + k) := by
    filter_upwards [eventually_ge_atTop n₀] with m hm
    rw [hshift]
    exact gibbs_mono_region β hβ (cube_image_sub_subset a m).2 A
      (hA.trans (cube_subset_cube hm))
  have hup : ∀ᶠ m in atTop, g' (m + k) ≤ g (m + k + k) := by
    filter_upwards [eventually_ge_atTop n₀] with m hm
    rw [hshift]
    exact gibbs_mono_region β hβ (cube_image_sub_subset a (m + k)).1 A
      ((hA.trans (cube_subset_cube hm)).trans (cube_image_sub_subset a m).2)
  have hsq : Tendsto (fun m ↦ g' (m + k)) atTop
      (𝓝 (gibbsInf β (fun S ↦ ∏ x ∈ A, spin S x))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim
      (hlim.comp (tendsto_add_atTop_nat (k + k)) |>.congr fun m ↦ by simp [add_assoc])
      hlow hup
  exact tendsto_nhds_unique hlim' ((tendsto_add_atTop_iff_nat k).1 hsq)

end Ising3D
