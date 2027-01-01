import Ising.Shared.Lattice.GibbsStates.GibbsInfLimit
import Ising.Shared.Consequences.Correlations.Switching

/-!
# The GKS comparison: statement C70 of `Challenge_full.lean`
-/

open Filter Topology

namespace Ising3D

/-- Passing a finite-volume bound `u n * P n ≤ C n` to the limit: if `u n → u₀`, `C n → C₀`,
eventually `u n ≥ 0`, and `P n ≥ 0`, then `u₀ * liminf P ≤ C₀`. -/
theorem mul_liminf_le_of_tendsto_of_le {u P C : ℕ → ℝ} {u₀ C₀ : ℝ}
    (hu : Tendsto u atTop (𝓝 u₀)) (hC : Tendsto C atTop (𝓝 C₀))
    (hu0 : ∀ᶠ n in atTop, 0 ≤ u n) (hP0 : ∀ n, 0 ≤ P n)
    (h : ∀ᶠ n in atTop, u n * P n ≤ C n) :
    u₀ * liminf P atTop ≤ C₀ := by
  have key : ∀ b < liminf P atTop, u₀ * b ≤ C₀ := by
    intro b hb
    have hev : ∀ᶠ n in atTop, b < P n :=
      eventually_lt_of_lt_liminf hb (isBoundedUnder_of ⟨0, hP0⟩)
    refine le_of_tendsto_of_tendsto (hu.mul_const b) hC ?_
    filter_upwards [hev, hu0, h] with n hn hun hn'
    exact (mul_le_mul_of_nonneg_left hn.le hun).trans hn'
  have ht : Tendsto (fun b ↦ u₀ * b) (𝓝[<] (liminf P atTop)) (𝓝 (u₀ * liminf P atTop)) :=
    ((continuous_const.mul continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto ht (eventually_nhdsWithin_of_forall fun b hb ↦ key b hb)

/-- A product of two spins at distinct sites is the spin product over the pair. -/
theorem spin_pair_eq_prod {p q : Site} (hpq : p ≠ q) :
    (fun S : Finset Site ↦ spin S p * spin S q) =
      fun S ↦ ∏ y ∈ ({p, q} : Finset Site), spin S y := by
  funext S
  rw [Finset.prod_pair hpq]

/-- **C70** (GKS comparison): `C(x) ≥ G(x)² · p(x)` when the four ends are distinct
(`x ≠ 0, ±e`). -/
theorem bondCov_ge_twoPoint_sq_mul_avoidanceProb (β : ℝ) (hβ : 0 ≤ β) (x : Site)
    (hx₀ : x ≠ 0) (hx₁ : x ≠ unitVec 0) (hx₂ : x ≠ -unitVec 0) :
    twoPoint β x ^ 2 * avoidanceProb β x ≤ bondCov β x := by
  have he : unitVec 0 ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [unitVec] at this
  set e : Site := unitVec 0 with he_def
  have h0e : (0 : Site) ≠ e := he.symm
  have h0x : (0 : Site) ≠ x := hx₀.symm
  have h0xe : (0 : Site) ≠ x + e := by
    intro h
    exact hx₂ (eq_neg_of_add_eq_zero_left h.symm)
  have hex : e ≠ x := hx₁.symm
  have hexe : e ≠ x + e := by
    intro h
    apply hx₀
    simpa using h.symm
  have hxxe : x ≠ x + e := by
    intro h
    apply he
    simpa using h.symm
  have hnd : [0, e, x, x + e].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
      not_or]
    exact ⟨⟨h0e, h0x, h0xe⟩, ⟨hex, hexe⟩, hxxe, not_false, trivial⟩
  set A : Finset Site := {0, e, x, x + e} with hA_def
  have o4 : (fun S : Finset Site ↦ spin S 0 * spin S e * (spin S x * spin S (x + e))) =
      fun S ↦ ∏ y ∈ A, spin S y := by
    funext S
    rw [hA_def, Finset.prod_insert (by simp [h0e, h0x, h0xe]),
      Finset.prod_insert (by simp [hex, hexe]), Finset.prod_pair hxxe]
    ring
  obtain ⟨n₀, hA⟩ := exists_subset_cube A
  set C : ℕ → ℝ := fun n ↦
    gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S e * (spin S x * spin S (x + e))) -
      gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S e) *
        gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S x * spin S (x + e)) with hC_def
  set u : ℕ → ℝ := fun n ↦
    gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S x) *
      gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S e * spin S (x + e)) with hu_def
  set P : ℕ → ℝ := fun n ↦ doubleCurrentProb (latticeEdges (cube n)) (fun _ ↦ β)
    {0, x} {e, x + e} (fun G ↦ ¬ G.Reachable 0 e) with hP_def
  have hJ : ∀ n, ∀ b ∈ latticeEdges (cube n), 0 ≤ (fun _ ↦ β : Sym2 Site → ℝ) b :=
    fun _ _ _ ↦ hβ
  have hP0 : ∀ n, 0 ≤ P n := fun n ↦ (doubleCurrentProb_mem_Icc _ _ (hJ n) _ _ _).1
  have hsub : ∀ n, n₀ ≤ n → ∀ y ∈ A, y ∈ cube n := fun n hn y hy ↦
    cube_subset_cube hn (hA hy)
  have hpair : ∀ n, n₀ ≤ n → ∀ p q : Site, p ≠ q → p ∈ A → q ∈ A →
      0 ≤ gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S p * spin S q) := by
    intro n hn p q hpq hp hq
    rw [spin_pair_eq_prod hpq, gibbs_eq_graphGibbs]
    refine graphGibbs_prod_spin_nonneg _ _ _ (latticeEdges_valid _) (hJ n) _ ?_
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hsub n hn _ hp
    · rw [Finset.mem_singleton.1 hy]
      exact hsub n hn _ hq
  have hu0 : ∀ᶠ n in atTop, 0 ≤ u n := by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    exact mul_nonneg (hpair n hn 0 x h0x (by simp [hA_def]) (by simp [hA_def]))
      (hpair n hn e (x + e) hexe (by simp [hA_def]) (by simp [hA_def]))
  have hfin : ∀ᶠ n in atTop, u n * P n ≤ C n := by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have hab : s(0, e) ∈ latticeEdges (cube n) := by
      refine Finset.mem_image.2 ⟨((0 : Site), (0 : Fin 3)), ?_, by simp [he_def]⟩
      rw [mem_bonds_iff]
      exact ⟨hsub n hn 0 (by simp [hA_def]), by simpa [he_def] using hsub n hn e (by simp [hA_def])⟩
    have hcd : s(x, x + e) ∈ latticeEdges (cube n) := by
      refine Finset.mem_image.2 ⟨(x, (0 : Fin 3)), ?_, rfl⟩
      rw [mem_bonds_iff]
      exact ⟨hsub n hn x (by simp [hA_def]), hsub n hn (x + e) (by simp [hA_def])⟩
    have key := switching_identity_II (cube n) (latticeEdges (cube n)) (fun _ ↦ β)
      (latticeEdges_valid _) (hJ n) 0 e x (x + e) hab hcd hnd
    simp only [← gibbs_eq_graphGibbs] at key
    have h2 : 0 ≤ gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S (x + e)) *
        gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S e * spin S x) *
        doubleCurrentProb (latticeEdges (cube n)) (fun _ ↦ β) {0, x + e} {e, x}
          (fun G ↦ ¬ G.Reachable 0 e) :=
      mul_nonneg (mul_nonneg (hpair n hn _ _ h0xe (by simp [hA_def]) (by simp [hA_def]))
        (hpair n hn _ _ hex (by simp [hA_def]) (by simp [hA_def])))
        (doubleCurrentProb_mem_Icc _ _ (hJ n) _ _ _).1
    simp only [hC_def, hu_def, hP_def]
    linarith
  have hC : Tendsto C atTop (𝓝 (bondCov β x)) := by
    have t4 := tendsto_gibbs_cube β hβ A
    have t0e := tendsto_gibbs_cube β hβ {0, e}
    have txxe := tendsto_gibbs_cube β hβ {x, x + e}
    rw [← o4] at t4
    rw [← spin_pair_eq_prod h0e] at t0e
    rw [← spin_pair_eq_prod hxxe] at txxe
    exact t4.sub (t0e.mul txxe)
  have hu : Tendsto u atTop (𝓝 (twoPoint β x ^ 2)) := by
    have t0x := tendsto_gibbs_cube β hβ {0, x}
    have texe := tendsto_gibbs_cube β hβ {e, x + e}
    have himg : ({0, x} : Finset Site).image (· + e) = {e, x + e} := by
      simp [Finset.image_insert, Finset.image_singleton]
    have hG : gibbsInf β (fun S ↦ ∏ y ∈ ({e, x + e} : Finset Site), spin S y) =
        twoPoint β x := by
      rw [← himg, gibbsInf_image_add β hβ, twoPoint, spin_pair_eq_prod h0x]
    rw [hG, ← spin_pair_eq_prod hexe] at texe
    rw [← spin_pair_eq_prod h0x] at t0x
    rw [sq]
    exact t0x.mul texe
  exact mul_liminf_le_of_tendsto_of_le hu hC hu0 hP0 hfin

end Ising3D
