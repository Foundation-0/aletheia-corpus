import Ising.Shared.Lattice.Graphs.EulerCircuit
import Ising.Shared.Lattice.Graphs.ClosedWalkBound
import Ising.Shared.Lattice.Clusters.PolymerRecursion

/-!
# The polymer bound on the anisotropic polydisc
-/

namespace Ising3D

/-- An even bond set has at least as many bonds as sites. -/
theorem card_sitesOf_le_card {γ : Finset Bond} (hγ : IsEvenSet γ) :
    (sitesOf γ).card ≤ γ.card := by
  have key := sum_endpoints_eq_sum_bondDegree (M := ℕ) γ (fun _ ↦ 1)
  simp only [smul_eq_mul, mul_one, Finset.sum_const] at key
  have h2 : ∀ x ∈ sitesOf γ, 2 ≤ bondDegree γ x := by
    intro x hx
    obtain ⟨b, hb, h⟩ := (mem_sitesOf_iff γ x).1 hx
    have hpos : 0 < bondDegree γ x := Finset.card_pos.2 ⟨b, Finset.mem_filter.2 ⟨hb, h⟩⟩
    obtain ⟨k, hk⟩ := hγ x
    omega
  have h3 : (sitesOf γ).card • 2 ≤ ∑ x ∈ sitesOf γ, bondDegree γ x :=
    Finset.card_nsmul_le_sum (sitesOf γ) (bondDegree γ) 2 h2
  rw [smul_eq_mul] at h3
  omega

/-- The directions of the bonds traversed by a walk are the axes of its steps. -/
theorem map_snd_walkBonds (y : Site) (l : List (Fin 3 × Bool)) :
    (walkBonds y l).map Prod.snd = l.map Prod.fst := by
  induction l generalizing y with
  | nil => rfl
  | cons s l ih =>
    rw [walkBonds, List.map_cons, List.map_cons, ih]
    congr 1
    unfold stepBond
    split_ifs <;> rfl

/-- **The polymer bound.** For weights with `|v_{σ 0}| ≤ 0.67`, `|v_{σ 1}| ≤ 0.0252` and
`|v_{σ 2}| ≤ 0.0135`, Dobrushin's criterion holds with `α = 1/10`. -/
theorem polymer_bound (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → ℂ) (h₀ : ‖v (σ 0)‖ ≤ 67 / 100)
    (h₁ : ‖v (σ 1)‖ ≤ 63 / 2500) (h₂ : ‖v (σ 2)‖ ≤ 27 / 2000) (Λ : Finset Site) (x : Site) :
    ∑ γ ∈ polymersAt Λ x,
        ‖bondWeight v γ‖ * Real.exp (1 / 10 * (((sitesOf γ).card : ℝ) - 1)) ≤
      1 - Real.exp (-(1 / 10)) := by
  -- numerical bounds on `e = exp (1 / 10)`
  have he_lo : 1105 / 1000 ≤ Real.exp (1 / 10) := by
    have := Real.quadratic_le_exp_of_nonneg (x := 1 / 10) (by norm_num)
    norm_num at this ⊢
    linarith
  have he_hi : Real.exp (1 / 10) ≤ 11059 / 10000 := by
    have := Real.exp_bound' (x := 1 / 10) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  -- majorising real weights
  obtain ⟨B, hB0, hB1, hB2⟩ : ∃ B : Fin 3 → ℝ,
      B (σ 0) = 741 / 1000 ∧ B (σ 1) = 279 / 10000 ∧ B (σ 2) = 15 / 1000 :=
    ⟨fun d ↦ ![741 / 1000, 279 / 10000, 15 / 1000] (σ.symm d), by simp, by simp, by simp⟩
  have hB : ∀ d, 0 ≤ B d ∧ ‖v d‖ * Real.exp (1 / 10) ≤ B d := by
    intro d
    obtain ⟨i, rfl⟩ := σ.surjective d
    have hn := norm_nonneg (v (σ i))
    fin_cases i
    · change 0 ≤ B (σ 0) ∧ ‖v (σ 0)‖ * Real.exp (1 / 10) ≤ B (σ 0)
      rw [hB0]
      exact ⟨by norm_num, by nlinarith⟩
    · change 0 ≤ B (σ 1) ∧ ‖v (σ 1)‖ * Real.exp (1 / 10) ≤ B (σ 1)
      rw [hB1]
      exact ⟨by norm_num, by nlinarith⟩
    · change 0 ≤ B (σ 2) ∧ ‖v (σ 2)‖ * Real.exp (1 / 10) ≤ B (σ 2)
      rw [hB2]
      exact ⟨by norm_num, by nlinarith⟩
  -- an Eulerian circuit for each polymer
  have hex : ∀ γ ∈ polymersAt Λ x, ∃ l : List (Fin 3 × Bool), (walkBonds x l).Nodup ∧
      (walkBonds x l).toFinset = γ ∧ (l.map stepVec).sum = 0 := fun γ hγ ↦ by
    obtain ⟨⟨-, hev⟩, hx, hconn⟩ := mem_polymersAt_iff.1 hγ
    exact exists_euler_circuit γ x hev hx hconn
  choose! c hnd hcov hcl using hex
  -- each polymer is dominated by its circuit
  have hstep : ∀ γ ∈ polymersAt Λ x,
      ‖bondWeight v γ‖ * Real.exp (1 / 10 * (((sitesOf γ).card : ℝ) - 1)) ≤
        Real.exp (-(1 / 10)) * ((c γ).map fun s ↦ B s.1).prod := by
    intro γ hγ
    obtain ⟨⟨-, hev⟩, -, -⟩ := mem_polymersAt_iff.1 hγ
    have hprod : ((c γ).map fun s ↦ B s.1).prod = ∏ b ∈ γ, B b.2 := by
      conv_rhs => rw [← hcov γ hγ]
      rw [List.prod_toFinset _ (hnd γ hγ)]
      have := congrArg (List.map B) (map_snd_walkBonds x (c γ))
      simp only [List.map_map] at this
      exact congrArg List.prod this.symm
    have hexp : Real.exp (1 / 10 * (((sitesOf γ).card : ℝ) - 1)) =
        Real.exp (-(1 / 10)) * Real.exp (1 / 10) ^ (sitesOf γ).card := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      ring_nf
    have h1 : (∏ b ∈ γ, ‖v b.2‖) * Real.exp (1 / 10) ^ γ.card ≤ ∏ b ∈ γ, B b.2 := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun b _ ↦ by positivity) (fun b _ ↦ (hB b.2).2)
    have h2 : Real.exp (1 / 10) ^ (sitesOf γ).card ≤ Real.exp (1 / 10) ^ γ.card :=
      pow_le_pow_right₀ (by linarith) (card_sitesOf_le_card hev)
    have h3 : 0 ≤ ∏ b ∈ γ, ‖v b.2‖ := Finset.prod_nonneg fun b _ ↦ norm_nonneg _
    have h4 : 0 < Real.exp (-(1 / 10)) := Real.exp_pos _
    rw [hprod, hexp, bondWeight, norm_prod]
    calc (∏ b ∈ γ, ‖v b.2‖) * (Real.exp (-(1 / 10)) * Real.exp (1 / 10) ^ (sitesOf γ).card)
        = Real.exp (-(1 / 10)) * ((∏ b ∈ γ, ‖v b.2‖) * Real.exp (1 / 10) ^ (sitesOf γ).card) := by
          ring
      _ ≤ Real.exp (-(1 / 10)) * ((∏ b ∈ γ, ‖v b.2‖) * Real.exp (1 / 10) ^ γ.card) := by
          gcongr
      _ ≤ Real.exp (-(1 / 10)) * ∏ b ∈ γ, B b.2 := by
          gcongr
  -- the circuits form a family of closed walks without reversals
  have hinj : Set.InjOn c (polymersAt Λ x) := fun γ hγ γ' hγ' h ↦ by
    rw [← hcov γ hγ, ← hcov γ' hγ', h]
  have hρ : walkRho σ B < 1 := by
    rw [walkRho, hB0, hB1, hB2]
    norm_num
  have hW : ∑ l ∈ (polymersAt Λ x).image c, (l.map fun s ↦ B s.1).prod ≤ walkBound σ B := by
    refine sum_closed_walk_weight_le σ B (fun d ↦ (hB d).1) (by rw [hB0]; norm_num)
      (by rw [hB1, hB2]; norm_num) hρ _ ?_ ?_ ?_
    · intro l hl hnil
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hl
      have hx := mem_sitesOf_of_mem_polymersAt hγ
      rw [← hcov γ hγ, hnil] at hx
      simp [walkBonds, sitesOf] at hx
    · intro l hl
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hl
      exact hcl γ hγ
    · intro l hl
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hl
      exact isChain_of_nodup_walkBonds x _ (hnd γ hγ)
  have hWnum : walkBound σ B ≤ 105 / 1000 := by
    rw [walkBound, walkRho, hB0, hB1, hB2]
    norm_num
  have hmul : Real.exp (-(1 / 10)) * Real.exp (1 / 10) = 1 := by
    rw [← Real.exp_add]
    simp
  have h4 : 0 < Real.exp (-(1 / 10)) := Real.exp_pos _
  calc ∑ γ ∈ polymersAt Λ x,
        ‖bondWeight v γ‖ * Real.exp (1 / 10 * (((sitesOf γ).card : ℝ) - 1))
      ≤ ∑ γ ∈ polymersAt Λ x, Real.exp (-(1 / 10)) * ((c γ).map fun s ↦ B s.1).prod :=
        Finset.sum_le_sum hstep
    _ = Real.exp (-(1 / 10)) *
          ∑ l ∈ (polymersAt Λ x).image c, (l.map fun s ↦ B s.1).prod := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
    _ ≤ Real.exp (-(1 / 10)) * walkBound σ B := mul_le_mul_of_nonneg_left hW h4.le
    _ ≤ 1 - Real.exp (-(1 / 10)) := by
        have := mul_le_mul_of_nonneg_left (show walkBound σ B + 1 ≤ Real.exp (1 / 10) by linarith)
          h4.le
        linarith

end Ising3D
