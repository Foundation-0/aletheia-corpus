import Ising.Shared.Criticality.Susceptibility.Definitions
import Ising.Shared.Criticality.Susceptibility.FinBound
import Ising.Shared.Pressure.Convergence.PressureBetaDeriv
import Ising.Shared.Lattice.Graphs.TwoPointMonotone

/-!
# The thermodynamic limit of the finite-volume susceptibility

For `β ≥ 0`, the finite-volume susceptibility per site of a box,
`suscFinReal (box L) β = |Λ|⁻¹ Σ_{x, y ∈ Λ} ⟨σ_x σ_y⟩_Λ`, is compared with the infinite-volume
susceptibility `χ(β) = Σ_x ⟨σ_0 σ_x⟩_β` by Griffiths' inequalities:

* `suscFinReal_le_susceptibility`: `suscFinReal Λ β ≤ χ(β)` when the two-point function is
  summable (`⟨σ_x σ_y⟩_Λ ≤ ⟨σ_0 σ_{y - x}⟩_β`);
* `suscCube_mul_frac_le`: a site `x` at distance more than `n` from the boundary of a box
  contributes at least `suscCube n β = Σ_{u ∈ cube n} ⟨σ_0 σ_u⟩_{cube n}`.

Consequences:

* `summable_twoPoint_of_suscFinReal_le`: if the finite-volume susceptibilities of a sequence of
  boxes exhausting the lattice are (frequently) bounded by `M`, then the two-point function is
  summable and `χ(β) ≤ M`;
* `tendsto_suscFinReal`: if the two-point function is summable, the finite-volume
  susceptibilities converge to `χ(β)` along boxes with all sides tending to infinity.
-/

open Filter Topology

namespace Ising3D

/-! ### Pair observables as spin products -/

/-- The product of two spins is the spin product over the symmetric difference of the two
singletons (the pair if the sites are distinct, the empty set otherwise). -/
theorem suscPair_eq_prod (p q : Site) :
    (fun S : Finset Site ↦ spin S p * spin S q) =
      fun S ↦ ∏ y ∈ symmDiff ({p} : Finset Site) {q}, spin S y := by
  funext S
  rw [← prod_spin_mul_prod_spin]
  simp

/-- Translating the support of a pair observable. -/
theorem suscPair_image_add (p q a : Site) :
    (symmDiff ({p} : Finset Site) {q}).image (· + a) = symmDiff {p + a} {q + a} := by
  rw [Finset.image_symmDiff _ _ (add_left_injective a)]
  simp

/-- The support of a pair observable lies in any region containing the two sites. -/
theorem suscPair_subset {Λ : Finset Site} {p q : Site} (hp : p ∈ Λ) (hq : q ∈ Λ) :
    symmDiff ({p} : Finset Site) {q} ⊆ Λ := by
  intro y hy
  rw [Finset.mem_symmDiff] at hy
  rcases hy with ⟨h, -⟩ | ⟨h, -⟩
  · rw [Finset.mem_singleton] at h
    exact h ▸ hp
  · rw [Finset.mem_singleton] at h
    exact h ▸ hq

/-- Finite-volume ferromagnetic two-point correlations are nonnegative. -/
theorem suscGibbs_pair_nonneg {β : ℝ} (hβ : 0 ≤ β) {Λ : Finset Site} {x y : Site}
    (hx : x ∈ Λ) (hy : y ∈ Λ) :
    0 ≤ gibbs Λ (fun _ ↦ β) 0 (fun S ↦ spin S x * spin S y) := by
  rw [suscPair_eq_prod]
  exact gibbs_prod_spin_nonneg_of_subset hβ (suscPair_subset hx hy)

/-- **Upper bound (GKS and translation invariance).** A finite-volume two-point correlation is
at most the infinite-volume two-point function of the difference of the sites. -/
theorem suscGibbs_pair_le_twoPoint {β : ℝ} (hβ : 0 ≤ β) {Λ : Finset Site} {x y : Site}
    (hx : x ∈ Λ) (hy : y ∈ Λ) :
    gibbs Λ (fun _ ↦ β) 0 (fun S ↦ spin S x * spin S y) ≤ twoPoint β (y - x) := by
  obtain ⟨n, hn⟩ := exists_subset_cube Λ
  have himg : symmDiff ({x} : Finset Site) {y} =
      (symmDiff ({0} : Finset Site) {y - x}).image (· + x) := by
    rw [suscPair_image_add]
    simp
  unfold twoPoint
  rw [suscPair_eq_prod x y, suscPair_eq_prod 0 (y - x), ← gibbsInf_image_add β hβ _ x, ← himg]
  exact gibbs_le_gibbsInf_of_subset_cube hβ hn (suscPair_subset hx hy)

/-- **Lower bound (GKS and translation).** If the cube of radius `n` translated to `x` lies in
`Λ`, the correlation in `Λ` of `x` and `u + x` dominates the correlation in the cube of `0` and
`u`. -/
theorem suscGibbs_cube_le_pair {β : ℝ} (hβ : 0 ≤ β) {Λ : Finset Site} {n : ℕ} {x : Site}
    (hx : (cube n).image (· + x) ⊆ Λ) {u : Site} (hu : u ∈ cube n) :
    gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S u) ≤
      gibbs Λ (fun _ ↦ β) 0 (fun S ↦ spin S x * spin S (u + x)) := by
  have h0 : (0 : Site) ∈ cube n := mem_cube_iff_abs_le.2 fun d ↦ by simp
  have himg : symmDiff ({x} : Finset Site) {u + x} =
      (symmDiff ({0} : Finset Site) {u}).image (· + x) := by
    rw [suscPair_image_add]
    simp
  rw [suscPair_eq_prod 0 u, suscPair_eq_prod x (u + x), himg,
    ← gibbs_image_add (cube n) β _ x]
  exact gibbs_mono_region β hβ hx _ (Finset.image_subset_image (suscPair_subset h0 hu))

/-! ### The comparison with the infinite-volume susceptibility -/

/-- **Upper bound.** For `β ≥ 0` with summable two-point function, the finite-volume
susceptibility per site is at most the susceptibility. -/
theorem suscFinReal_le_susceptibility {β : ℝ} (hβ : 0 ≤ β) (hχ : Summable (twoPoint β))
    (Λ : Finset Site) : suscFinReal Λ β ≤ susceptibility β := by
  have hχ0 : 0 ≤ susceptibility β := tsum_nonneg (twoPoint_nonneg β hβ)
  unfold suscFinReal
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) hχ0 ?_
  calc ∑ x ∈ Λ, ∑ y ∈ Λ, gibbs Λ (fun _ ↦ β) 0 (fun S ↦ spin S x * spin S y)
      ≤ ∑ _x ∈ Λ, susceptibility β := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        calc ∑ y ∈ Λ, gibbs Λ (fun _ ↦ β) 0 (fun S ↦ spin S x * spin S y)
            ≤ ∑ y ∈ Λ, twoPoint β (y - x) :=
              Finset.sum_le_sum fun y hy ↦ suscGibbs_pair_le_twoPoint hβ hx hy
          _ = ∑ u ∈ Λ.image (· - x), twoPoint β u :=
              (Finset.sum_image fun a _ b _ h ↦ sub_left_injective h).symm
          _ ≤ susceptibility β :=
              hχ.sum_le_tsum _ fun u _ ↦ twoPoint_nonneg β hβ u
    _ = susceptibility β * Λ.card := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The cube susceptibility `Σ_{u ∈ cube n} ⟨σ_0 σ_u⟩_{cube n}` at the origin. -/
noncomputable def suscCube (n : ℕ) (β : ℝ) : ℝ :=
  ∑ u ∈ cube n, gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S u)

/-- A partial sum of cube correlations over a subset of the cube is at most the cube
susceptibility. -/
theorem suscCube_sum_le {β : ℝ} (hβ : 0 ≤ β) {F : Finset Site} {n : ℕ} (hF : F ⊆ cube n) :
    ∑ u ∈ F, gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S u) ≤ suscCube n β := by
  have h0 : (0 : Site) ∈ cube n := mem_cube_iff_abs_le.2 fun d ↦ by simp
  exact Finset.sum_le_sum_of_subset_of_nonneg hF fun u hu _ ↦ suscGibbs_pair_nonneg hβ h0 hu

/-- The partial sums of the cube correlations converge to the partial sums of the two-point
function. -/
theorem suscCube_tendsto_sum {β : ℝ} (hβ : 0 ≤ β) (F : Finset Site) :
    Tendsto (fun n : ℕ ↦ ∑ u ∈ F, gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S u))
      atTop (𝓝 (∑ u ∈ F, twoPoint β u)) :=
  tendsto_finsetSum F fun u _ ↦
    tendsto_twoPoint_of_sandwich β hβ u (fun n ↦ cube n) 0 (fun _ ↦ subset_rfl)
      (fun _ ↦ subset_rfl)

/-- **Lower bound, summed.** The double sum of the correlations of a box is at least the cube
susceptibility times the number `∏ i (L i - 2n)` of sites at distance more than `n` from the
boundary. -/
theorem suscCube_mul_card_le {β : ℝ} (hβ : 0 ≤ β) (L : Fin 3 → ℕ) (n : ℕ) :
    suscCube n β * ((∏ i, (L i - 2 * n) : ℕ) : ℝ) ≤
      ∑ x ∈ box L, ∑ y ∈ box L,
        gibbs (box L) (fun _ ↦ β) 0 (fun S ↦ spin S x * spin S y) := by
  set G : Finset Site := Fintype.piFinset fun i ↦ Finset.Ico (n : ℤ) (L i - n)
  have hcard : G.card = ∏ i, (L i - 2 * n) := by
    rw [Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Int.card_Ico]
    omega
  have h0 : (0 : Site) ∈ cube n := mem_cube_iff_abs_le.2 fun d ↦ by simp
  have hsub : G ⊆ box L := by
    intro x hx
    exact cube_image_add_subset_box hx (Finset.mem_image.2 ⟨0, h0, zero_add x⟩)
  calc suscCube n β * ((∏ i, (L i - 2 * n) : ℕ) : ℝ)
      = ∑ _x ∈ G, suscCube n β := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]
    _ ≤ ∑ x ∈ G, ∑ y ∈ box L,
          gibbs (box L) (fun _ ↦ β) 0 (fun S ↦ spin S x * spin S y) := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        have himg := cube_image_add_subset_box hx
        calc suscCube n β
            ≤ ∑ u ∈ cube n,
                gibbs (box L) (fun _ ↦ β) 0 (fun S ↦ spin S x * spin S (u + x)) :=
              Finset.sum_le_sum fun u hu ↦ suscGibbs_cube_le_pair hβ himg hu
          _ = ∑ y ∈ (cube n).image (· + x),
                gibbs (box L) (fun _ ↦ β) 0 (fun S ↦ spin S x * spin S y) := by
              rw [Finset.sum_image fun a _ b _ h ↦ add_right_cancel h]
          _ ≤ ∑ y ∈ box L, gibbs (box L) (fun _ ↦ β) 0 (fun S ↦ spin S x * spin S y) :=
              Finset.sum_le_sum_of_subset_of_nonneg himg fun y hy _ ↦
                suscGibbs_pair_nonneg hβ (hsub hx) hy
    _ ≤ ∑ x ∈ box L, ∑ y ∈ box L,
          gibbs (box L) (fun _ ↦ β) 0 (fun S ↦ spin S x * spin S y) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ ↦
          Finset.sum_nonneg fun y hy ↦ suscGibbs_pair_nonneg hβ hx hy

/-- **Lower bound.** The finite-volume susceptibility of a box is at least the cube
susceptibility times the fraction of sites at distance more than `n` from the boundary. -/
theorem suscCube_mul_frac_le {β : ℝ} (hβ : 0 ≤ β) (L : Fin 3 → ℕ) (n : ℕ) :
    suscCube n β * (((∏ i, (L i - 2 * n) : ℕ) : ℝ) / ((L 0 * L 1 * L 2 : ℕ) : ℝ)) ≤
      suscFinReal (box L) β := by
  rw [suscFinReal, card_box, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (suscCube_mul_card_le hβ L n) (Nat.cast_nonneg _)

/-- If the finite-volume susceptibilities of boxes exhausting the lattice are frequently at most
`M`, then every cube susceptibility is at most `M`. -/
theorem suscCube_le_of_frequently_le {β : ℝ} (hβ : 0 ≤ β) {M : ℝ} {B : ℕ → Fin 3 → ℕ}
    (hB : Tendsto B atTop atTop) (hM : ∃ᶠ N in atTop, suscFinReal (box (B N)) β ≤ M) (n : ℕ) :
    suscCube n β ≤ M := by
  have ht := ((tendsto_prod_sub_div_card_box (2 * n)).comp hB).const_mul (suscCube n β)
  rw [mul_one] at ht
  refine le_of_tendsto_of_frequently ht (hM.mono fun N hN ↦ ?_)
  exact (suscCube_mul_frac_le hβ (B N) n).trans hN

/-- **Bounded finite-volume susceptibilities force summability.** Let `β ≥ 0` and let `B N` be
boxes with all sides tending to infinity. If `suscFinReal (box (B N)) β ≤ M` frequently, then the
two-point function at `β` is summable and `χ(β) ≤ M`. -/
theorem summable_twoPoint_of_suscFinReal_le {β : ℝ} (hβ : 0 ≤ β) {M : ℝ} {B : ℕ → Fin 3 → ℕ}
    (hB : Tendsto B atTop atTop) (hM : ∃ᶠ N in atTop, suscFinReal (box (B N)) β ≤ M) :
    Summable (twoPoint β) ∧ susceptibility β ≤ M := by
  have hsum : ∀ F : Finset Site, ∑ u ∈ F, twoPoint β u ≤ M := by
    intro F
    obtain ⟨n₀, hn₀⟩ := exists_subset_cube F
    refine le_of_tendsto (suscCube_tendsto_sum hβ F) ?_
    filter_upwards [eventually_ge_atTop n₀] with n hn
    exact (suscCube_sum_le hβ (hn₀.trans (cube_subset_cube hn))).trans
      (suscCube_le_of_frequently_le hβ hB hM n)
  exact ⟨summable_of_sum_le (twoPoint_nonneg β hβ) hsum,
    Real.tsum_le_of_sum_le (twoPoint_nonneg β hβ) hsum⟩

/-- **Convergence of the finite-volume susceptibility.** For `β ≥ 0` with summable two-point
function, the finite-volume susceptibility per site of a box converges to the susceptibility as
all sides tend to infinity. -/
theorem tendsto_suscFinReal {β : ℝ} (hβ : 0 ≤ β) (hχ : Summable (twoPoint β)) :
    Tendsto (fun L : Fin 3 → ℕ ↦ suscFinReal (box L) β) atTop (𝓝 (susceptibility β)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ Eventually.of_forall fun L ↦ ?_⟩
  · obtain ⟨F, hF⟩ := (hχ.hasSum.eventually (lt_mem_nhds ha)).exists
    obtain ⟨n₀, hn₀⟩ := exists_subset_cube F
    obtain ⟨n, hn, hna⟩ := ((eventually_ge_atTop n₀).and
      ((suscCube_tendsto_sum hβ F).eventually (lt_mem_nhds hF))).exists
    have hcube : a < suscCube n β :=
      hna.trans_le (suscCube_sum_le hβ (hn₀.trans (cube_subset_cube hn)))
    have ht := (tendsto_prod_sub_div_card_box (2 * n)).const_mul (suscCube n β)
    rw [mul_one] at ht
    filter_upwards [(tendsto_order.1 ht).1 a hcube] with L hL
    exact hL.trans_le (suscCube_mul_frac_le hβ L n)
  · exact (suscFinReal_le_susceptibility hβ hχ (box L)).trans_lt ha

end Ising3D
