import Ising.Shared.Criticality.InfraredBounds.Torus
import Ising.Shared.Criticality.InfraredBounds.Phi

/-!
# Infrared bound, stage IR-I: the zero mode (susceptibility of the torus)

`infra_chi_le`: if `φ_β(cube n₀) < 1`, the susceptibility `Σ_z ⟨σ_y σ_z⟩` of the torus
`(ℤ/L)³` is at most `|cube n₀| / (1 - φ_β(cube n₀))`, uniformly in `L ≥ 2 n₀ + 3`.

Ingredients: Lieb's inequality `bubble_lieb` on the torus with `S` the image of `cube n₀`;
`infraInduced_image_cube` (the torus bonds inside `S` are the images of the lattice bonds of
the cube); `infra_graphGibbs_induced_eq` (the Gibbs state of the induced graph is the free state
of the cube); `infra_card_outer_le` (outer neighbours); translation invariance
(`infra_chi_translate`).
-/

namespace Ising3D

noncomputable section

/-- The two-point function of the torus is nonnegative. -/
theorem infraGibbs_pair_nonneg (L : ℕ) [NeZero L] (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β)
    (a b : InfraSite L) : 0 ≤ infraGibbs L β (fun S ↦ spin S a * spin S b) :=
  bubble_graphGibbs_pair_nonneg Finset.univ (infraEdges L) _ (infraEdges_valid L hL)
    (fun _ _ ↦ hβ) (Finset.mem_univ a) (Finset.mem_univ b)

/-- The two-point function of the torus is at most one. -/
theorem infraGibbs_pair_le_one (L : ℕ) [NeZero L] (β : ℝ) (a b : InfraSite L) :
    infraGibbs L β (fun S ↦ spin S a * spin S b) ≤ 1 :=
  (le_abs_self _).trans (bubble_abs_graphGibbs_pair_le_one _ _ _ a b)

/-- The susceptibility of the torus does not depend on the base point. -/
theorem infra_chi_translate (L : ℕ) [NeZero L] (β : ℝ) (y : InfraSite L) :
    ∑ z, infraGibbs L β (fun S ↦ spin S y * spin S z) =
      ∑ z, infraGibbs L β (fun S ↦ spin S 0 * spin S z) := by
  rw [← Equiv.sum_comp (Equiv.addRight y)
    fun z ↦ infraGibbs L β (fun S ↦ spin S y * spin S z)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have h := infraGibbs_translate L β y 0 z
  rw [zero_add] at h
  simp only [Equiv.coe_addRight]
  exact h

/-- **The induced torus graph on an embedded cube.** For `2 n₀ + 3 ≤ L`, the bonds of the
torus `(ℤ/L)³` with both ends in the image of `cube n₀` are the images of the lattice bonds of
`cube n₀` (no bond wraps around). -/
theorem infraInduced_image_cube (L : ℕ) [NeZero L] (n₀ : ℕ) (hL : 2 * n₀ + 3 ≤ L) :
    bubbleInduced (infraEdges L) ((cube n₀).image (infraEmbed L)) =
      (latticeEdges (cube n₀)).image (Sym2.map (infraEmbed L)) := by
  have hinj : Set.InjOn (infraEmbed L) (cube (n₀ + 1) : Set Site) := infraEmbed_injOn (by omega)
  ext e
  rw [mem_bubbleInduced]
  constructor
  · rintro ⟨he, hv⟩
    obtain ⟨⟨x, i⟩, -, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨a, ha, hax⟩ := Finset.mem_image.1 (hv x (Sym2.mem_mk_left _ _))
    obtain ⟨b, hb, hbx⟩ := Finset.mem_image.1 (hv _ (Sym2.mem_mk_right _ _))
    simp only at hax hbx
    have hab : a + unitVec i = b := by
      refine hinj (bubbleNbrs_subset_cube ha (mem_bubbleNbrs.2 ⟨i, Or.inl rfl⟩))
        (cube_subset_cube (Nat.le_succ n₀) hb) ?_
      rw [infraEmbed_add, infraEmbed_unitVec, hax, hbx]
    refine Finset.mem_image.2 ⟨s(a, a + unitVec i),
      Finset.mem_image.2 ⟨(a, i), mem_bonds_iff.2 ⟨ha, hab ▸ hb⟩, rfl⟩, ?_⟩
    rw [Sym2.map_mk, infraEmbed_add, infraEmbed_unitVec, hax]
  · intro he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 he'
    rw [mem_bonds_iff] at hp
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [Sym2.map_mk, infraEmbed_add, infraEmbed_unitVec]
      exact infraEdges_mk_add_mem L _ _
    · rw [Sym2.map_mk] at hv
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact Finset.mem_image_of_mem _ hp.1
      · exact Finset.mem_image_of_mem _ hp.2

/-- **The Gibbs state of the induced graph is the free state of the cube.** -/
theorem infra_graphGibbs_induced_eq (L : ℕ) [NeZero L] (n₀ : ℕ) (hL : 2 * n₀ + 3 ≤ L) (β : ℝ)
    {u : Site} (hu : u ∈ cube n₀) :
    graphGibbs ((cube n₀).image (infraEmbed L))
        (bubbleInduced (infraEdges L) ((cube n₀).image (infraEmbed L))) (fun _ ↦ β)
        (fun T ↦ spin T 0 * spin T (infraEmbed L u)) =
      gibbs (cube n₀) (fun _ ↦ β) 0 (fun T ↦ spin T 0 * spin T u) := by
  have hinj : Set.InjOn (infraEmbed L) (cube n₀ : Set Site) := infraEmbed_injOn (by omega)
  rw [infraInduced_image_cube L n₀ hL, infra_graphGibbs_image_of_injOn (infraEmbed L) (cube n₀)
    hinj (latticeEdges (cube n₀)) (fun e he ↦ (latticeEdges_valid (cube n₀) e he).2) β,
    gibbs_eq_graphGibbs]
  refine infra_graphGibbs_congr _ _ _ fun S hS ↦ ?_
  rw [← infraEmbed_zero L, infra_spin_image_of_injOn hinj hS (infra_zero_mem_cube n₀),
    infra_spin_image_of_injOn hinj hS hu]

/-- A site of the embedded cube has at most as many torus neighbours outside the embedded cube
as its preimage has lattice neighbours outside the cube. -/
theorem infra_card_outer_le (L : ℕ) [NeZero L] (n₀ : ℕ) (u : Site) :
    ((Finset.univ \ (cube n₀).image (infraEmbed L)).filter
        fun v ↦ s(infraEmbed L u, v) ∈ infraEdges L).card ≤ (bubbleNbrs u \ cube n₀).card := by
  refine (Finset.card_le_card ?_).trans
    (Finset.card_image_le (s := bubbleNbrs u \ cube n₀) (f := infraEmbed L))
  intro v hv
  rw [Finset.mem_filter, Finset.mem_sdiff] at hv
  obtain ⟨⟨-, hvS⟩, hvE⟩ := hv
  obtain ⟨i, h | h⟩ := infraEdges_mk_mem_iff.1 hvE
  · refine Finset.mem_image.2 ⟨u + unitVec i, Finset.mem_sdiff.2
      ⟨mem_bubbleNbrs.2 ⟨i, Or.inl rfl⟩, fun hc ↦ hvS ?_⟩, ?_⟩
    · rw [h, ← infraEmbed_unitVec, ← infraEmbed_add]
      exact Finset.mem_image_of_mem _ hc
    · rw [h, infraEmbed_add, infraEmbed_unitVec]
  · have hv' : v = infraEmbed L (u - unitVec i) := by
      rw [infraEmbed_sub, infraEmbed_unitVec, h]
      abel
    refine Finset.mem_image.2 ⟨u - unitVec i, Finset.mem_sdiff.2
      ⟨mem_bubbleNbrs.2 ⟨i, Or.inr rfl⟩, fun hc ↦ hvS ?_⟩, hv'.symm⟩
    rw [hv']
    exact Finset.mem_image_of_mem _ hc

/-- **The zero mode** (IR-I). If `φ = bubblePhi β (cube n₀) < 1` and `L ≥ 2 n₀ + 3`, then for
every site `y` of the torus `(ℤ/L)³`,
`Σ_z ⟨σ_y σ_z⟩ ≤ |cube n₀| / (1 - φ)`.

Proof: by translation invariance take `y = 0`. Lieb's inequality `bubble_lieb` on the torus
with `S` the image of `cube n₀` gives, for `z ∉ S`,
`⟨σ_0 σ_z⟩ ≤ β Σ_{u ∈ S} Σ_{v ∉ S, v ∼ u} ⟨σ_0 σ_u⟩_S ⟨σ_v σ_z⟩`; the induced graph on `S` is
the image of the lattice graph of `cube n₀` (`L ≥ 2 n₀ + 3`), so `⟨σ_0 σ_u⟩_S` is the free
correlation of the cube, and every `u` has at most as many outer torus neighbours as lattice
neighbours outside the cube. Summing over `z ∉ S` and using translation invariance,
`χ ≤ |S| + φ χ`. -/
theorem infra_chi_le (n₀ : ℕ) {β : ℝ} (hβ : 0 ≤ β) (hφ : bubblePhi β (cube n₀) < 1) (L : ℕ)
    [NeZero L] (hL : 2 * n₀ + 3 ≤ L) (y : InfraSite L) :
    ∑ z, infraGibbs L β (fun S ↦ spin S y * spin S z) ≤
      ((cube n₀).card : ℝ) / (1 - bubblePhi β (cube n₀)) := by
  have hL2 : 2 ≤ L := by omega
  have hinj : Set.InjOn (infraEmbed L) (cube n₀ : Set Site) := infraEmbed_injOn (by omega)
  rw [infra_chi_translate]
  set C : InfraSite L → InfraSite L → ℝ :=
    fun a b ↦ infraGibbs L β (fun T ↦ spin T a * spin T b) with hC
  set S : Finset (InfraSite L) := (cube n₀).image (infraEmbed L) with hS
  set G : InfraSite L → ℝ := fun u ↦ graphGibbs S (bubbleInduced (infraEdges L) S) (fun _ ↦ β)
    (fun T ↦ spin T 0 * spin T u) with hG
  set nb : InfraSite L → Finset (InfraSite L) :=
    fun u ↦ (Finset.univ \ S).filter fun v ↦ s(u, v) ∈ infraEdges L with hnb
  set χ : ℝ := ∑ z, C 0 z with hχ
  have hC0 : ∀ a b, 0 ≤ C a b := fun a b ↦ infraGibbs_pair_nonneg L hL2 hβ a b
  have hχ0 : 0 ≤ χ := Finset.sum_nonneg fun z _ ↦ hC0 0 z
  have h0S : (0 : InfraSite L) ∈ S := by
    rw [← infraEmbed_zero L]
    exact Finset.mem_image_of_mem _ (infra_zero_mem_cube n₀)
  have hγ : ∀ u ∈ cube n₀, G (infraEmbed L u) =
      gibbs (cube n₀) (fun _ ↦ β) 0 (fun T ↦ spin T 0 * spin T u) :=
    fun u hu ↦ infra_graphGibbs_induced_eq L n₀ hL β hu
  have hγ0 : ∀ u ∈ cube n₀, 0 ≤ gibbs (cube n₀) (fun _ ↦ β) 0 (fun T ↦ spin T 0 * spin T u) :=
    fun u hu ↦ bubble_gibbs_pair_nonneg β hβ (infra_zero_mem_cube n₀) hu
  have hG0 : ∀ u ∈ S, 0 ≤ G u := by
    intro u hu
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 hu
    rw [hγ u' hu']
    exact hγ0 u' hu'
  -- Lieb's inequality on the torus
  have hlieb : ∀ z ∈ Finset.univ \ S, C 0 z ≤ β * ∑ u ∈ S, ∑ v ∈ nb u, G u * C v z := by
    intro z hz
    exact bubble_lieb Finset.univ (infraEdges L) (infraEdges_valid L hL2) β hβ S
      (Finset.subset_univ S) 0 z h0S (Finset.mem_univ z) (Finset.mem_sdiff.1 hz).2
  -- the sum over the sites outside `S`
  have hout : ∑ z ∈ Finset.univ \ S, C 0 z ≤ bubblePhi β (cube n₀) * χ := by
    have hpart : ∀ v, ∑ z ∈ Finset.univ \ S, C v z ≤ χ := by
      intro v
      have h1 : ∑ z ∈ Finset.univ \ S, C v z ≤ ∑ z, C v z :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ ↦ hC0 v z
      have h2 : ∑ z, C v z = χ := infra_chi_translate L β v
      rwa [h2] at h1
    calc ∑ z ∈ Finset.univ \ S, C 0 z
        ≤ ∑ z ∈ Finset.univ \ S, β * ∑ u ∈ S, ∑ v ∈ nb u, G u * C v z :=
          Finset.sum_le_sum hlieb
      _ = β * ∑ u ∈ S, ∑ v ∈ nb u, G u * ∑ z ∈ Finset.univ \ S, C v z := by
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.mul_sum]
      _ ≤ β * ∑ u ∈ S, ∑ _v ∈ nb u, G u * χ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu ↦
            Finset.sum_le_sum fun v _ ↦ ?_) hβ
          exact mul_le_mul_of_nonneg_left (hpart v) (hG0 u hu)
      _ = β * (∑ u ∈ cube n₀, ((nb (infraEmbed L u)).card : ℝ) *
            gibbs (cube n₀) (fun _ ↦ β) 0 (fun T ↦ spin T 0 * spin T u)) * χ := by
          rw [mul_assoc, Finset.sum_mul, hS, Finset.sum_image hinj]
          congr 1
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul, hγ u hu]
          ring
      _ ≤ β * (∑ u ∈ cube n₀, ((bubbleNbrs u \ cube n₀).card : ℝ) *
            gibbs (cube n₀) (fun _ ↦ β) 0 (fun T ↦ spin T 0 * spin T u)) * χ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun u hu ↦ ?_) hβ) hχ0
          refine mul_le_mul_of_nonneg_right ?_ (hγ0 u hu)
          exact Nat.cast_le.2 (infra_card_outer_le L n₀ u)
      _ = bubblePhi β (cube n₀) * χ := by
          have h : bubblePhi β (cube n₀) = β * ∑ u ∈ cube n₀,
              ((bubbleNbrs u \ cube n₀).card : ℝ) *
                gibbs (cube n₀) (fun _ ↦ β) 0 (fun T ↦ spin T 0 * spin T u) := by
            unfold bubblePhi
            exact congrArg (β * ·) (Finset.sum_congr rfl fun u _ ↦ by
              rw [Finset.sum_const, nsmul_eq_mul])
          rw [h]
  -- the sum over the sites of `S`
  have hin : ∑ z ∈ S, C 0 z ≤ ((cube n₀).card : ℝ) := by
    calc ∑ z ∈ S, C 0 z ≤ ∑ _z ∈ S, (1 : ℝ) :=
          Finset.sum_le_sum fun z _ ↦ infraGibbs_pair_le_one L β 0 z
      _ = (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ((cube n₀).card : ℝ) := by exact_mod_cast Finset.card_image_le
  have hsplit : χ = ∑ z ∈ Finset.univ \ S, C 0 z + ∑ z ∈ S, C 0 z :=
    (Finset.sum_sdiff (Finset.subset_univ S)).symm
  rw [le_div_iff₀ (by linarith)]
  have h3 : χ * (1 - bubblePhi β (cube n₀)) = χ - bubblePhi β (cube n₀) * χ := by ring
  rw [h3]
  linarith

end

end Ising3D
