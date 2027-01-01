import Ising.Shared.Pressure.ZeroField.Decimation
import Ising.Shared.Pressure.ZeroField.Second
import Ising.Shared.Pressure.ZeroField.ExtraCycles

/-!
# Zero-field reductions, complements to stage Z5: the second elimination on the torus
(RG-SECOND-v1)

On the torus `V_L = (ℤ/L)³` with `12 ∣ L`, `N = L³`: `A` the even sites
(`zeroField_evenSites`), `B` the odd sites, `φ(v) = v₁ + 3v₂ + 5v₃ mod 12` (`zeroField_phi`),
`C = {φ = 0}` (`zeroFieldExtra_codeSites`), `R = A \ C` (`zeroFieldExtra_restSites`).

* `zeroFieldExtra_nb L x k`, the `k`-th neighbour of `x` (order `+e₀, -e₀, +e₁, -e₁, +e₂, -e₂`,
  as in `zeroField_nbSpins`); `zeroFieldExtra_opp k`, the opposite direction.
* `zeroFieldExtra_field L τ x k = H_{x,y} = Σ_{v ∼ y, v ≠ x} τ_v` for `y` the `k`-th neighbour of
  `x`: the sum of the spins of the five other neighbours of `y`.
* `zeroFieldExtra_code_subset_even`: `C ⊆ A`. `zeroFieldExtra_block_bijOn`: every odd site has
  exactly one neighbour in `C`, i.e. `(x, k) ↦ x + d_k` is a bijection `C × D → B`
  (`zeroFieldExtra_prod_odd`); `zeroFieldExtra_card_odd`, `zeroFieldExtra_card_code`,
  `zeroFieldExtra_card_rest`: `6|C| = |B| = N/2`, `|C| = N/12`, `|R| = 5N/12`.
* `zeroFieldExtra_field_union`: the five spins of `H_{x,y}` belong to `R`.
* **`zeroFieldExtra_second_elimination`**:
  `Z_L(K) = Σ_{τ_R} Π_{x ∈ C} W_{K,x}(τ_R)`,
  `W_{K,x} = Π_{y∼x} 2cosh(K(H_{x,y} + 1)) + Π_{y∼x} 2cosh(K(H_{x,y} - 1))`.
* Normalisation: `zeroFieldExtra_Wsecond_zero` (`W_0 = 2⁷ = 128`), the `w`-model
  `zeroFieldExtra_secondZ` (`w = W/128`), `zeroFieldExtra_second_uniform`
  (`Z_L(K) = 2^N E_{uniform spins on R}[Π_{x ∈ C} w_{K,x}]`), `zeroFieldExtra_torusZ_zero`
  (`Z_L(0) = 2^N`).
* Pressure: `zeroFieldExtra_second_pressure_finite`
  (`p_L = (7/12) log 2 + (5/12) p_{R,L}` in every finite volume) and
  **`zeroFieldExtra_second_pressure`**: the pressure `p_R` per remaining spin of the `w`-model
  exists along the tori `L = 12(m+1)` and `ψ(K) = (7/12) log 2 + (5/12) p_R(K)`.
-/

open Filter Topology MeasureTheory
open scoped Polynomial

namespace Ising3D

noncomputable section

open Classical

/-! ### Neighbours, the code sites and the fields -/

/-- The `k`-th neighbour of `x`, in the order `+e₀, -e₀, +e₁, -e₁, +e₂, -e₂` (the order of
`zeroField_nbSpins`). -/
def zeroFieldExtra_nb (L : ℕ) (x : InfraSite L) (k : Fin 6) : InfraSite L :=
  if k.val % 2 = 0 then x + infraUnit L ⟨k.val / 2, by omega⟩
  else x - infraUnit L ⟨k.val / 2, by omega⟩

/-- The index of the opposite direction: `+e_i ↔ -e_i`. -/
def zeroFieldExtra_opp (k : Fin 6) : Fin 6 := ![1, 0, 3, 2, 5, 4] k

/-- The code sites `C = {v : φ(v) = 0}`. -/
def zeroFieldExtra_codeSites (L : ℕ) [NeZero L] (h : 12 ∣ L) : Finset (InfraSite L) :=
  Finset.univ.filter fun x ↦ zeroField_phi L h x = 0

/-- The remaining sites `R = A \ C`: the even sites outside the code. -/
def zeroFieldExtra_restSites (L : ℕ) [NeZero L] (h : 12 ∣ L) : Finset (InfraSite L) :=
  zeroField_evenSites L \ zeroFieldExtra_codeSites L h

/-- The field `H_{x,y} = Σ_{v ∼ y, v ≠ x} τ_v` on the odd neighbour `y = x + d_k` of `x`: the
sum of the spins (configuration `τ`, set of minus spins) of the five neighbours of `y` other
than `x`. -/
def zeroFieldExtra_field (L : ℕ) [NeZero L] (τ : Finset (InfraSite L)) (x : InfraSite L)
    (k : Fin 6) : ℝ :=
  ∑ k' ∈ Finset.univ.erase (zeroFieldExtra_opp k),
    spin τ (zeroFieldExtra_nb L (zeroFieldExtra_nb L x k) k')

/-- The neighbour spins of `ZeroFieldDefs.lean` are the spins at the neighbours. -/
theorem zeroFieldExtra_nbSpins_eq (L : ℕ) [NeZero L] (τ : Finset (InfraSite L))
    (y : InfraSite L) (k : Fin 6) :
    zeroField_nbSpins L τ y k = spin τ (zeroFieldExtra_nb L y k) :=
  rfl

/-- Going to the `k`-th neighbour and back. -/
theorem zeroFieldExtra_nb_opp (L : ℕ) (x : InfraSite L) (k : Fin 6) :
    zeroFieldExtra_nb L (zeroFieldExtra_nb L x k) (zeroFieldExtra_opp k) = x := by
  fin_cases k <;> simp [zeroFieldExtra_nb, zeroFieldExtra_opp]

/-- The opposite of the opposite direction. -/
theorem zeroFieldExtra_opp_opp (k : Fin 6) : zeroFieldExtra_opp (zeroFieldExtra_opp k) = k := by
  fin_cases k <;> rfl

/-- A neighbour of an even site is odd and conversely, on an even torus. -/
theorem zeroFieldExtra_nb_mem_even (L : ℕ) [NeZero L] (hev : Even L) (x : InfraSite L)
    (k : Fin 6) :
    zeroFieldExtra_nb L x k ∈ zeroField_evenSites L ↔ x ∉ zeroField_evenSites L := by
  unfold zeroFieldExtra_nb
  split_ifs
  · exact zeroField_dec_add_mem L hev x _
  · exact zeroField_dec_sub_mem L hev x _

/-- A torus with `12 ∣ L` is even. -/
theorem zeroFieldExtra_even_of_dvd {L : ℕ} (h : 12 ∣ L) : Even L :=
  even_iff_two_dvd.2 (Dvd.dvd.trans (by norm_num) h)

/-- A torus with `12 ∣ L` has side at least `12`. -/
theorem zeroFieldExtra_le_of_dvd {L : ℕ} [NeZero L] (h : 12 ∣ L) : 12 ≤ L :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) h

/-- `C ⊆ A`: the code sites are even (all three coefficients of `φ` are odd). -/
theorem zeroFieldExtra_code_subset_even (L : ℕ) [NeZero L] (h : 12 ∣ L) :
    zeroFieldExtra_codeSites L h ⊆ zeroField_evenSites L := by
  intro x hx
  by_contra hA
  have h1 := zeroField_sec_phi_odd L h x hA
  rw [(Finset.mem_filter.1 hx).2, map_zero] at h1
  exact h1 rfl

/-- Every odd site has exactly one neighbour in `C` (restatement of `zeroField_code_unique`). -/
theorem zeroFieldExtra_code_unique (L : ℕ) [NeZero L] (h : 12 ∣ L) (y : InfraSite L)
    (hy : y ∉ zeroField_evenSites L) :
    ∃! k : Fin 6, zeroFieldExtra_nb L y k ∈ zeroFieldExtra_codeSites L h := by
  refine (existsUnique_congr fun k ↦ ?_).mp (zeroField_code_unique L h y hy)
  rw [zeroFieldExtra_codeSites, Finset.mem_filter]
  exact (and_iff_right (Finset.mem_univ _)).symm

/-! ### The six-neighbourhoods of the code sites partition the odd sites -/

/-- **The blocks partition the odd sublattice**: `(x, k) ↦ x + d_k` is a bijection from
`C × D` onto the odd sites `B` (every odd site has exactly one neighbour in `C`, so the
six-neighbourhoods of distinct code sites are disjoint and cover `B`). -/
theorem zeroFieldExtra_block_bijOn (L : ℕ) [NeZero L] (h : 12 ∣ L) :
    Set.BijOn (fun p : InfraSite L × Fin 6 ↦ zeroFieldExtra_nb L p.1 p.2)
      (zeroFieldExtra_codeSites L h ×ˢ (Finset.univ : Finset (Fin 6)) :
        Finset (InfraSite L × Fin 6))
      ((zeroField_evenSites L)ᶜ : Finset (InfraSite L)) := by
  have hev := zeroFieldExtra_even_of_dvd h
  have hCA := zeroFieldExtra_code_subset_even L h
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, k⟩ hp
    rw [Finset.mem_coe, Finset.mem_product] at hp
    rw [Finset.mem_coe, Finset.mem_compl, zeroFieldExtra_nb_mem_even L hev]
    exact not_not.2 (hCA hp.1)
  · rintro ⟨x, k⟩ hp ⟨x', k'⟩ hp' heq
    rw [Finset.mem_coe, Finset.mem_product] at hp hp'
    simp only at heq
    have hy : zeroFieldExtra_nb L x k ∉ zeroField_evenSites L := by
      rw [zeroFieldExtra_nb_mem_even L hev]
      exact not_not.2 (hCA hp.1)
    obtain ⟨j, -, huniq⟩ := zeroFieldExtra_code_unique L h _ hy
    have huniq' : ∀ k'' : Fin 6, zeroFieldExtra_nb L (zeroFieldExtra_nb L x k) k'' ∈
        zeroFieldExtra_codeSites L h → k'' = j := huniq
    have h1 := huniq' (zeroFieldExtra_opp k) (by rw [zeroFieldExtra_nb_opp]; exact hp.1)
    have h2 := huniq' (zeroFieldExtra_opp k') (by
      rw [heq, zeroFieldExtra_nb_opp]
      exact hp'.1)
    have hk : k = k' := by
      rw [← zeroFieldExtra_opp_opp k, h1, ← h2, zeroFieldExtra_opp_opp]
    subst hk
    have hx : x = x' := by
      rw [← zeroFieldExtra_nb_opp L x k, heq, zeroFieldExtra_nb_opp]
    rw [hx]
  · intro y hy
    rw [Finset.mem_coe, Finset.mem_compl] at hy
    obtain ⟨j, hj, -⟩ := zeroFieldExtra_code_unique L h y hy
    refine ⟨(zeroFieldExtra_nb L y j, zeroFieldExtra_opp j), ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_product]
      exact ⟨hj, Finset.mem_univ _⟩
    · exact zeroFieldExtra_nb_opp L y j

/-- A product over the odd sites is a product over the code sites and their six neighbours. -/
theorem zeroFieldExtra_prod_odd (L : ℕ) [NeZero L] (h : 12 ∣ L) (F : InfraSite L → ℝ) :
    ∏ y ∈ (zeroField_evenSites L)ᶜ, F y =
      ∏ x ∈ zeroFieldExtra_codeSites L h, ∏ k : Fin 6, F (zeroFieldExtra_nb L x k) := by
  obtain ⟨h1, h2, h3⟩ := zeroFieldExtra_block_bijOn L h
  rw [← Finset.prod_product' (zeroFieldExtra_codeSites L h) (Finset.univ : Finset (Fin 6))
    fun x k ↦ F (zeroFieldExtra_nb L x k)]
  exact (Finset.prod_nbij (fun p : InfraSite L × Fin 6 ↦ zeroFieldExtra_nb L p.1 p.2)
    (fun p hp ↦ h1 hp) h2 h3 fun _ _ ↦ rfl).symm

/-- `|B| = 6 |C|`: the odd sites are the disjoint union of the six-neighbourhoods of the code
sites. -/
theorem zeroFieldExtra_card_odd (L : ℕ) [NeZero L] (h : 12 ∣ L) :
    (zeroField_evenSites L)ᶜ.card = 6 * (zeroFieldExtra_codeSites L h).card := by
  obtain ⟨h1, h2, h3⟩ := zeroFieldExtra_block_bijOn L h
  rw [← Finset.card_nbij (fun p : InfraSite L × Fin 6 ↦ zeroFieldExtra_nb L p.1 p.2)
    (fun p hp ↦ h1 hp) h2 h3, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]

/-- `|C| = N/12`. -/
theorem zeroFieldExtra_card_code (L : ℕ) [NeZero L] (h : 12 ∣ L) :
    12 * (zeroFieldExtra_codeSites L h).card = L ^ 3 := by
  have h1 := zeroField_dec_card_odd L (zeroFieldExtra_even_of_dvd h)
  have h2 : (2 : ℝ) * (((zeroField_evenSites L)ᶜ.card : ℕ) : ℝ) = ((L ^ 3 : ℕ) : ℝ) := by
    push_cast
    linarith
  have h3 : 2 * (zeroField_evenSites L)ᶜ.card = L ^ 3 := by exact_mod_cast h2
  have h4 := zeroFieldExtra_card_odd L h
  omega

/-- `|R| = 5N/12`. -/
theorem zeroFieldExtra_card_rest (L : ℕ) [NeZero L] (h : 12 ∣ L) :
    12 * (zeroFieldExtra_restSites L h).card = 5 * L ^ 3 := by
  have h1 := zeroFieldExtra_card_code L h
  have h2 := zeroFieldExtra_card_odd L h
  have h3 := Finset.card_add_card_compl (zeroField_evenSites L)
  rw [zeroField_torus_card] at h3
  have h4 : (zeroFieldExtra_restSites L h).card =
      (zeroField_evenSites L).card - (zeroFieldExtra_codeSites L h).card :=
    Finset.card_sdiff_of_subset (zeroFieldExtra_code_subset_even L h)
  have h5 := Finset.card_le_card (zeroFieldExtra_code_subset_even L h)
  omega

/-! ### The fields -/

/-- The six neighbour spins of the odd site `y = x + d_k` add up to `H_{x,y} + τ_x`. -/
theorem zeroFieldExtra_nbSum (L : ℕ) [NeZero L] (τ : Finset (InfraSite L)) (x : InfraSite L)
    (k : Fin 6) :
    ∑ k', zeroField_nbSpins L τ (zeroFieldExtra_nb L x k) k' =
      zeroFieldExtra_field L τ x k + spin τ x := by
  have h := Finset.sum_erase_add (Finset.univ : Finset (Fin 6))
    (fun k' ↦ zeroField_nbSpins L τ (zeroFieldExtra_nb L x k) k')
    (Finset.mem_univ (zeroFieldExtra_opp k))
  rw [← h, zeroFieldExtra_nbSpins_eq, zeroFieldExtra_nb_opp]
  rfl

/-- The five sites entering `H_{x,y}`, `x ∈ C`, are not code sites (a second `C`-neighbour of
`y` is impossible). -/
theorem zeroFieldExtra_nb_nb_not_mem (L : ℕ) [NeZero L] (h : 12 ∣ L) {x : InfraSite L}
    (hx : x ∈ zeroFieldExtra_codeSites L h) {k k' : Fin 6} (hk : k' ≠ zeroFieldExtra_opp k) :
    zeroFieldExtra_nb L (zeroFieldExtra_nb L x k) k' ∉ zeroFieldExtra_codeSites L h := by
  intro hmem
  have hy : zeroFieldExtra_nb L x k ∉ zeroField_evenSites L := by
    rw [zeroFieldExtra_nb_mem_even L (zeroFieldExtra_even_of_dvd h)]
    exact not_not.2 (zeroFieldExtra_code_subset_even L h hx)
  obtain ⟨j, -, huniq⟩ := zeroFieldExtra_code_unique L h _ hy
  have huniq' : ∀ k'' : Fin 6, zeroFieldExtra_nb L (zeroFieldExtra_nb L x k) k'' ∈
      zeroFieldExtra_codeSites L h → k'' = j := huniq
  have h1 := huniq' k' hmem
  have h2 := huniq' (zeroFieldExtra_opp k) (by rw [zeroFieldExtra_nb_opp]; exact hx)
  exact hk (h1.trans h2.symm)

/-- The five sites entering `H_{x,y}`, `x ∈ C`, are remaining sites: they belong to `R`. -/
theorem zeroFieldExtra_nb_nb_mem_rest (L : ℕ) [NeZero L] (h : 12 ∣ L) {x : InfraSite L}
    (hx : x ∈ zeroFieldExtra_codeSites L h) {k k' : Fin 6} (hk : k' ≠ zeroFieldExtra_opp k) :
    zeroFieldExtra_nb L (zeroFieldExtra_nb L x k) k' ∈ zeroFieldExtra_restSites L h := by
  have hev := zeroFieldExtra_even_of_dvd h
  rw [zeroFieldExtra_restSites, Finset.mem_sdiff, zeroFieldExtra_nb_mem_even L hev,
    zeroFieldExtra_nb_mem_even L hev]
  exact ⟨not_not.2 (zeroFieldExtra_code_subset_even L h hx),
    zeroFieldExtra_nb_nb_not_mem L h hx hk⟩

/-- The fields of a block at `x ∈ C` do not depend on the spins of the code sites. -/
theorem zeroFieldExtra_field_union (L : ℕ) [NeZero L] (h : 12 ∣ L) {x : InfraSite L}
    (hx : x ∈ zeroFieldExtra_codeSites L h) (τ ω : Finset (InfraSite L))
    (hω : ω ⊆ zeroFieldExtra_codeSites L h) (k : Fin 6) :
    zeroFieldExtra_field L (τ ∪ ω) x k = zeroFieldExtra_field L τ x k := by
  unfold zeroFieldExtra_field
  refine Finset.sum_congr rfl fun k' hk' ↦ ?_
  have hnot := zeroFieldExtra_nb_nb_not_mem L h hx (Finset.ne_of_mem_erase hk')
  have hω' : zeroFieldExtra_nb L (zeroFieldExtra_nb L x k) k' ∉ ω := fun hm ↦ hnot (hω hm)
  simp [spin, hω']

/-- Summing independent spins out of a product of single-spin factors:
`Σ_ω Π_{x ∈ C} g_x(σ_x) = Π_{x ∈ C} (g_x(-1) + g_x(+1))`. -/
theorem zeroFieldExtra_sum_prod_spin {V : Type*} [DecidableEq V] (C : Finset V)
    (g : V → ℝ → ℝ) :
    ∑ ω ∈ C.powerset, ∏ x ∈ C, g x (spin ω x) = ∏ x ∈ C, (g x (-1) + g x 1) := by
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun ω hω ↦ ?_
  rw [← Finset.prod_sdiff (Finset.mem_powerset.1 hω), mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun y hy ↦ ?_
    simp [spin, hy]
  · refine Finset.prod_congr rfl fun y hy ↦ ?_
    simp [spin, (Finset.mem_sdiff.1 hy).2]

/-! ### The second elimination -/

/-- **(RG-SECOND, the torus identity)** exact second elimination on a torus with `12 ∣ L`:
`Z_L(K) = Σ_{τ_R} Π_{x ∈ C} W_{K,x}(τ_R)` with
`W_{K,x} = Π_{y∼x} 2cosh(K(H_{x,y} + 1)) + Π_{y∼x} 2cosh(K(H_{x,y} - 1))`,
`H_{x,y} = Σ_{v∼y, v≠x} τ_v`: first the odd spins are summed (`zeroField_decimation`), then the
spins of the code sites, each of which occurs in the six factors of its own block only. -/
theorem zeroFieldExtra_second_elimination (L : ℕ) [NeZero L] (h : 12 ∣ L) (K : ℝ) :
    zeroField_torusZ L K =
      ∑ τ ∈ (zeroFieldExtra_restSites L h).powerset,
        ∏ x ∈ zeroFieldExtra_codeSites L h,
          zeroField_Wsecond K (zeroFieldExtra_field L τ x) := by
  have hL12 := zeroFieldExtra_le_of_dvd h
  have hev := zeroFieldExtra_even_of_dvd h
  have hCA := zeroFieldExtra_code_subset_even L h
  have hunion : zeroField_evenSites L =
      zeroFieldExtra_restSites L h ∪ zeroFieldExtra_codeSites L h := by
    rw [zeroFieldExtra_restSites, Finset.sdiff_union_of_subset hCA]
  have hdisj : Disjoint (zeroFieldExtra_restSites L h) (zeroFieldExtra_codeSites L h) :=
    Finset.sdiff_disjoint
  have step1 : ∀ τ : Finset (InfraSite L), ∏ y ∈ (zeroField_evenSites L)ᶜ,
      2 * Real.cosh (K * ∑ k, zeroField_nbSpins L τ y k) =
      ∏ x ∈ zeroFieldExtra_codeSites L h, ∏ k : Fin 6,
        2 * Real.cosh (K * (zeroFieldExtra_field L τ x k + spin τ x)) := by
    intro τ
    rw [zeroFieldExtra_prod_odd L h]
    refine Finset.prod_congr rfl fun x _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
    rw [zeroFieldExtra_nbSum]
  rw [zeroField_decimation L (by omega) hev K, Finset.sum_congr rfl fun τ _ ↦ step1 τ]
  conv_lhs => rw [hunion]
  rw [sum_powerset_union_eq_sum_product _ _ hdisj, Finset.sum_product]
  refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  rw [Finset.mem_powerset] at hτ
  have hsum := zeroFieldExtra_sum_prod_spin (zeroFieldExtra_codeSites L h)
    (fun x s ↦ ∏ k : Fin 6, 2 * Real.cosh (K * (zeroFieldExtra_field L τ x k + s)))
  beta_reduce at hsum
  have hW : ∏ x ∈ zeroFieldExtra_codeSites L h,
      zeroField_Wsecond K (zeroFieldExtra_field L τ x) =
      ∏ x ∈ zeroFieldExtra_codeSites L h,
        (∏ k : Fin 6, 2 * Real.cosh (K * (zeroFieldExtra_field L τ x k + -1)) +
          ∏ k : Fin 6, 2 * Real.cosh (K * (zeroFieldExtra_field L τ x k + 1))) :=
    Finset.prod_congr rfl fun x _ ↦ by
      rw [zeroField_Wsecond, add_comm]
      simp only [sub_eq_add_neg]
  rw [hW, ← hsum]
  refine Finset.sum_congr rfl fun ω hω ↦ ?_
  rw [Finset.mem_powerset] at hω
  refine Finset.prod_congr rfl fun x hx ↦ Finset.prod_congr rfl fun k _ ↦ ?_
  have h1 : spin (τ ∪ ω) x = spin ω x := by
    have hxτ : x ∉ τ := fun hm ↦ (Finset.mem_sdiff.1 (hτ hm)).2 hx
    simp [spin, hxτ]
  rw [zeroFieldExtra_field_union L h hx τ ω hω k, h1]

/-! ### Normalisation -/

/-- `W_0 = 2⁷ = 128`: at `K = 0` every first-stage factor is `2`. -/
theorem zeroFieldExtra_Wsecond_zero (H : Fin 6 → ℝ) : zeroField_Wsecond 0 H = 128 := by
  simp only [zeroField_Wsecond, zero_mul, Real.cosh_zero, mul_one, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  norm_num

/-- The block weight is positive. -/
theorem zeroFieldExtra_Wsecond_pos (K : ℝ) (H : Fin 6 → ℝ) : 0 < zeroField_Wsecond K H :=
  add_pos (Finset.prod_pos fun _ _ ↦ mul_pos two_pos (Real.cosh_pos _))
    (Finset.prod_pos fun _ _ ↦ mul_pos two_pos (Real.cosh_pos _))

/-- `Z_L(0) = 2^N`. -/
theorem zeroFieldExtra_torusZ_zero (L : ℕ) [NeZero L] : zeroField_torusZ L 0 = 2 ^ (L ^ 3) := by
  simp [zeroField_torusZ]

/-- The partition function of the `w`-model on the remaining sites:
`Σ_{τ_R} Π_{x ∈ C} w_{K,x}(τ_R)`, `w_{K,x} = W_{K,x} / 128`. -/
def zeroFieldExtra_secondZ (L : ℕ) [NeZero L] (h : 12 ∣ L) (K : ℝ) : ℝ :=
  ∑ τ ∈ (zeroFieldExtra_restSites L h).powerset,
    ∏ x ∈ zeroFieldExtra_codeSites L h, zeroField_Wsecond K (zeroFieldExtra_field L τ x) / 128

/-- The `w`-model partition function is positive. -/
theorem zeroFieldExtra_secondZ_pos (L : ℕ) [NeZero L] (h : 12 ∣ L) (K : ℝ) :
    0 < zeroFieldExtra_secondZ L h K :=
  Finset.sum_pos (fun _ _ ↦ Finset.prod_pos fun _ _ ↦
    div_pos (zeroFieldExtra_Wsecond_pos K _) (by norm_num)) ⟨∅, Finset.empty_mem_powerset _⟩

/-- At `K = 0` all `w` are `1` and the `w`-model has `2^{|R|}` configurations. -/
theorem zeroFieldExtra_secondZ_zero (L : ℕ) [NeZero L] (h : 12 ∣ L) :
    zeroFieldExtra_secondZ L h 0 = 2 ^ (zeroFieldExtra_restSites L h).card := by
  simp [zeroFieldExtra_secondZ, zeroFieldExtra_Wsecond_zero, Finset.card_powerset]

/-- `Z_L(K) = 128^{|C|} Σ_{τ_R} Π_{x ∈ C} w_{K,x}`. -/
theorem zeroFieldExtra_torusZ_eq_secondZ (L : ℕ) [NeZero L] (h : 12 ∣ L) (K : ℝ) :
    zeroField_torusZ L K =
      128 ^ (zeroFieldExtra_codeSites L h).card * zeroFieldExtra_secondZ L h K := by
  rw [zeroFieldExtra_second_elimination L h K, zeroFieldExtra_secondZ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Finset.prod_div_distrib, Finset.prod_const]
  field_simp

/-- **(RG-SECOND, normalised form)** `Z_L(K) = 2^N E_{uniform spins on R}[Π_{x ∈ C} w_{K,x}]`:
the expectation is the `w`-model partition function divided by the number `2^{|R|}` of
configurations of the remaining spins. -/
theorem zeroFieldExtra_second_uniform (L : ℕ) [NeZero L] (h : 12 ∣ L) (K : ℝ) :
    zeroField_torusZ L K = 2 ^ (L ^ 3) *
      (zeroFieldExtra_secondZ L h K / 2 ^ (zeroFieldExtra_restSites L h).card) := by
  have h1 := zeroFieldExtra_card_code L h
  have h2 := zeroFieldExtra_card_rest L h
  have h3 : L ^ 3 = 7 * (zeroFieldExtra_codeSites L h).card +
      (zeroFieldExtra_restSites L h).card := by omega
  rw [zeroFieldExtra_torusZ_eq_secondZ L h K, h3, pow_add, pow_mul,
    show (2 : ℝ) ^ 7 = 128 by norm_num]
  field_simp

/-! ### The pressure relation -/

/-- **(RG-SECOND, finite-volume pressure relation)** with `p_L = N⁻¹ log Z_L` and
`p_{R,L} = |R|⁻¹ log Σ_{τ_R} Π_x w_{K,x}`: `p_L = (7/12) log 2 + (5/12) p_{R,L}` (the same
finite-volume partition sum in different coordinates). -/
theorem zeroFieldExtra_second_pressure_finite (L : ℕ) [NeZero L] (h : 12 ∣ L) (K : ℝ) :
    Real.log (zeroField_torusZ L K) / (L : ℝ) ^ 3 =
      7 / 12 * Real.log 2 + 5 / 12 * (Real.log (zeroFieldExtra_secondZ L h K) /
        ((zeroFieldExtra_restSites L h).card : ℝ)) := by
  have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have h1 : (12 : ℝ) * ((zeroFieldExtra_codeSites L h).card : ℝ) = (L : ℝ) ^ 3 := by
    exact_mod_cast zeroFieldExtra_card_code L h
  have h2 : (12 : ℝ) * ((zeroFieldExtra_restSites L h).card : ℝ) = 5 * (L : ℝ) ^ 3 := by
    exact_mod_cast zeroFieldExtra_card_rest L h
  have hR : ((zeroFieldExtra_restSites L h).card : ℝ) = 5 * (L : ℝ) ^ 3 / 12 := by linarith
  have hC : ((zeroFieldExtra_codeSites L h).card : ℝ) = (L : ℝ) ^ 3 / 12 := by linarith
  have h128 : Real.log 128 = 7 * Real.log 2 := by
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]
    norm_num
  rw [zeroFieldExtra_torusZ_eq_secondZ L h K,
    Real.log_mul (by positivity) (zeroFieldExtra_secondZ_pos L h K).ne', Real.log_pow, h128,
    hR, hC]
  field_simp

/-- **(RG-SECOND, pressure relation)** `ψ(K) = (7/12) log 2 + (5/12) p_R(K)`: along the tori of
side `L = 12(m + 1)` the pressure per remaining spin of the `w`-model,
`p_R(K) = lim |R|⁻¹ log Σ_{τ_R} Π_{x ∈ C} w_{K,x}`, exists and equals
`(12 ψ(K) - 7 log 2) / 5`, for every real `K`. -/
theorem zeroFieldExtra_second_pressure (K : ℝ) :
    Tendsto (fun m : ℕ ↦
        Real.log (zeroFieldExtra_secondZ (12 * (m + 1)) (dvd_mul_right 12 (m + 1)) K) /
          ((zeroFieldExtra_restSites (12 * (m + 1)) (dvd_mul_right 12 (m + 1))).card : ℝ))
      atTop (𝓝 ((12 * isoPressure K - 7 * Real.log 2) / 5)) := by
  have hu : Tendsto (fun m : ℕ ↦ 12 * (m + 1)) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ show m ≤ 12 * (m + 1) by omega) tendsto_id
  have h := zeroFieldExtra_torus_pressure_tendsto_of K (fun m ↦ 12 * (m + 1)) hu
  have h2 := ((h.sub_const (7 / 12 * Real.log 2)).const_mul (12 / 5 : ℝ))
  have e : (12 / 5 : ℝ) * (isoPressure K - 7 / 12 * Real.log 2) =
      (12 * isoPressure K - 7 * Real.log 2) / 5 := by ring
  rw [e] at h2
  refine h2.congr fun m ↦ ?_
  rw [zeroFieldExtra_second_pressure_finite (12 * (m + 1)) (dvd_mul_right 12 (m + 1)) K]
  ring

end

end Ising3D
