import Ising.Shared.Foundations.GibbsModel

/-!
# The Ising model with site fields on a finite graph: definitions and vertex removal

Setting of Ding–Song–Sun, "A new correlation inequality for Ising models with external fields"
(PTRF 2023), with finite fields only.

* The vertex set is a finite set `Vs : Finset V` of an ambient type `V`; a configuration is the
  set `S ⊆ Vs` of its minus spins (the convention of `spin`, `gibbs`, `graphGibbs`).
* The couplings are a function `J : V → V → ℝ` on ordered pairs and the energy sums over all
  ordered pairs of `Vs`, so the coupling of the unordered pair `{x, y}` is `J x y + J y x` (no
  symmetry of `J` is needed; the diagonal contributes a constant).
* `siteField_gibbs Vs J g A` is the expectation `⟨A⟩_g` for the weight
  `exp(Σ_{x,y} J x y σ_x σ_y + Σ_x g x σ_x)`.

Main results: the weight only depends on the field on `Vs` (`siteField_gibbs_congr`), the spin
flip symmetry (`siteField_gibbs_neg`), and the vertex removal identity `siteField_sum_removal`:
summing over the spin at `v` gives two models on `Vs.erase v` with fields `g ± siteField_link J v`.
-/

namespace Ising3D

noncomputable section

variable {V : Type*} [DecidableEq V]

/-- The energy `Σ_{x,y ∈ Vs} J x y σ_x σ_y + Σ_{x ∈ Vs} g x σ_x` of the configuration with set of
minus spins `S`. -/
def siteField_energy (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) (S : Finset V) : ℝ :=
  ∑ x ∈ Vs, ∑ y ∈ Vs, J x y * (spin S x * spin S y) + ∑ x ∈ Vs, g x * spin S x

/-- The Gibbs weight `exp(energy)` of a configuration. -/
def siteField_weight (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) (S : Finset V) : ℝ :=
  Real.exp (siteField_energy Vs J g S)

/-- The unnormalised expectation `Σ_S A(S) w(S)` over the configurations `S ⊆ Vs`. -/
def siteField_sum (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) (A : Finset V → ℝ) : ℝ :=
  ∑ S ∈ Vs.powerset, A S * siteField_weight Vs J g S

/-- The partition function `Z_g = Σ_S w(S)`. -/
def siteField_partition (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) : ℝ :=
  ∑ S ∈ Vs.powerset, siteField_weight Vs J g S

/-- The Gibbs expectation `⟨A⟩_g` of an observable `A`, a function of the set of minus spins. -/
def siteField_gibbs (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) (A : Finset V → ℝ) : ℝ :=
  siteField_sum Vs J g A / siteField_partition Vs J g

/-- The magnetisation `⟨σ_o⟩_g`. -/
def siteField_mag (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) (o : V) : ℝ :=
  siteField_gibbs Vs J g fun S ↦ spin S o

/-- The field `u ↦ J v u + J u v` that a plus spin at `v` exerts on the other vertices. -/
def siteField_link (J : V → V → ℝ) (v : V) : V → ℝ := fun u ↦ J v u + J u v

/-! ### Spins -/

/-- A spin is `1` at a site outside the set of minus spins. -/
theorem siteField_spin_of_notMem {S : Finset V} {x : V} (h : x ∉ S) :
    spin S x = 1 := by
  simp [spin, h]

/-- Adding `v` to the minus spins makes the spin at `v` equal to `-1`. -/
theorem siteField_spin_insert_self (S : Finset V) (v : V) : spin (insert v S) v = -1 := by
  simp [spin]

/-- Adding `v` to the minus spins does not change the other spins. -/
theorem siteField_spin_insert_of_ne (S : Finset V) {v x : V} (h : x ≠ v) :
    spin (insert v S) x = spin S x := by
  simp [spin, h]

/-- Complementing the minus spins inside `Vs` flips the spins of `Vs`. -/
theorem siteField_spin_sdiff (Vs S : Finset V) {x : V} (hx : x ∈ Vs) :
    spin (Vs \ S) x = -spin S x := by
  by_cases h : x ∈ S <;> simp [spin, hx, h]

/-- Spins decrease when the set of minus spins grows. -/
theorem siteField_spin_anti {S T : Finset V} (h : S ⊆ T) (x : V) : spin T x ≤ spin S x := by
  by_cases hS : x ∈ S
  · simp [spin, hS, h hS]
  · by_cases hT : x ∈ T <;> simp [spin, hS, hT]

/-- A spin is at most `1` in absolute value. -/
theorem siteField_abs_spin_le (S : Finset V) (x : V) : |spin S x| ≤ 1 := by
  by_cases h : x ∈ S <;> simp [spin, h]

/-! ### Positivity, dependence on the field and on the observable -/

/-- Gibbs weights are positive. -/
theorem siteField_weight_pos (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) (S : Finset V) :
    0 < siteField_weight Vs J g S :=
  Real.exp_pos _

/-- The partition function is positive. -/
theorem siteField_partition_pos (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) :
    0 < siteField_partition Vs J g :=
  Finset.sum_pos (fun S _ ↦ siteField_weight_pos Vs J g S) ⟨∅, Finset.empty_mem_powerset Vs⟩

/-- The partition function is the unnormalised expectation of `1`. -/
theorem siteField_partition_eq_sum (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) :
    siteField_partition Vs J g = siteField_sum Vs J g fun _ ↦ 1 := by
  simp [siteField_partition, siteField_sum]

/-- The energy only depends on the values of the field on `Vs`. -/
theorem siteField_energy_congr (Vs : Finset V) (J : V → V → ℝ) {g g' : V → ℝ}
    (h : ∀ x ∈ Vs, g x = g' x) (S : Finset V) :
    siteField_energy Vs J g S = siteField_energy Vs J g' S := by
  unfold siteField_energy
  congr 1
  exact Finset.sum_congr rfl fun x hx ↦ by rw [h x hx]

/-- The energy only depends on the spins of `Vs`. -/
theorem siteField_energy_config_congr (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ)
    {S T : Finset V} (h : ∀ x ∈ Vs, spin S x = spin T x) :
    siteField_energy Vs J g S = siteField_energy Vs J g T := by
  unfold siteField_energy
  congr 1
  · exact Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ by
      rw [h x hx, h y hy]
  · exact Finset.sum_congr rfl fun x hx ↦ by rw [h x hx]

/-- The unnormalised expectation only depends on the values of the field on `Vs`. -/
theorem siteField_sum_congr (Vs : Finset V) (J : V → V → ℝ) {g g' : V → ℝ}
    (h : ∀ x ∈ Vs, g x = g' x) (A : Finset V → ℝ) :
    siteField_sum Vs J g A = siteField_sum Vs J g' A := by
  unfold siteField_sum siteField_weight
  exact Finset.sum_congr rfl fun S _ ↦ by rw [siteField_energy_congr Vs J h S]

/-- The partition function only depends on the values of the field on `Vs`. -/
theorem siteField_partition_congr (Vs : Finset V) (J : V → V → ℝ) {g g' : V → ℝ}
    (h : ∀ x ∈ Vs, g x = g' x) : siteField_partition Vs J g = siteField_partition Vs J g' := by
  rw [siteField_partition_eq_sum, siteField_partition_eq_sum, siteField_sum_congr Vs J h]

/-- The Gibbs expectation only depends on the values of the field on `Vs`. -/
theorem siteField_gibbs_congr (Vs : Finset V) (J : V → V → ℝ) {g g' : V → ℝ}
    (h : ∀ x ∈ Vs, g x = g' x) (A : Finset V → ℝ) :
    siteField_gibbs Vs J g A = siteField_gibbs Vs J g' A := by
  rw [siteField_gibbs, siteField_gibbs, siteField_sum_congr Vs J h,
    siteField_partition_congr Vs J h]

/-- The magnetisation only depends on the values of the field on `Vs`. -/
theorem siteField_mag_congr (Vs : Finset V) (J : V → V → ℝ) {g g' : V → ℝ}
    (h : ∀ x ∈ Vs, g x = g' x) (o : V) : siteField_mag Vs J g o = siteField_mag Vs J g' o :=
  siteField_gibbs_congr Vs J h _

/-- The unnormalised expectation only depends on the observable on the configurations of `Vs`. -/
theorem siteField_sum_obs_congr (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ)
    {A B : Finset V → ℝ} (h : ∀ S, S ⊆ Vs → A S = B S) :
    siteField_sum Vs J g A = siteField_sum Vs J g B := by
  unfold siteField_sum
  exact Finset.sum_congr rfl fun S hS ↦ by rw [h S (Finset.mem_powerset.1 hS)]

/-- The Gibbs expectation only depends on the observable on the configurations of `Vs`. -/
theorem siteField_gibbs_obs_congr (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ)
    {A B : Finset V → ℝ} (h : ∀ S, S ⊆ Vs → A S = B S) :
    siteField_gibbs Vs J g A = siteField_gibbs Vs J g B := by
  rw [siteField_gibbs, siteField_gibbs, siteField_sum_obs_congr Vs J g h]

/-- The Gibbs expectation of a constant. -/
theorem siteField_gibbs_const (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) (c : ℝ) :
    siteField_gibbs Vs J g (fun _ ↦ c) = c := by
  have h : siteField_sum Vs J g (fun _ ↦ c) = c * siteField_partition Vs J g := by
    simp [siteField_sum, siteField_partition, Finset.mul_sum]
  rw [siteField_gibbs, h, mul_div_assoc, div_self (siteField_partition_pos Vs J g).ne', mul_one]

/-- The unnormalised expectation is monotone in the observable. -/
theorem siteField_sum_mono (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ)
    {A B : Finset V → ℝ} (h : ∀ S, S ⊆ Vs → A S ≤ B S) :
    siteField_sum Vs J g A ≤ siteField_sum Vs J g B :=
  Finset.sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_right (h S (Finset.mem_powerset.1 hS))
    (siteField_weight_pos Vs J g S).le

/-- The Gibbs expectation is monotone in the observable. -/
theorem siteField_gibbs_mono (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ)
    {A B : Finset V → ℝ} (h : ∀ S, S ⊆ Vs → A S ≤ B S) :
    siteField_gibbs Vs J g A ≤ siteField_gibbs Vs J g B :=
  div_le_div_of_nonneg_right (siteField_sum_mono Vs J g h) (siteField_partition_pos Vs J g).le

/-! ### Spin flip symmetry -/

/-- Flipping all spins of `Vs` and the sign of the field does not change the energy. -/
theorem siteField_energy_flip (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) (S : Finset V) :
    siteField_energy Vs J (-g) (Vs \ S) = siteField_energy Vs J g S := by
  unfold siteField_energy
  congr 1
  · exact Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ by
      rw [siteField_spin_sdiff Vs S hx, siteField_spin_sdiff Vs S hy, neg_mul_neg]
  · exact Finset.sum_congr rfl fun x hx ↦ by
      rw [siteField_spin_sdiff Vs S hx, Pi.neg_apply, neg_mul_neg]

/-- Spin flip symmetry of the unnormalised expectation. -/
theorem siteField_sum_neg (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) (A : Finset V → ℝ) :
    siteField_sum Vs J (-g) A = siteField_sum Vs J g fun S ↦ A (Vs \ S) := by
  unfold siteField_sum siteField_weight
  refine Finset.sum_nbij' (fun S ↦ Vs \ S) (fun S ↦ Vs \ S) ?_ ?_ ?_ ?_ ?_
  · exact fun S _ ↦ Finset.mem_powerset.2 Finset.sdiff_subset
  · exact fun S _ ↦ Finset.mem_powerset.2 Finset.sdiff_subset
  · exact fun S hS ↦ Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hS)
  · exact fun S hS ↦ Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hS)
  · intro S hS
    have hS' := Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hS)
    change A S * _ = A (Vs \ (Vs \ S)) * _
    rw [← siteField_energy_flip Vs J g (Vs \ S), hS']

/-- Spin flip symmetry of the partition function. -/
theorem siteField_partition_neg (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) :
    siteField_partition Vs J (-g) = siteField_partition Vs J g := by
  rw [siteField_partition_eq_sum, siteField_partition_eq_sum, siteField_sum_neg]

/-- Spin flip symmetry of the Gibbs expectation. -/
theorem siteField_gibbs_neg (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) (A : Finset V → ℝ) :
    siteField_gibbs Vs J (-g) A = siteField_gibbs Vs J g fun S ↦ A (Vs \ S) := by
  rw [siteField_gibbs, siteField_gibbs, siteField_sum_neg, siteField_partition_neg]

/-- The Gibbs expectation of minus an observable. -/
theorem siteField_gibbs_neg_obs (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ)
    (A : Finset V → ℝ) :
    siteField_gibbs Vs J g (fun S ↦ -A S) = -siteField_gibbs Vs J g A := by
  simp [siteField_gibbs, siteField_sum, Finset.sum_neg_distrib, neg_div]

/-- The magnetisation is odd in the field. -/
theorem siteField_mag_neg (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) {o : V} (ho : o ∈ Vs) :
    siteField_mag Vs J (-g) o = -siteField_mag Vs J g o := by
  rw [siteField_mag, siteField_mag, siteField_gibbs_neg, ← siteField_gibbs_neg_obs]
  exact siteField_gibbs_obs_congr Vs J g fun S _ ↦ siteField_spin_sdiff Vs S ho

/-- The magnetisation vanishes at zero field. -/
theorem siteField_mag_zero (Vs : Finset V) (J : V → V → ℝ) {o : V} (ho : o ∈ Vs) :
    siteField_mag Vs J 0 o = 0 := by
  have h := siteField_mag_neg Vs J 0 ho
  rw [neg_zero] at h
  linarith

/-! ### Removing a vertex -/

/-- Splitting off the vertex `v` from the energy: the spin at `v` acts on the rest as the field
`σ_v • siteField_link J v`. -/
theorem siteField_energy_insert (U : Finset V) (J : V → V → ℝ) (g : V → ℝ) (T : Finset V)
    {v : V} (hv : v ∉ U) :
    siteField_energy (insert v U) J g T = J v v * (spin T v * spin T v) + g v * spin T v +
      siteField_energy U J (fun u ↦ g u + spin T v * siteField_link J v u) T := by
  have h1 : ∑ u ∈ U, (g u + spin T v * siteField_link J v u) * spin T u =
      ∑ u ∈ U, g u * spin T u + ∑ u ∈ U, J v u * (spin T v * spin T u) +
        ∑ u ∈ U, J u v * (spin T u * spin T v) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [siteField_link]; ring
  simp only [siteField_energy, Finset.sum_insert hv, Finset.sum_add_distrib, h1]
  ring

/-- The energy on `insert v U` of a configuration with a plus spin at `v`. -/
theorem siteField_energy_insert_plus (U : Finset V) (J : V → V → ℝ) (g : V → ℝ)
    {S : Finset V} {v : V} (hv : v ∉ U) (hS : v ∉ S) :
    siteField_energy (insert v U) J g S =
      J v v + g v + siteField_energy U J (g + siteField_link J v) S := by
  rw [siteField_energy_insert U J g S hv, siteField_spin_of_notMem hS]
  simp only [mul_one, one_mul]
  rfl

/-- The energy on `insert v U` of a configuration with a minus spin at `v`. -/
theorem siteField_energy_insert_minus (U : Finset V) (J : V → V → ℝ) (g : V → ℝ)
    (S : Finset V) {v : V} (hv : v ∉ U) :
    siteField_energy (insert v U) J g (insert v S) =
      J v v - g v + siteField_energy U J (g - siteField_link J v) S := by
  rw [siteField_energy_insert U J g _ hv, siteField_spin_insert_self,
    siteField_energy_config_congr U J _ (S := insert v S) (T := S) fun x hx ↦
      siteField_spin_insert_of_ne S (ne_of_mem_of_not_mem hx hv),
    siteField_energy_congr U J (g := fun u ↦ g u + -1 * siteField_link J v u)
      (g' := g - siteField_link J v) fun x _ ↦ by simp [sub_eq_add_neg]]
  ring

/-- **Vertex removal.** Summing over the spin at `v` splits the model on `Vs` into the models
on `Vs.erase v` with fields `g + siteField_link J v` (spin `+` at `v`) and
`g - siteField_link J v` (spin `-` at `v`). -/
theorem siteField_sum_removal (Vs : Finset V) (J : V → V → ℝ) (g : V → ℝ) (A : Finset V → ℝ)
    {v : V} (hv : v ∈ Vs) :
    siteField_sum Vs J g A =
      Real.exp (J v v + g v) * siteField_sum (Vs.erase v) J (g + siteField_link J v) A +
        Real.exp (J v v - g v) *
          siteField_sum (Vs.erase v) J (g - siteField_link J v) fun S ↦ A (insert v S) := by
  obtain ⟨U, hvU, rfl⟩ : ∃ U : Finset V, v ∉ U ∧ Vs = insert v U :=
    ⟨Vs.erase v, Finset.notMem_erase v Vs, (Finset.insert_erase hv).symm⟩
  rw [Finset.erase_insert hvU]
  unfold siteField_sum siteField_weight
  rw [Finset.sum_powerset_insert hvU, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hS' : v ∉ S := fun h ↦ hvU (Finset.mem_powerset.1 hS h)
    rw [siteField_energy_insert_plus U J g hvU hS', Real.exp_add]
    ring
  · refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [siteField_energy_insert_minus U J g S hvU, Real.exp_add]
    ring

end

end Ising3D
