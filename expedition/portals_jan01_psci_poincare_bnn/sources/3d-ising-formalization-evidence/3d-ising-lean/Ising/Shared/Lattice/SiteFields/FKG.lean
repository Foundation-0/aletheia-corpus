import Ising.Shared.Lattice.SiteFields.Definitions

/-!
# The FKG inequality for the Ising model with site fields

For ferromagnetic couplings (`0 ≤ J x y`) the Gibbs weight of `SiteFieldDefs` satisfies the FKG
lattice condition on the lattice of sets of minus spins (edgewise supermodularity), so Mathlib's
`fkg` gives positive association of observables that are increasing in the spins.

* `siteField_increasing Vs f`: `f` is increasing in the spins, that is, antitone in the set of
  minus spins.
* `siteField_fkg` (**A1**): `⟨f⟩ ⟨h⟩ ≤ ⟨f h⟩` for increasing `f`, `h`.
* `siteField_gibbs_le_of_field_le`: `⟨f⟩_g ≤ ⟨f⟩_{g'}` for increasing `f` and `g ≤ g'` on `Vs`.
* `siteField_mag_sub_link_le` (**A2**, vertex removal form): `⟨σ_o⟩_{g - J_v} ≤ ⟨σ_o⟩_{g + J_v}`.
-/

namespace Ising3D

noncomputable section

variable {V : Type*} [DecidableEq V]

/-- `f` is increasing in the spins of `Vs`: it decreases when the set of minus spins grows. -/
def siteField_increasing (Vs : Finset V) (f : Finset V → ℝ) : Prop :=
  ∀ S T : Finset V, S ⊆ T → T ⊆ Vs → f T ≤ f S

/-- A spin is an increasing observable. -/
theorem siteField_increasing_spin (Vs : Finset V) (o : V) :
    siteField_increasing Vs fun S ↦ spin S o :=
  fun _ _ h _ ↦ siteField_spin_anti h o

/-! ### The lattice condition -/

/-- Edgewise supermodularity of `σ_x σ_y` in the set of minus spins. -/
theorem siteField_pair_supermodular (S T : Finset V) (x y : V) :
    spin S x * spin S y + spin T x * spin T y ≤
      spin (S ∩ T) x * spin (S ∩ T) y + spin (S ∪ T) x * spin (S ∪ T) y := by
  by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ T <;> by_cases h3 : y ∈ S <;>
    by_cases h4 : y ∈ T <;> simp [spin, h1, h2, h3, h4] <;> norm_num

/-- A single spin is modular in the set of minus spins. -/
theorem siteField_spin_modular (S T : Finset V) (x : V) :
    spin (S ∩ T) x + spin (S ∪ T) x = spin S x + spin T x := by
  by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ T <;> simp [spin, h1, h2]

/-- The energy is supermodular in the set of minus spins when the couplings are nonnegative. -/
theorem siteField_energy_supermodular (Vs : Finset V) (J : V → V → ℝ)
    (hJ : ∀ x y, 0 ≤ J x y) (g : V → ℝ) (S T : Finset V) :
    siteField_energy Vs J g S + siteField_energy Vs J g T ≤
      siteField_energy Vs J g (S ∩ T) + siteField_energy Vs J g (S ∪ T) := by
  unfold siteField_energy
  have h1 : ∑ x ∈ Vs, ∑ y ∈ Vs, J x y * (spin S x * spin S y) +
      ∑ x ∈ Vs, ∑ y ∈ Vs, J x y * (spin T x * spin T y) ≤
      ∑ x ∈ Vs, ∑ y ∈ Vs, J x y * (spin (S ∩ T) x * spin (S ∩ T) y) +
        ∑ x ∈ Vs, ∑ y ∈ Vs, J x y * (spin (S ∪ T) x * spin (S ∪ T) y) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (siteField_pair_supermodular S T x y) (hJ x y)
  have h2 : ∑ x ∈ Vs, g x * spin (S ∩ T) x + ∑ x ∈ Vs, g x * spin (S ∪ T) x =
      ∑ x ∈ Vs, g x * spin S x + ∑ x ∈ Vs, g x * spin T x := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← mul_add, ← mul_add, siteField_spin_modular]
  linarith

/-- The FKG lattice condition `w(S) w(T) ≤ w(S ∩ T) w(S ∪ T)`. -/
theorem siteField_weight_lattice (Vs : Finset V) (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y)
    (g : V → ℝ) (S T : Finset V) :
    siteField_weight Vs J g S * siteField_weight Vs J g T ≤
      siteField_weight Vs J g (S ∩ T) * siteField_weight Vs J g (S ∪ T) := by
  unfold siteField_weight
  rw [← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (siteField_energy_supermodular Vs J hJ g S T)

/-! ### FKG -/

/-- A sum over the subsets of `Vs` as a sum over the finite lattice `Finset ↥Vs`. -/
theorem siteField_sum_powerset_eq_sum_univ (Vs : Finset V) (F : Finset V → ℝ) :
    ∑ S ∈ Vs.powerset, F S =
      ∑ T : Finset ↥Vs, F (T.map (Function.Embedding.subtype _)) := by
  refine Finset.sum_nbij' (fun S ↦ S.subtype (· ∈ Vs))
    (fun T ↦ T.map (Function.Embedding.subtype _)) ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ ↦ Finset.mem_univ _
  · intro T _
    rw [Finset.mem_powerset]
    exact fun x hx ↦ Finset.property_of_mem_map_subtype T hx
  · intro S hS
    exact Finset.subtype_map_of_mem fun x hx ↦ Finset.mem_powerset.1 hS hx
  · intro T _
    ext ⟨x, hx⟩
    simp [hx]
  · intro S hS
    exact congrArg F (Finset.subtype_map_of_mem fun x hx ↦ Finset.mem_powerset.1 hS hx).symm

/-- **FKG**, unnormalised form: `(Σ f w)(Σ h w) ≤ Z (Σ f h w)` for observables `f`, `h`
increasing in the spins. -/
theorem siteField_sum_mul_sum_le (Vs : Finset V) (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y)
    (g : V → ℝ) {f h : Finset V → ℝ} (hf : siteField_increasing Vs f)
    (hh : siteField_increasing Vs h) :
    siteField_sum Vs J g f * siteField_sum Vs J g h ≤
      siteField_partition Vs J g * siteField_sum Vs J g fun S ↦ f S * h S := by
  -- constants making `cf - f` and `ch - h` nonnegative on the configurations of `Vs`
  obtain ⟨cf, hcf⟩ : ∃ cf : ℝ, ∀ S, S ⊆ Vs → f S ≤ cf :=
    ⟨∑ S ∈ Vs.powerset, |f S|, fun S hS ↦ (le_abs_self _).trans
      (Finset.single_le_sum (f := fun S ↦ |f S|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_powerset.2 hS))⟩
  obtain ⟨ch, hch⟩ : ∃ ch : ℝ, ∀ S, S ⊆ Vs → h S ≤ ch :=
    ⟨∑ S ∈ Vs.powerset, |h S|, fun S hS ↦ (le_abs_self _).trans
      (Finset.single_le_sum (f := fun S ↦ |h S|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_powerset.2 hS))⟩
  set ι : Finset ↥Vs → Finset V := fun T ↦ T.map (Function.Embedding.subtype _) with hι
  have hιsub : ∀ T, ι T ⊆ Vs := fun T x hx ↦ Finset.property_of_mem_map_subtype T hx
  have hιmono : ∀ T T' : Finset ↥Vs, T ≤ T' → ι T ⊆ ι T' := fun T T' hTT' ↦
    Finset.map_subset_map.2 hTT'
  have key := fkg (fun T ↦ cf - f (ι T)) (fun T ↦ ch - h (ι T))
    (fun T ↦ siteField_weight Vs J g (ι T))
    (fun T ↦ (siteField_weight_pos Vs J g (ι T)).le)
    (fun T ↦ sub_nonneg.2 (hcf _ (hιsub T))) (fun T ↦ sub_nonneg.2 (hch _ (hιsub T)))
    (fun T T' hTT' ↦ sub_le_sub_left (hf _ _ (hιmono T T' hTT') (hιsub T')) cf)
    (fun T T' hTT' ↦ sub_le_sub_left (hh _ _ (hιmono T T' hTT') (hιsub T')) ch)
    (fun T T' ↦ by
      have h1 : ι (T ⊓ T') = ι T ∩ ι T' := Finset.map_inter _ _
      have h2 : ι (T ⊔ T') = ι T ∪ ι T' := Finset.map_union _ _
      rw [h1, h2]
      exact siteField_weight_lattice Vs J hJ g _ _)
  rw [← siteField_sum_powerset_eq_sum_univ Vs fun S ↦ siteField_weight Vs J g S * (cf - f S),
    ← siteField_sum_powerset_eq_sum_univ Vs fun S ↦ siteField_weight Vs J g S * (ch - h S),
    ← siteField_sum_powerset_eq_sum_univ Vs fun S ↦ siteField_weight Vs J g S,
    ← siteField_sum_powerset_eq_sum_univ Vs fun S ↦
      siteField_weight Vs J g S * ((cf - f S) * (ch - h S))] at key
  have e1 : ∑ S ∈ Vs.powerset, siteField_weight Vs J g S * (cf - f S) =
      cf * siteField_partition Vs J g - siteField_sum Vs J g f := by
    simp only [siteField_partition, siteField_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun S _ ↦ by ring
  have e2 : ∑ S ∈ Vs.powerset, siteField_weight Vs J g S * (ch - h S) =
      ch * siteField_partition Vs J g - siteField_sum Vs J g h := by
    simp only [siteField_partition, siteField_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun S _ ↦ by ring
  have e3 : ∑ S ∈ Vs.powerset, siteField_weight Vs J g S * ((cf - f S) * (ch - h S)) =
      cf * ch * siteField_partition Vs J g - cf * siteField_sum Vs J g h -
        ch * siteField_sum Vs J g f + siteField_sum Vs J g fun S ↦ f S * h S := by
    simp only [siteField_partition, siteField_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ ↦ by ring
  rw [e1, e2, e3] at key
  change _ ≤ siteField_partition Vs J g * _ at key
  nlinarith [key]

/-- **A1 (FKG inequality).** For nonnegative couplings and any real site fields, observables
increasing in the spins are positively correlated: `⟨f⟩_g ⟨h⟩_g ≤ ⟨f h⟩_g`. -/
theorem siteField_fkg (Vs : Finset V) (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) (g : V → ℝ)
    {f h : Finset V → ℝ} (hf : siteField_increasing Vs f) (hh : siteField_increasing Vs h) :
    siteField_gibbs Vs J g f * siteField_gibbs Vs J g h ≤
      siteField_gibbs Vs J g fun S ↦ f S * h S := by
  have hZ := siteField_partition_pos Vs J g
  unfold siteField_gibbs
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hZ hZ) hZ]
  nlinarith [mul_le_mul_of_nonneg_right (siteField_sum_mul_sum_le Vs J hJ g hf hh) hZ.le]

/-! ### Monotonicity in the field -/

/-- The weight for the field `g + h` is the weight for `g` times `exp(Σ_x h x σ_x)`. -/
theorem siteField_weight_add (Vs : Finset V) (J : V → V → ℝ) (g h : V → ℝ) (S : Finset V) :
    siteField_weight Vs J (g + h) S =
      Real.exp (∑ x ∈ Vs, h x * spin S x) * siteField_weight Vs J g S := by
  unfold siteField_weight siteField_energy
  rw [← Real.exp_add]
  congr 1
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

/-- Raising the field by `h ≥ 0` raises the expectation of an increasing observable. -/
theorem siteField_gibbs_le_add (Vs : Finset V) (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y)
    (g h : V → ℝ) (hh : ∀ x ∈ Vs, 0 ≤ h x) {f : Finset V → ℝ}
    (hf : siteField_increasing Vs f) :
    siteField_gibbs Vs J g f ≤ siteField_gibbs Vs J (g + h) f := by
  have he : siteField_increasing Vs fun S ↦ Real.exp (∑ x ∈ Vs, h x * spin S x) :=
    fun S T hST _ ↦ Real.exp_le_exp.2 (Finset.sum_le_sum fun x hx ↦
      mul_le_mul_of_nonneg_left (siteField_spin_anti hST x) (hh x hx))
  have h1 : siteField_sum Vs J (g + h) f =
      siteField_sum Vs J g fun S ↦ f S * Real.exp (∑ x ∈ Vs, h x * spin S x) := by
    unfold siteField_sum
    exact Finset.sum_congr rfl fun S _ ↦ by rw [siteField_weight_add, mul_assoc]
  have h2 : siteField_partition Vs J (g + h) =
      siteField_sum Vs J g fun S ↦ Real.exp (∑ x ∈ Vs, h x * spin S x) := by
    unfold siteField_sum siteField_partition
    exact Finset.sum_congr rfl fun S _ ↦ by rw [siteField_weight_add]
  have hZ := siteField_partition_pos Vs J g
  have hZ' := siteField_partition_pos Vs J (g + h)
  have key := siteField_sum_mul_sum_le Vs J hJ g hf he
  unfold siteField_gibbs
  rw [div_le_div_iff₀ hZ hZ', h1, h2]
  linarith

/-- Expectations of increasing observables are monotone in the field. -/
theorem siteField_gibbs_le_of_field_le (Vs : Finset V) (J : V → V → ℝ)
    (hJ : ∀ x y, 0 ≤ J x y) {g g' : V → ℝ} (hg : ∀ x ∈ Vs, g x ≤ g' x) {f : Finset V → ℝ}
    (hf : siteField_increasing Vs f) :
    siteField_gibbs Vs J g f ≤ siteField_gibbs Vs J g' f := by
  have h := siteField_gibbs_le_add Vs J hJ g (g' - g) (fun x hx ↦ sub_nonneg.2 (hg x hx)) hf
  rwa [add_sub_cancel] at h

/-- The magnetisation is monotone in the field. -/
theorem siteField_mag_le_of_field_le (Vs : Finset V) (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y)
    {g g' : V → ℝ} (hg : ∀ x ∈ Vs, g x ≤ g' x) (o : V) :
    siteField_mag Vs J g o ≤ siteField_mag Vs J g' o :=
  siteField_gibbs_le_of_field_le Vs J hJ hg (siteField_increasing_spin Vs o)

omit [DecidableEq V] in
/-- The field exerted by a spin is nonnegative for nonnegative couplings. -/
theorem siteField_link_nonneg {J : V → V → ℝ} (hJ : ∀ x y, 0 ≤ J x y) (v u : V) :
    0 ≤ siteField_link J v u :=
  add_nonneg (hJ v u) (hJ u v)

/-- **A2 (vertex removal form).** The magnetisation with the neighbouring spin `v` frozen to
`-` is at most the one with `v` frozen to `+`: `⟨σ_o⟩_{g - J_v} ≤ ⟨σ_o⟩_{g + J_v}`. -/
theorem siteField_mag_sub_link_le (Vs : Finset V) (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y)
    (g : V → ℝ) (v o : V) :
    siteField_mag Vs J (g - siteField_link J v) o ≤
      siteField_mag Vs J (g + siteField_link J v) o :=
  siteField_mag_le_of_field_le Vs J hJ (fun x _ ↦ by
    have := siteField_link_nonneg hJ v x
    simp only [Pi.sub_apply, Pi.add_apply]
    linarith) o

end

end Ising3D
