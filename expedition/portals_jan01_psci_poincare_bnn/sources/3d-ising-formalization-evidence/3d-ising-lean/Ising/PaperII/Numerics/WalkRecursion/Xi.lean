import Ising.PaperII.Numerics.WalkRecursion.Lattice

/-!
# Stage SawT: the lattice gas with boosts and the occupation ratio (steps 1 to 3)

The finite objects behind the self-avoiding-walk tree recursion (`SawTDefs.lean`,
`evidence/compnote_2026_12_03/ANCHOR.md`, section "Mathematics (proof)"). Ring `(ℤ[X])⟦X⟧`:
inner variable `Y` (bond weight), outer variable `z` (activity).

* `sawT_wt d S = z^{|S|} Y^{Σ_{v ∈ S} d v + e(S)}`, the weight of the set `S` of occupied sites
  for the activities `z Y^{d v}`; `e(S) = |bonds S|`.
* `sawT_Xi W d = Σ_{S ⊆ W} sawT_wt d S`, the generalised polynomial `Ξ_W(d)`;
  `sawT_XiRoot W d x = Σ_{x ∈ S ⊆ W} sawT_wt d S`, the rooted polynomial `Ξ_{W,x}(d)`.
* `sawT_nb x d = d + 1_{N(x)}`: one more boost on each of the six lattice neighbours of `x`.
* `sawT_ratio W d x = z Y^{d x} Ξ_{W∖x}(d + 1_{N(x)}) / Ξ_{W∖x}(d)`, the occupation ratio
  `𝓡_W(x; d)`; the quotient is the product with the inverse of a series with constant term
  one (`sawT_Xi_constantCoeff`), so there is no junk value.

Results (`x ∈ W` throughout):

* step 1, **split at a site**: `sawT_Xi_split`, `sawT_XiRoot_eq`, `sawT_Xi_split_act`:
  `Ξ_W(d) = Ξ_{W∖x}(d) + Ξ_{W,x}(d)` and `Ξ_{W,x}(d) = z Y^{d x} Ξ_{W∖x}(d + 1_{N(x)})`;
* step 2, **occupation ratio**: `sawT_Xi_eq_mul`, `sawT_XiRoot_eq_mul`, `sawT_root_mul`,
  `sawT_root_quot`: `Ξ_W = Ξ_{W∖x} (1 + 𝓡)`, `Ξ_{W,x} = Ξ_{W∖x} 𝓡`, hence
  `Ξ_{W,x}/Ξ_W = 𝓡/(1 + 𝓡)`;
* step 3, **one boost**: `sawT_Xi_boost_eq_mul`, `sawT_boost_mul`, `sawT_Xi_boost`:
  `Ξ_W(d + 1_x) = Ξ_{W∖x}(d) (1 + Y 𝓡)`, hence `Ξ_W(d + 1_x) = Ξ_W(d) (1 + Y 𝓡)/(1 + 𝓡)`.
-/

set_option autoImplicit false

open Polynomial
open scoped PowerSeries

namespace Ising3D

noncomputable section

/-! ### Definitions -/

/-- The weight `z^{|S|} Y^{Σ_{v ∈ S} d v + e(S)}` of the set `S` of occupied sites in the
lattice gas with the activities `z Y^{d v}` and the bond weight `Y`; `e(S) = |bonds S|`. -/
def sawT_wt (d : Site → ℕ) (S : Finset Site) : (ℤ[X])⟦X⟧ :=
  PowerSeries.X ^ S.card * PowerSeries.C ((X : ℤ[X]) ^ ((∑ v ∈ S, d v) + (bonds S).card))

/-- The generalised lattice-gas polynomial `Ξ_W(d) = Σ_{S ⊆ W} z^{|S|} Y^{Σ_{v ∈ S} d v + e(S)}`
of a finite `W ⊆ ℤ³` with the boosts `d`, as an element of `(ℤ[Y])⟦z⟧`. -/
def sawT_Xi (W : Finset Site) (d : Site → ℕ) : (ℤ[X])⟦X⟧ := ∑ S ∈ W.powerset, sawT_wt d S

/-- The rooted polynomial `Ξ_{W,x}(d) = Σ_{x ∈ S ⊆ W} z^{|S|} Y^{Σ_{v ∈ S} d v + e(S)}`. -/
def sawT_XiRoot (W : Finset Site) (d : Site → ℕ) (x : Site) : (ℤ[X])⟦X⟧ :=
  ∑ S ∈ W.powerset.filter (fun S ↦ x ∈ S), sawT_wt d S

/-- The boosts `d + 1_{N(x)}`: one more boost on each of the six lattice neighbours of `x`
(the sites `v` with `v - x ∈ sawT_dirs`, see `sawT_sub_mem_dirs`). -/
def sawT_nb (x : Site) (d : Site → ℕ) : Site → ℕ :=
  fun v ↦ if v - x ∈ sawT_dirs then d v + 1 else d v

/-- The occupation ratio `𝓡_W(x; d) = z Y^{d x} Ξ_{W∖x}(d + 1_{N(x)}) / Ξ_{W∖x}(d)` of the site
`x` in the finite region `W`: the weight of the configurations containing `x` over the weight
of those that do not (`sawT_XiRoot_eq_mul`). -/
def sawT_ratio (W : Finset Site) (d : Site → ℕ) (x : Site) : (ℤ[X])⟦X⟧ :=
  sawT_act (d x) * sawT_Xi (W.erase x) (sawT_nb x d) *
    PowerSeries.invOfUnit (sawT_Xi (W.erase x) d) 1

/-! ### First properties -/

/-- The boosted function in terms of the multiplicity of `v - x` in the list of steps. -/
theorem sawT_nb_apply (x : Site) (d : Site → ℕ) (v : Site) :
    sawT_nb x d v = d v + sawT_dirs.count (v - x) := by
  rw [sawT_nb, sawT_dirs_count_eq]
  by_cases h : v - x ∈ sawT_dirs <;> simp only [h, ↓reduceIte, add_zero]

/-- The weight of `S` only reads the boosts on `S`. -/
theorem sawT_wt_congr {d e : Site → ℕ} {S : Finset Site} (h : ∀ v ∈ S, d v = e v) :
    sawT_wt d S = sawT_wt e S := by
  rw [sawT_wt, sawT_wt, Finset.sum_congr rfl h]

/-- `Ξ_W(d)` only reads the boosts on `W`. -/
theorem sawT_Xi_congr {W : Finset Site} {d e : Site → ℕ} (h : ∀ v ∈ W, d v = e v) :
    sawT_Xi W d = sawT_Xi W e :=
  Finset.sum_congr rfl fun _ hS ↦ sawT_wt_congr fun v hv ↦ h v (Finset.mem_powerset.1 hS hv)

/-- The empty set has weight one. -/
theorem sawT_wt_empty (d : Site → ℕ) : sawT_wt d ∅ = 1 := by
  simp [sawT_wt, bonds]

/-- A nonempty set has a weight without constant term. -/
theorem sawT_wt_constantCoeff (d : Site → ℕ) (S : Finset Site) (hS : S ≠ ∅) :
    PowerSeries.constantCoeff (sawT_wt d S) = 0 := by
  rw [sawT_wt, map_mul, map_pow, PowerSeries.constantCoeff_X,
    zero_pow (Finset.card_ne_zero.2 (Finset.ne_empty_iff_nonempty.1 hS)), zero_mul]

/-- The constant term of `Ξ_W(d)` is one. -/
theorem sawT_Xi_constantCoeff (W : Finset Site) (d : Site → ℕ) :
    PowerSeries.constantCoeff (sawT_Xi W d) = 1 := by
  rw [sawT_Xi, map_sum, Finset.sum_eq_single ∅]
  · rw [sawT_wt_empty, map_one]
  · exact fun S _ hS ↦ sawT_wt_constantCoeff d S hS
  · exact fun h ↦ absurd (Finset.empty_mem_powerset W) h

/-- `Ξ_W(d) · invOfUnit (Ξ_W(d)) 1 = 1`. -/
theorem sawT_Xi_mul_inv (W : Finset Site) (d : Site → ℕ) :
    sawT_Xi W d * PowerSeries.invOfUnit (sawT_Xi W d) 1 = 1 :=
  PowerSeries.mul_invOfUnit _ 1 (by simp [sawT_Xi_constantCoeff])

/-- The activity of a site with one more boost: `z Y^{k+1} = Y · z Y^k`. -/
theorem sawT_act_succ (k : ℕ) : sawT_act (k + 1) = sawT_Y * sawT_act k := by
  rw [sawT_act, sawT_act, sawT_Y, pow_succ, map_mul]
  ring

/-- The activity `z Y^k` is `Y^k` times the activity `z` of a site without boost. -/
theorem sawT_act_eq (k : ℕ) : sawT_act k = PowerSeries.C ((X : ℤ[X]) ^ k) * sawT_act 0 := by
  rw [sawT_act, sawT_act, pow_zero, map_one, mul_one, mul_comm]

/-! ### Step 1: the split at a site -/

/-- Adding a site `x ∉ S` to `S` multiplies the weight by the activity `z Y^{d x}` of `x` and
boosts the neighbours of `x`: `wt_d(S ∪ {x}) = z Y^{d x} wt_{d + 1_{N(x)}}(S)`. -/
theorem sawT_wt_insert (d : Site → ℕ) (S : Finset Site) (x : Site) (hx : x ∉ S) :
    sawT_wt d (insert x S) = sawT_act (d x) * sawT_wt (sawT_nb x d) S := by
  have e4 : ∑ v ∈ S, sawT_nb x d v = ∑ v ∈ S, d v + ∑ v ∈ S, sawT_dirs.count (v - x) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ sawT_nb_apply x d v
  have e5 : d x + ∑ v ∈ S, d v + ((bonds S).card + ∑ v ∈ S, sawT_dirs.count (v - x)) =
      d x + (∑ v ∈ S, d v + ∑ v ∈ S, sawT_dirs.count (v - x) + (bonds S).card) := by
    ring
  rw [sawT_wt, sawT_wt, sawT_act, Finset.card_insert_of_notMem hx, Finset.sum_insert hx,
    sawT_bonds_insert S x hx, e4, e5, pow_add (X : ℤ[X]), map_mul, pow_succ]
  ring

/-- **Step 1 (first half).** `Ξ_W(d) = Ξ_{W∖x}(d) + Ξ_{W,x}(d)`: the sets without `x` and the
sets with `x`. -/
theorem sawT_Xi_split (W : Finset Site) (d : Site → ℕ) (x : Site) :
    sawT_Xi W d = sawT_Xi (W.erase x) d + sawT_XiRoot W d x := by
  have h := Finset.sum_filter_add_sum_filter_not W.powerset (fun S ↦ x ∈ S) (sawT_wt d)
  have h2 : W.powerset.filter (fun S ↦ x ∉ S) = (W.erase x).powerset := by
    ext S
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset, Finset.subset_erase]
  rw [h2] at h
  rw [sawT_Xi, sawT_Xi, sawT_XiRoot, ← h, add_comm]

/-- **Step 1 (second half).** For `x ∈ W` the rooted polynomial is
`Ξ_{W,x}(d) = z Y^{d x} Ξ_{W∖x}(d + 1_{N(x)})`. -/
theorem sawT_XiRoot_eq (W : Finset Site) (d : Site → ℕ) (x : Site) (hx : x ∈ W) :
    sawT_XiRoot W d x = sawT_act (d x) * sawT_Xi (W.erase x) (sawT_nb x d) := by
  rw [sawT_XiRoot, sawT_Xi, Finset.mul_sum]
  refine Finset.sum_nbij' (fun S ↦ S.erase x) (fun S ↦ insert x S) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    exact Finset.mem_powerset.2 (Finset.erase_subset_erase x hS.1)
  · intro S hS
    rw [Finset.mem_powerset] at hS
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.insert_subset hx (hS.trans (Finset.erase_subset x W)),
      Finset.mem_insert_self x S⟩
  · intro S hS
    exact Finset.insert_erase (Finset.mem_filter.1 hS).2
  · intro S hS
    exact Finset.erase_insert fun h ↦ Finset.notMem_erase x W (Finset.mem_powerset.1 hS h)
  · intro S hS
    rw [← sawT_wt_insert d (S.erase x) x (Finset.notMem_erase x S),
      Finset.insert_erase (Finset.mem_filter.1 hS).2]

/-- **Step 1 (split at a site).** For `x ∈ W`:
`Ξ_W(d) = Ξ_{W∖x}(d) + z Y^{d x} Ξ_{W∖x}(d + 1_{N(x)})`. -/
theorem sawT_Xi_split_act (W : Finset Site) (d : Site → ℕ) (x : Site) (hx : x ∈ W) :
    sawT_Xi W d =
      sawT_Xi (W.erase x) d + sawT_act (d x) * sawT_Xi (W.erase x) (sawT_nb x d) := by
  rw [sawT_Xi_split W d x, sawT_XiRoot_eq W d x hx]

/-! ### Step 2: the occupation ratio -/

/-- The occupation ratio has no constant term. -/
theorem sawT_ratio_constantCoeff (W : Finset Site) (d : Site → ℕ) (x : Site) :
    PowerSeries.constantCoeff (sawT_ratio W d x) = 0 := by
  rw [sawT_ratio, mul_assoc, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    sawT_act_mul_coeff_zero]

/-- The coefficient of `z` of the occupation ratio is `Y^{d x}`. -/
theorem sawT_ratio_coeff_one (W : Finset Site) (d : Site → ℕ) (x : Site) :
    PowerSeries.coeff 1 (sawT_ratio W d x) = (X : ℤ[X]) ^ d x := by
  rw [sawT_ratio, mul_assoc, sawT_act_mul_coeff_one, map_mul, sawT_Xi_constantCoeff,
    PowerSeries.constantCoeff_invOfUnit]
  simp

/-- Clearing the denominator of the occupation ratio:
`Ξ_{W∖x}(d) 𝓡_W(x; d) = z Y^{d x} Ξ_{W∖x}(d + 1_{N(x)})`. -/
theorem sawT_Xi_erase_mul_ratio (W : Finset Site) (d : Site → ℕ) (x : Site) :
    sawT_Xi (W.erase x) d * sawT_ratio W d x =
      sawT_act (d x) * sawT_Xi (W.erase x) (sawT_nb x d) := by
  rw [sawT_ratio, mul_left_comm, sawT_Xi_mul_inv, mul_one]

/-- **Step 2.** For `x ∈ W`: `Ξ_W(d) = Ξ_{W∖x}(d) (1 + 𝓡_W(x; d))`. -/
theorem sawT_Xi_eq_mul (W : Finset Site) (d : Site → ℕ) (x : Site) (hx : x ∈ W) :
    sawT_Xi W d = sawT_Xi (W.erase x) d * (1 + sawT_ratio W d x) := by
  rw [mul_add, mul_one, sawT_Xi_erase_mul_ratio, ← sawT_Xi_split_act W d x hx]

/-- **Step 2.** For `x ∈ W` the rooted polynomial is `Ξ_{W,x}(d) = Ξ_{W∖x}(d) 𝓡_W(x; d)`. -/
theorem sawT_XiRoot_eq_mul (W : Finset Site) (d : Site → ℕ) (x : Site) (hx : x ∈ W) :
    sawT_XiRoot W d x = sawT_Xi (W.erase x) d * sawT_ratio W d x := by
  rw [sawT_Xi_erase_mul_ratio, sawT_XiRoot_eq W d x hx]

/-- **Step 2, division-free.** For `x ∈ W`: `Ξ_{W,x} (1 + 𝓡) = Ξ_W 𝓡`. -/
theorem sawT_root_mul (W : Finset Site) (d : Site → ℕ) (x : Site) (hx : x ∈ W) :
    sawT_XiRoot W d x * (1 + sawT_ratio W d x) = sawT_Xi W d * sawT_ratio W d x := by
  rw [sawT_XiRoot_eq_mul W d x hx, sawT_Xi_eq_mul W d x hx]
  ring

/-- **Step 2, series form.** For `x ∈ W` the rooted polynomial over the polynomial is
`Ξ_{W,x}/Ξ_W = 𝓡/(1 + 𝓡)`, both quotients being products with inverses of series with
constant term one. -/
theorem sawT_root_quot (W : Finset Site) (d : Site → ℕ) (x : Site) (hx : x ∈ W) :
    sawT_XiRoot W d x * PowerSeries.invOfUnit (sawT_Xi W d) 1 =
      sawT_ratio W d x * PowerSeries.invOfUnit (1 + sawT_ratio W d x) 1 := by
  have h1 := sawT_Xi_mul_inv (W.erase x) d
  have h2 := sawT_one_add_mul_inv (sawT_ratio W d x) (sawT_ratio_constantCoeff W d x)
  have h3 : PowerSeries.invOfUnit (sawT_Xi W d) 1 =
      PowerSeries.invOfUnit (sawT_Xi (W.erase x) d) 1 *
        PowerSeries.invOfUnit (1 + sawT_ratio W d x) 1 := by
    refine sawT_inv_unique _ _ (sawT_Xi_constantCoeff W d) ?_
    rw [sawT_Xi_eq_mul W d x hx, mul_mul_mul_comm, h1, h2, mul_one]
  rw [h3, sawT_XiRoot_eq_mul W d x hx, mul_mul_mul_comm, h1, one_mul]

/-! ### Step 3: one boost -/

/-- **Step 3.** For `x ∈ W`, one more boost at `x` gives
`Ξ_W(d + 1_x) = Ξ_{W∖x}(d) (1 + Y 𝓡_W(x; d))`. -/
theorem sawT_Xi_boost_eq_mul (W : Finset Site) (d : Site → ℕ) (x : Site) (hx : x ∈ W) :
    sawT_Xi W (Function.update d x (d x + 1)) =
      sawT_Xi (W.erase x) d * (1 + sawT_Y * sawT_ratio W d x) := by
  have h1 : sawT_Xi (W.erase x) (Function.update d x (d x + 1)) = sawT_Xi (W.erase x) d :=
    sawT_Xi_congr fun v hv ↦ Function.update_of_ne (Finset.ne_of_mem_erase hv) _ _
  have h2 : sawT_Xi (W.erase x) (sawT_nb x (Function.update d x (d x + 1))) =
      sawT_Xi (W.erase x) (sawT_nb x d) := by
    refine sawT_Xi_congr fun v hv ↦ ?_
    rw [sawT_nb, sawT_nb, Function.update_of_ne (Finset.ne_of_mem_erase hv)]
  rw [sawT_Xi_split_act W _ x hx, h1, h2, Function.update_self, sawT_act_succ, mul_add, mul_one,
    mul_left_comm (sawT_Xi (W.erase x) d), sawT_Xi_erase_mul_ratio, mul_assoc]

/-- **Step 3, division-free.** For `x ∈ W`:
`Ξ_W(d + 1_x) (1 + 𝓡_W(x; d)) = Ξ_W(d) (1 + Y 𝓡_W(x; d))`. -/
theorem sawT_boost_mul (W : Finset Site) (d : Site → ℕ) (x : Site) (hx : x ∈ W) :
    sawT_Xi W (Function.update d x (d x + 1)) * (1 + sawT_ratio W d x) =
      sawT_Xi W d * (1 + sawT_Y * sawT_ratio W d x) := by
  rw [sawT_Xi_boost_eq_mul W d x hx, sawT_Xi_eq_mul W d x hx]
  ring

/-- **Step 3 (one boost).** For `x ∈ W`:
`Ξ_W(d + 1_x) = Ξ_W(d) · (1 + Y 𝓡_W(x; d))/(1 + 𝓡_W(x; d))`, the last factor being
`sawT_factor`. -/
theorem sawT_Xi_boost (W : Finset Site) (d : Site → ℕ) (x : Site) (hx : x ∈ W) :
    sawT_Xi W (Function.update d x (d x + 1)) =
      sawT_Xi W d * sawT_factor (sawT_ratio W d x) := by
  rw [sawT_Xi_boost_eq_mul W d x hx, sawT_Xi_eq_mul W d x hx, mul_assoc,
    sawT_factor_spec _ (sawT_ratio_constantCoeff W d x)]

end

end Ising3D
