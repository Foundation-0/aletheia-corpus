import Ising.PaperII.MagneticField.Activity.GeomDensity

/-!
# Stage ExAO: the parity of the exposed cube coefficients (field:exposed, second clause)

Paper `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`, tex 4122-4126
(inventory J131b, PARITY CLAUSE ONLY, by the orchestrator's decision on the data gate D3): the
coefficient `c_{6ℓ², ℓ³}` of the low-temperature density has the parity of `ℓ`, for every
`ℓ ≥ 1`. The paper states an exact value; only its reduction modulo two is stated here.

Route (paper: "the exposed term comes only from a single cube"): in the cluster representation
`isoFldM_lim` of the coefficients of the formal reduced pressure, the coefficient at the
exponent `(ℓ³, 3ℓ²)` counts the normalised clusters `T₀` with `|T₀| = ℓ³` sites and `6ℓ²` cut
edges (`isoFldM_coeff_w_top`). By the equality case of the droplet inequality
(`exAO_half_eq_iff`) such a cluster is a translate of the cube `[0, ℓ)³`, and the normalisation
(every coordinate has minimum `0`) leaves the cube itself: `exAO_top_cluster`, a statement
about finite sets of sites.

Final statements: `exAO_exposed_parity`, and `exAO_exposed` (support law and parity together,
the plan's locked statement).
-/

set_option autoImplicit false

namespace Ising3D

/-- **The extremal normalised cluster is the cube.** For `ℓ ≥ 1`, the normalised clusters with
`ℓ³` sites and `6ℓ²` cut edges (exponent `(ℓ³, 3ℓ²)` of the weight `μ^{|T|} w^{|∂T|/2}`) form
the singleton `{[0, ℓ)³}`: by the equality case of the droplet inequality such a set is a
translate of a cube, of side `ℓ` by its cardinality, and the normalisation fixes the
translation. -/
theorem exAO_top_cluster (l : ℕ) (hl : 1 ≤ l) :
    (normClusters (l ^ 3)).filter
      (fun T₀ ↦ T₀.Nonempty ∧ isoFldM_expo T₀ = lowT_mono (l ^ 3) (3 * l ^ 2)) =
      {lowT_cube l} := by
  ext T
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hT, hne, hexpo⟩
    have hcard : T.card = l ^ 3 := by
      have h := DFunLike.congr_fun hexpo 0
      rwa [isoFldM_expo_zero, lowTM_mono_zero] at h
    have hhalf : isoFld_half T = 3 * l ^ 2 := by
      have h := DFunLike.congr_fun hexpo 1
      rwa [isoFldM_expo_one, lowTM_mono_one] at h
    obtain ⟨k, a, hk, rfl⟩ := (exAO_half_eq_iff T hne).1 (by rw [hhalf, hcard]; ring)
    rw [Finset.card_image_of_injective _ (add_left_injective a), isoFld_cube_card] at hcard
    have hkl : k = l := Nat.pow_left_injective (by norm_num : (3 : ℕ) ≠ 0) hcard
    subst hkl
    obtain ⟨hsub, hzero⟩ := Finset.mem_filter.1 hT
    have ha : a = 0 := by
      funext d
      have h0 : (0 : Site) + a ∈ (lowT_cube k).image (· + a) :=
        Finset.mem_image_of_mem _ (isoFldG_mem_cube.2 fun d ↦
          ⟨le_rfl, by simp only [Pi.zero_apply]; exact_mod_cast hk⟩)
      have h1 := (mem_box.1 (Finset.mem_powerset.1 hsub h0) d).1
      obtain ⟨x, hx, hxd⟩ := hzero d
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
      have h2 := (isoFldG_mem_cube.1 hc d).1
      simp only [zero_add, Pi.add_apply, Pi.zero_apply] at h1 hxd ⊢
      omega
    rw [ha]
    simp
  · rintro rfl
    refine ⟨isoFldM_cube_mem_normClusters hl, ⟨0, isoFldG_mem_cube.2 fun d ↦
      ⟨le_rfl, by simp only [Pi.zero_apply]; exact_mod_cast hl⟩⟩, ?_⟩
    rw [isoFldM_expo, isoFld_cube_card, isoFld_cube_half]

/-- **Parity of the exposed coefficients** (field:exposed, second clause, reduced modulo two;
paper tex 4124-4126, inventory J131b, parity only): for every `ℓ ≥ 1` the density coefficient
`c_{6ℓ², ℓ³}` is congruent to `ℓ` modulo `2`. Proof: through the cluster representation
`isoFldM_lim` of the library (`isoFldM_coeff_w_top`) and the uniqueness of the extremal
normalised cluster (`exAO_top_cluster`). -/
theorem exAO_exposed_parity (l : ℕ) (hl : 1 ≤ l) :
    ((exAO_c (6 * l ^ 2) (l ^ 3) : ℤ) : ZMod 2) = (l : ZMod 2) := by
  have h1 : 1 ≤ lowT_mono (l ^ 3) (3 * l ^ 2) 0 := by
    rw [lowTM_mono_zero]
    exact Nat.one_le_pow _ _ hl
  have htop : 27 * lowT_mono (l ^ 3) (3 * l ^ 2) 0 ^ 2 = lowT_mono (l ^ 3) (3 * l ^ 2) 1 ^ 3 := by
    rw [lowTM_mono_zero, lowTM_mono_one]
    ring
  have hlim : isoFldM_lim (lowT_mono (l ^ 3) (3 * l ^ 2)) =
      (((normClusters (l ^ 3)).filter fun T₀ ↦
        T₀.Nonempty ∧ isoFldM_expo T₀ = lowT_mono (l ^ 3) (3 * l ^ 2)).card : ℚ) := by
    rw [isoFldM_lim, Finset.sum_congr rfl fun T₀ _ ↦ isoFldM_coeff_w_top T₀ h1 htop,
      Finset.sum_boole, lowTM_mono_zero]
  have hq : ((exAO_c (6 * l ^ 2) (l ^ 3) : ℤ) : ℚ) = ((l ^ 3 : ℕ) : ℚ) := by
    rw [show 6 * l ^ 2 = 2 * (3 * l ^ 2) by ring, exAO_c_two_mul_cast, isoFldM_coeff_freeEnergy,
      hlim, exAO_top_cluster l hl, Finset.card_singleton, Nat.cast_one, mul_one]
  have hz : exAO_c (6 * l ^ 2) (l ^ 3) = ((l ^ 3 : ℕ) : ℤ) := by exact_mod_cast hq
  have h3 : ∀ x : ZMod 2, x ^ 3 = x := by decide
  rw [hz]
  push_cast
  exact h3 _

/-- For odd `ℓ` the density coefficient `c_{6ℓ², ℓ³}` is odd. -/
theorem exAO_exposed_odd (l : ℕ) (hl : Odd l) :
    ((exAO_c (6 * l ^ 2) (l ^ 3) : ℤ) : ZMod 2) = 1 := by
  rw [exAO_exposed_parity l hl.pos]
  exact (ZMod.natCast_eq_one_iff_odd).2 hl

/-- **The exposed coefficients (field:exposed)**, paper tex 4122-4126, plan name
`exAO_exposed`: inventory J131a (support law) and the parity clause of J131b. For the density
coefficients `c_{m,n} = [w^m ζ^n] ρ(w², ζ)`:

* `c_{m,n} = 0` if `m³ < 216 n²`, that is if `m < 6 n^{2/3}`;
* `c_{6ℓ², ℓ³} ≡ ℓ (mod 2)` for every `ℓ ≥ 1`.

The paper's second clause is an exact value; by the orchestrator's decision (data gate D3) only
its parity is stated. -/
theorem exAO_exposed :
    (∀ m n : ℕ, m ^ 3 < 216 * n ^ 2 → exAO_c m n = 0) ∧
      ∀ l : ℕ, 1 ≤ l → ((exAO_c (6 * l ^ 2) (l ^ 3) : ℤ) : ZMod 2) = (l : ZMod 2) :=
  ⟨exAO_support, exAO_exposed_parity⟩

end Ising3D
