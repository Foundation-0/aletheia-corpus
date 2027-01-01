import Ising.Shared.Theta.Poles.Coord

/-!
# Stage C4 (integrality, part 1): the Artin–Schreier tower in the coordinate `y`

Tools for the integrality of the cleared jets `S_j` (Proposition 6.3 of the article on the cubic
Ising model). The fields `L_N = artTower_Ly n` (`N = 2ⁿ`) are the images of the theta fields
`L_n^{(z)} = thetaTowerField modTwoS n` under the substitution automorphism
`Φ(f) = f(y/(1+y))` (`artTowerC4I_mem_Ly`), so the Artin–Schreier data of the theta tower
(`ArtTowerDegree.lean`) transport to the coordinate `y`:

* `L_{n+1} = L_n ⊕ L_n w_n` with `w_n = Φ(artTower_w n)`, `w_n² + w_n = A_n = Φ(artTower_A n)`
  (`artTowerC4I_repr`, `artTowerC4I_repr_unique`);
* the generators `g_0 = 0`, `g_{k+1} = ũ_{k,1}` (theta ratios at the `b`-point `s̃ = s ∘ φ`),
  with `g_{k+2} = g_{k+1} w_k` and `A_n = b^{4ⁿ} ((g_{n+1} + g_n)/g_{n+1})²`, `b = y(1+y)³`
  (`artTowerC4I_g_w`, `artTowerC4I_A_eq`);
* `L_0 = F₂(y)` and every `L_N` is closed under the Hasse derivatives `D^{[j]}`
  (`artTowerC4I_L_zero`, `artTowerC4I_hasse`).
-/

open PowerSeries

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)

/-- In characteristic two, `2 = 0` in `F₂((y))`. -/
theorem artTowerC4I_two : (2 : Ω) = 0 := by
  have := modTwo_laurent_charP
  exact CharTwo.two_eq_zero

/-! ## The fields `L_N` as images of the theta fields -/

/-- `x ∈ L_N` iff `Φ(x)` lies in the theta field of level `n` (`N = 2ⁿ`). -/
theorem artTowerC4I_mem_Ly (n : ℕ) (x : Ω) :
    x ∈ artTower_Ly n ↔ artTower_PhiL x ∈ thetaTowerField modTwoS n := by
  constructor
  · intro hx
    let WIF : IntermediateField 𝔽 Ω :=
      ((thetaTowerField modTwoS n).toSubfield.comap artTower_PhiL).toIntermediateField
        fun r ↦ ((bot_le : (⊥ : IntermediateField 𝔽 Ω) ≤ thetaTowerField modTwoS n)
          (artTower_PhiL_bot r))
    have hle : artTower_Ly n ≤ WIF := by
      rw [artTower_Ly, modTwoJetField, IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, hi, rfl⟩
      have hD1 : modTwoJet artTower_Uy i ∈ Submodule.span 𝔽
          (Set.range fun j : Fin (2 ^ n) ↦ artTower_PhiL (modTwoJet (modTwoJz ^ 7) j)) :=
        artTower_jet_comp_mem_span (modTwoJz ^ 7) i _ fun k hk ↦
          Submodule.subset_span ⟨⟨k, by have := Set.mem_Iio.mp hi; omega⟩, rfl⟩
      have h := artTower_PhiL_span hD1
      show artTower_PhiL (modTwoJet artTower_Uy i) ∈ thetaTowerField modTwoS n
      have hspan : Submodule.span 𝔽 (artTower_PhiL '' Set.range fun j : Fin (2 ^ n) ↦
          artTower_PhiL (modTwoJet (modTwoJz ^ 7) j)) ≤
            Subalgebra.toSubmodule (thetaTowerField modTwoS n).toSubalgebra := by
        rw [Submodule.span_le]
        rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        rw [artTower_PhiL_invol]
        exact (artIndep_jetField_eq n ▸ artTower_jet7_mem _ _ j.2 :
          modTwoJet (modTwoJz ^ 7) j ∈ thetaTowerField modTwoS n)
      exact hspan h
    exact hle hx
  · intro hx
    have h := artTowerC4_PhiL_mem n hx
    rwa [artTower_PhiL_invol] at h

/-- The fields `L_N` increase with `n`. -/
theorem artTowerC4I_mono {k l : ℕ} (h : k ≤ l) : artTower_Ly k ≤ artTower_Ly l :=
  IntermediateField.adjoin.mono _ _ _
    (Set.image_mono (Set.Iio_subset_Iio (Nat.pow_le_pow_right two_pos h)))

/-- `L_N` is finite-dimensional over `F₂(y)`. -/
instance artTowerC4I_findim (n : ℕ) : FiniteDimensional 𝔽 (artTower_Ly n) :=
  Module.finite_of_finrank_pos (by rw [(artIndep_S_basis n).1]; positivity)

/-- `L_1 = F₂(y)`: the field of level `0` has degree one. -/
theorem artTowerC4I_L_zero : artTower_Ly 0 = ⊥ := by
  rw [← IntermediateField.finrank_eq_one_iff, (artIndep_S_basis 0).1, pow_zero]

/-! ## The Artin–Schreier generators in `y` -/

/-- The Artin–Schreier generator `w_n = Φ(artTower_w n)` of `L_{2N}/L_N` in the coordinate `y`. -/
noncomputable def artTowerC4I_w (n : ℕ) : Ω := artTower_PhiL (artTower_w n)

/-- The Artin–Schreier parameter `A_n = Φ(artTower_A n)` in the coordinate `y`. -/
noncomputable def artTowerC4I_A (n : ℕ) : Ω := artTower_PhiL (artTower_A n)

/-- The generators `g_k = Φ(b_k)`: `g_0 = 0`, `g_{k+1} = ũ_{k,1}`. -/
noncomputable def artTowerC4I_g (k : ℕ) : Ω := artTower_PhiL (thetaTowerGen k)

/-- The rational function `b(y) = y(1+y)³` in `F₂((y))`. -/
noncomputable def artTowerC4I_b : Ω := algebraMap 𝔽 Ω (RatFunc.X * (1 + RatFunc.X) ^ 3)

/-- `w_n² + w_n = A_n`. -/
theorem artTowerC4I_w_sq (n : ℕ) : artTowerC4I_w n ^ 2 + artTowerC4I_w n = artTowerC4I_A n := by
  rw [artTowerC4I_w, artTowerC4I_A, ← map_pow, ← map_add, artTower_w_sq]

/-- `A_n ∈ L_N`. -/
theorem artTowerC4I_A_mem (n : ℕ) : artTowerC4I_A n ∈ artTower_Ly n :=
  artTowerC4_PhiL_mem n (artTower_A_mem n)

/-- `w_n ∈ L_{2N}`. -/
theorem artTowerC4I_w_mem (n : ℕ) : artTowerC4I_w n ∈ artTower_Ly (n + 1) :=
  artTowerC4_PhiL_mem (n + 1) (artTower_w_mem n)

/-- Every element of `L_{2N}` is `a + b w_n` with `a, b ∈ L_N`. -/
theorem artTowerC4I_repr (n : ℕ) {x : Ω} (hx : x ∈ artTower_Ly (n + 1)) :
    ∃ a ∈ artTower_Ly n, ∃ b ∈ artTower_Ly n, x = a + b * artTowerC4I_w n := by
  obtain ⟨a, ha, b, hb, e⟩ := artTower_repr n (artTower_PhiL x) ((artTowerC4I_mem_Ly _ _).mp hx)
  refine ⟨artTower_PhiL a, artTowerC4_PhiL_mem n ha, artTower_PhiL b,
    artTowerC4_PhiL_mem n hb, ?_⟩
  rw [artTowerC4I_w, ← map_mul, ← map_add, ← e, artTower_PhiL_invol]

/-- Uniqueness of the representation `a + b w_n`, `a, b ∈ L_N`. -/
theorem artTowerC4I_repr_unique (n : ℕ) {a b : Ω} (ha : a ∈ artTower_Ly n)
    (hb : b ∈ artTower_Ly n) (h : a + b * artTowerC4I_w n = 0) : a = 0 ∧ b = 0 := by
  have h' : artTower_PhiL a + artTower_PhiL b * artTower_w n = 0 := by
    have := congrArg artTower_PhiL h
    rwa [map_add, map_mul, artTowerC4I_w, artTower_PhiL_invol, map_zero] at this
  obtain ⟨h1, h2⟩ := artTower_repr_unique n ((artTowerC4I_mem_Ly _ _).mp ha)
    ((artTowerC4I_mem_Ly _ _).mp hb) h'
  exact ⟨artTower_PhiL_injective (h1.trans (map_zero _).symm),
    artTower_PhiL_injective (h2.trans (map_zero _).symm)⟩

/-- `g_0 = 0`. -/
theorem artTowerC4I_g_zero : artTowerC4I_g 0 = 0 := by
  rw [artTowerC4I_g, show thetaTowerGen 0 = 0 from rfl, map_zero]

/-- `g_{k+1} = ũ_{k,1}`, the theta ratio of level `k` and index `1` at the `b`-point. -/
theorem artTowerC4I_g_succ (k : ℕ) : artTowerC4I_g (k + 1) = thetaTowerU artTowerC4_s k 1 := by
  rw [artTowerC4I_g, thetaTowerField_gen_succ, artTowerC4_U_eq]

/-- `g_{k+1} ≠ 0`. -/
theorem artTowerC4I_g_ne_zero (k : ℕ) : artTowerC4I_g (k + 1) ≠ 0 := by
  intro h
  exact artTower_gen_succ_ne_zero k (artTower_PhiL_injective (h.trans (map_zero _).symm))

/-- `g_{k+1} ∈ L_{2^k}`. -/
theorem artTowerC4I_g_mem (k : ℕ) : artTowerC4I_g (k + 1) ∈ artTower_Ly k := by
  rw [artTowerC4I_g_succ]
  exact artTowerC4_U_mem k odd_one

/-- `g_{k+2} = g_{k+1} w_k`. -/
theorem artTowerC4I_g_w (k : ℕ) :
    artTowerC4I_g (k + 2) = artTowerC4I_g (k + 1) * artTowerC4I_w k := by
  have h := artTowerC4I_g_ne_zero k
  rw [artTowerC4I_w, artTower_w, map_div₀, ← artTowerC4I_g, ← artTowerC4I_g]
  field_simp

/-- `Δ(s̃) = s̃ Θ(s̃)⁸ = b(y)`. -/
theorem artTowerC4I_delta_b :
    HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp (X * thetaTowerJacobi ^ 8) artTowerC4_s) =
      artTowerC4I_b := by
  obtain ⟨φ, hφ⟩ := thetaTowerField_exists_hom artTowerC4_s artTowerC4_s_constantCoeff
  have hX : φ X = HahnSeries.ofPowerSeries ℤ (ZMod 2) artTowerC4_s := by
    rw [hφ, modTwoComp, PowerSeries.subst_X
      (HasSubst.of_constantCoeff_zero' artTowerC4_s_constantCoeff)]
  have h1 : HahnSeries.ofPowerSeries ℤ (ZMod 2)
      (modTwoComp (X * thetaTowerJacobi ^ 8) artTowerC4_s) =
        HahnSeries.ofPowerSeries ℤ (ZMod 2) (artTowerC4_s * artTowerC4_Y ^ 8) := by
    rw [← hφ, map_mul, map_pow, hX, hφ, ← artTowerC4_Y, map_mul, map_pow]
  have h2 : artTowerC4I_b = HahnSeries.ofPowerSeries ℤ (ZMod 2) (X * (1 + X) ^ 3) := by
    rw [map_mul (HahnSeries.ofPowerSeries ℤ (ZMod 2)),
      map_pow (HahnSeries.ofPowerSeries ℤ (ZMod 2)),
      map_add (HahnSeries.ofPowerSeries ℤ (ZMod 2)), map_one (HahnSeries.ofPowerSeries ℤ (ZMod 2)),
      HahnSeries.ofPowerSeries_X, artTowerC4I_b, map_mul, map_pow, map_add, map_one,
      modTwo_algebraMap_X]
  rw [h1, h2, artTowerC4_rel]

/-- `Φ(β) = b(y)`. -/
theorem artTowerC4I_PhiL_beta :
    artTower_PhiL (algebraMap 𝔽 Ω modTwoBeta) = artTowerC4I_b := by
  rw [← thetaTowerField_delta, artTower_PhiL_coe,
    artTowerC4_comp_assoc _ _ _ modTwo_S_spec.2.1 artTower_Phi_constantCoeff, ← artTowerC4_s,
    artTowerC4I_delta_b]

/-- `A_n = b^{4ⁿ} ((g_{n+1} + g_n)/g_{n+1})²`. -/
theorem artTowerC4I_A_eq (n : ℕ) :
    artTowerC4I_A n = artTowerC4I_b ^ (4 ^ n) *
      ((artTowerC4I_g (n + 1) + artTowerC4I_g n) / artTowerC4I_g (n + 1)) ^ 2 := by
  rw [artTowerC4I_A, artTower_A, map_mul, map_pow, map_pow, map_div₀, map_add,
    artTowerC4I_PhiL_beta, ← artTowerC4I_g, ← artTowerC4I_g]

/-! ## Hasse derivatives and Hasse closure -/

/-- The Hasse derivative `D^{[j]} x = [t^j] x(y + t)` of a Laurent series. -/
noncomputable def artTowerC4I_D (j : ℕ) (x : Ω) : Ω := coeff j (modTwoLaurentTaylor x)

/-- `D^{[0]} x = x`. -/
theorem artTowerC4I_D_zero (x : Ω) : artTowerC4I_D 0 x = x := by
  rw [artTowerC4I_D, coeff_zero_eq_constantCoeff_apply, modTwoLaurentTaylor_constantCoeff]

/-- The Hasse-closed subfield of `L` is monotone in `L`. -/
theorem artTowerC4I_hasseSubfield_mono {L M : IntermediateField 𝔽 Ω} (h : L ≤ M) {x : Ω}
    (hx : x ∈ modTwoHasseSubfield L) : x ∈ modTwoHasseSubfield M :=
  fun j ↦ h (hx j)

/-- **Hasse closure of `L_N`**: every element of `L_N` lies in the Hasse-closed subfield, by
induction along the tower (`w_n` is a root of `w² + w + A_n` with `A_n ∈ L_{N}`). -/
theorem artTowerC4I_hasse_sub (n : ℕ) :
    ∀ x ∈ artTower_Ly n, x ∈ modTwoHasseSubfield (artTower_Ly n) := by
  induction n with
  | zero =>
    intro x hx
    rw [artTowerC4I_L_zero] at hx ⊢
    obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.mp hx
    exact modTwo_algebraMap_mem_hasseSubfield _ r
  | succ n ih =>
    intro x hx
    have hle := artTowerC4I_mono (Nat.le_succ n)
    have hlow : ∀ a ∈ artTower_Ly n, a ∈ modTwoHasseSubfield (artTower_Ly (n + 1)) :=
      fun a ha ↦ artTowerC4I_hasseSubfield_mono hle (ih a ha)
    have hw : artTowerC4I_w n ∈ modTwoHasseSubfield (artTower_Ly (n + 1)) := by
      refine modTwo_root_mem_hasseSubfield _ (artTowerC4I_w_mem n) (one_mem _)
        (hlow _ (artTowerC4I_A_mem n)) one_ne_zero ?_
      linear_combination artTowerC4I_w_sq n + artTowerC4I_A n * artTowerC4I_two
    obtain ⟨a, ha, b, hb, rfl⟩ := artTowerC4I_repr n hx
    exact add_mem (hlow a ha) (mul_mem (hlow b hb) hw)

/-- `L_N` is closed under the Hasse derivatives. -/
theorem artTowerC4I_hasse (n : ℕ) {x : Ω} (hx : x ∈ artTower_Ly n) (j : ℕ) :
    artTowerC4I_D j x ∈ artTower_Ly n :=
  artTowerC4I_hasse_sub n x hx j

/-- `F₂(y)` is closed under the Hasse derivatives. -/
theorem artTowerC4I_hasse_bot {x : Ω} (hx : x ∈ (⊥ : IntermediateField 𝔽 Ω)) (j : ℕ) :
    artTowerC4I_D j x ∈ (⊥ : IntermediateField 𝔽 Ω) := by
  rw [← artTowerC4I_L_zero] at hx ⊢
  exact artTowerC4I_hasse 0 hx j

/-- **Leibniz rule** `D^{[j]}(xy) = Σ_{i ≤ j} D^{[i]} x D^{[j-i]} y`. -/
theorem artTowerC4I_D_mul (j : ℕ) (x y : Ω) :
    artTowerC4I_D j (x * y) =
      ∑ i ∈ Finset.range (j + 1), artTowerC4I_D i x * artTowerC4I_D (j - i) y := by
  rw [artTowerC4I_D, map_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ coeff a (modTwoLaurentTaylor x) *
      coeff b (modTwoLaurentTaylor y))]
  rfl

/-- `D^{[j]}` is additive. -/
theorem artTowerC4I_D_add (j : ℕ) (x y : Ω) :
    artTowerC4I_D j (x + y) = artTowerC4I_D j x + artTowerC4I_D j y := by
  rw [artTowerC4I_D, artTowerC4I_D, artTowerC4I_D, map_add, map_add]

/-- **Frobenius rule** in characteristic two: `D^{[j]}(x²) = (D^{[j/2]} x)²` for even `j` and
`0` for odd `j`. -/
theorem artTowerC4I_D_sq (j : ℕ) (x : Ω) :
    artTowerC4I_D j (x ^ 2) = if 2 ∣ j then artTowerC4I_D (j / 2) x ^ 2 else 0 := by
  have := modTwo_laurent_charP
  have h := artTower_coeff_pow_two_pow (modTwoLaurentTaylor x) 1 j
  rw [pow_one] at h
  rw [artTowerC4I_D, map_pow, h, artTowerC4I_D]

end Ising3D
