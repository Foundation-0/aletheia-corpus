import Ising.Shared.Theta.Valuations.Valuations

/-!
# Stage C3, part 2: the Artin–Schreier tower in the coordinate `y`

The fields `L_N = artTower_Ly n` (`N = 2ⁿ`) of the coordinate `y` are the images of the theta
fields `L_n^{(z)} = thetaTowerField modTwoS n` under the substitution automorphism
`Φ(f) = f(y/(1+y))` (`artTowerC3_mem_Ly`, split out of the proof of `artIndep_S_basis`). Hence the
library's Artin–Schreier data of the theta tower (`ArtTowerDegree.lean`) transport to `y`:

* `artTowerC3_w n = Φ(w_n) ∈ L_{n+1} \ L_n` with `w² + w = A_n := Φ(artTower_A n) ∈ L_n`, and
  every element of `L_{n+1}` is `α + β w`, `α, β ∈ L_n` (`artTowerC3_repr`).
* `Φ(β) = b(y) = y(1+y)³` (`artTowerC3_PhiL_beta`), of degree four.
* The theta product formula `thetaTower_product` and square-root closure give
  `ρ_{m+1} ∈ L_{2^{m+1}}` with `ρ_{m+1}^{2^m} = 1 + 1/w_m` (`artTowerC3_rho_pow`), so that
  `A_{m+1} = (b^{2^{m+1}} ρ_{m+1})^{2^{m+1}}` (`artTowerC3_A_eq_R`): the Artin–Schreier class of
  `A_{m+1}` is represented by `b^{2^{m+1}} ρ_{m+1}`, of pole `4·4^{m+1}` at `y = ∞`.
* The cyclicity input (`artTowerC3_E_wp`): with `E_n = β^{2·4ⁿ}/A_n`, `E_n + A_n ∈ ℘(L_n)`, from
  the identity `E_{n+1} + A_{n+1} = E_n²` (`artTowerC3_E_sq`); and the `w_n`-coordinate of
  `A_{n+1}` is `E_n²` (`artTowerC3_A_succ_coeff`).
-/

open PowerSeries

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)

/-! ## The fields `L_N` as images of the theta fields -/

/-- **`L_N^{(y)} = Φ⁻¹(L_n)`**: `x ∈ L_N` iff `Φ(x)` lies in the theta field of level `n`. -/
theorem artTowerC3_mem_Ly (n : ℕ) (x : Ω) :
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
    have h1 := artTower_PhiL_span (artTower_field_le_span n hx)
    rw [artTower_PhiL_invol] at h1
    have hspan : Submodule.span 𝔽 (artTower_PhiL '' Set.range fun j : Fin (2 ^ n) ↦
        modTwoJet (modTwoJz ^ 7) j) ≤
          Subalgebra.toSubmodule (artTower_Ly n).toSubalgebra := by
      rw [Submodule.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      have h := artTower_jet_comp_mem_span artTower_Uy j
        (Set.range fun k : Fin (2 ^ n) ↦ artTower_PhiL (modTwoJet artTower_Uy k))
        fun k hk ↦ Submodule.subset_span ⟨⟨k, by have := j.2; omega⟩, rfl⟩
      rw [artTower_Uy_comp] at h
      have h' := artTower_PhiL_span h
      have hspan' : Submodule.span 𝔽 (artTower_PhiL '' Set.range fun k : Fin (2 ^ n) ↦
          artTower_PhiL (modTwoJet artTower_Uy k)) ≤
            Subalgebra.toSubmodule (artTower_Ly n).toSubalgebra := by
        rw [Submodule.span_le]
        rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        rw [artTower_PhiL_invol]
        exact IntermediateField.subset_adjoin _ _ ⟨k, k.2, rfl⟩
      exact hspan' h'
    exact hspan h1

/-- The fields `L_N` increase with `n`. -/
theorem artTowerC3_Ly_mono (n : ℕ) : artTower_Ly n ≤ artTower_Ly (n + 1) := fun x hx ↦
  (artTowerC3_mem_Ly _ _).mpr
    (thetaTower_mono modTwoS (Nat.le_succ n) ((artTowerC3_mem_Ly n x).mp hx))

/-- `L_N` is finite-dimensional over `F₂(y)`. -/
instance artTowerC3_finiteDimensional (n : ℕ) : FiniteDimensional 𝔽 (artTower_Ly n) :=
  Module.finite_of_finrank_pos (by rw [(artIndep_S_basis n).1]; positivity)

/-- `Φ(x) ∈ L_N` iff `x` lies in the theta field (`Φ` is an involution). -/
theorem artTowerC3_PhiL_mem_Ly (n : ℕ) {x : Ω} (hx : x ∈ thetaTowerField modTwoS n) :
    artTower_PhiL x ∈ artTower_Ly n :=
  (artTowerC3_mem_Ly n _).mpr (by rwa [artTower_PhiL_invol])

/-! ## The Artin–Schreier generators in `y` -/

/-- The generator `Φ(w_n)` of `L_{N}/L_{N/2}` (`N = 2^{n+1}`) in the coordinate `y`. -/
noncomputable def artTowerC3_w (n : ℕ) : Ω := artTower_PhiL (artTower_w n)

/-- The Artin–Schreier parameter `A_n = Φ(artTower_A n)` in the coordinate `y`. -/
noncomputable def artTowerC3_A (n : ℕ) : Ω := artTower_PhiL (artTower_A n)

/-- `w² + w = A_n`. -/
theorem artTowerC3_w_sq (n : ℕ) : artTowerC3_w n ^ 2 + artTowerC3_w n = artTowerC3_A n := by
  rw [artTowerC3_w, artTowerC3_A, ← map_pow, ← map_add, artTower_w_sq]

/-- `A_n ∈ L_{2ⁿ}`. -/
theorem artTowerC3_A_mem (n : ℕ) : artTowerC3_A n ∈ artTower_Ly n :=
  artTowerC3_PhiL_mem_Ly n (artTower_A_mem n)

/-- `w ∈ L_{2^{n+1}}`. -/
theorem artTowerC3_w_mem (n : ℕ) : artTowerC3_w n ∈ artTower_Ly (n + 1) :=
  artTowerC3_PhiL_mem_Ly (n + 1) (artTower_w_mem n)

/-- `w ∉ L_{2ⁿ}`. -/
theorem artTowerC3_w_not_mem (n : ℕ) : artTowerC3_w n ∉ artTower_Ly n := by
  intro h
  refine artTower_A_not_wp n (artTower_w n) ?_ (artTower_w_sq n)
  have := (artTowerC3_mem_Ly n _).mp h
  rwa [artTowerC3_w, artTower_PhiL_invol] at this

/-- Every element of `L_{2^{n+1}}` is `α + β w` with `α, β ∈ L_{2ⁿ}`. -/
theorem artTowerC3_repr (n : ℕ) {x : Ω} (hx : x ∈ artTower_Ly (n + 1)) :
    ∃ α ∈ artTower_Ly n, ∃ β ∈ artTower_Ly n, x = α + β * artTowerC3_w n := by
  obtain ⟨a, ha, b, hb, e⟩ := artTower_repr n (artTower_PhiL x) ((artTowerC3_mem_Ly _ _).mp hx)
  refine ⟨artTower_PhiL a, artTowerC3_PhiL_mem_Ly n ha, artTower_PhiL b,
    artTowerC3_PhiL_mem_Ly n hb, ?_⟩
  rw [artTowerC3_w, ← map_mul, ← map_add, ← e, artTower_PhiL_invol]

/-! ## The coordinate `x = b(y)` -/

/-- `b(y) = y (1 + y)³ ∈ F₂(y)`. -/
noncomputable def artTowerC3_b : Ω :=
  algebraMap 𝔽 Ω (RatFunc.X * (1 + RatFunc.X) ^ 3)

/-- `Φ(β) = b(y)`: `β = z/(1+z)⁴` at `z = y/(1+y)` is `y(1+y)³` in characteristic two. -/
theorem artTowerC3_PhiL_beta : artTower_PhiL (algebraMap 𝔽 Ω modTwoBeta) = artTowerC3_b := by
  have hY := artTower_PhiL_X
  set Y : Ω := HahnSeries.single (1 : ℤ) (1 : ZMod 2) with hYdef
  have hXY : algebraMap 𝔽 Ω RatFunc.X = Y := modTwo_algebraMap_X
  have h1 : (1 + Y : Ω) ≠ 0 := modTwoJets_one_add_ne_zero
  rw [map_mul, map_inv₀, map_add, map_one, hXY] at hY
  rw [modTwoBeta, artTowerC3_b, map_div₀, map_pow, map_add, map_one, hXY, map_div₀, map_pow,
    map_add, map_one, hY, map_mul, map_pow, map_add, map_one, hXY]
  have h2 : (1 + Y * (1 + Y)⁻¹ : Ω) = (1 + Y)⁻¹ := by
    field_simp
    linear_combination Y * artTowerC3_two
  rw [h2]
  field_simp

/-- `b(y) ≠ 0`. -/
theorem artTowerC3_b_ne_zero : artTowerC3_b ≠ 0 := by
  rw [← artTowerC3_PhiL_beta]
  intro h
  have h' : algebraMap 𝔽 Ω modTwoBeta = 0 :=
    artTower_PhiL_injective (h.trans (map_zero _).symm)
  rw [map_eq_zero_iff _ (algebraMap 𝔽 Ω).injective, modTwoBeta] at h'
  have hX : (RatFunc.X : 𝔽) ≠ 0 := RatFunc.X_ne_zero
  have h1 : (1 + RatFunc.X : 𝔽) ≠ 0 := by
    intro h1
    have := congrArg (algebraMap 𝔽 Ω) h1
    rw [map_add, map_one, modTwo_algebraMap_X, map_zero] at this
    exact modTwoJets_one_add_ne_zero this
  exact div_ne_zero hX (pow_ne_zero 4 h1) h'

/-- `deg b = 4`. -/
theorem artTowerC3_b_intDegree : (RatFunc.X * (1 + RatFunc.X) ^ 3 : 𝔽).intDegree = 4 := by
  have e : (RatFunc.X * (1 + RatFunc.X) ^ 3 : 𝔽) =
      algebraMap (Polynomial (ZMod 2)) 𝔽 (Polynomial.X * (1 + Polynomial.X) ^ 3) := by
    simp [RatFunc.algebraMap_X]
  rw [e, RatFunc.intDegree_polynomial]
  have : (Polynomial.X * (1 + Polynomial.X) ^ 3 : Polynomial (ZMod 2)).natDegree = 4 := by
    rw [add_comm (1 : Polynomial (ZMod 2))]
    compute_degree!
  rw [this]
  norm_num

/-- `V_{L}(b) = -4 [L : F₂(y)]`. -/
theorem artTowerC3_V_b (K : IntermediateField 𝔽 Ω) :
    artTowerC3_V K artTowerC3_b = Module.finrank 𝔽 K * -4 := by
  rw [artTowerC3_b, artTowerC3_V_algebraMap, artTowerC3_b_intDegree]

/-- `b ∈ L` for every intermediate field. -/
theorem artTowerC3_b_mem (K : IntermediateField 𝔽 Ω) : artTowerC3_b ∈ K :=
  IntermediateField.algebraMap_mem K _

/-! ## The root `ρ` and the representative of the Artin–Schreier class -/

/-- Evaluation of a `q`-series at the point `q = s(z)`. -/
noncomputable def artTowerC3_ev (f : (ZMod 2)⟦X⟧) : Ω :=
  HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp f modTwoS)

/-- Evaluation at `s(z)` is a ring homomorphism. -/
theorem artTowerC3_ev_hom : ∃ φ : (ZMod 2)⟦X⟧ →+* Ω, ∀ f, φ f = artTowerC3_ev f :=
  thetaTowerField_exists_hom modTwoS modTwo_S_spec.2.1

/-- `q`-series with nonzero constant term do not vanish at `s(z)`. -/
theorem artTowerC3_ev_ne_zero {f : (ZMod 2)⟦X⟧} (hf : constantCoeff f ≠ 0) :
    artTowerC3_ev f ≠ 0 :=
  thetaTowerField_comp_ne_zero modTwoS modTwo_S_spec.2.1 f hf

/-- `ρ_{m+1}` in the coordinate `z`: `s^{d-1} K_1(s)² / K_{2d-1}(s)²`, `d = 2^{m+1}`. -/
noncomputable def artTowerC3_rhoz (m : ℕ) : Ω :=
  artTowerC3_ev X ^ (2 ^ (m + 1) - 1) * artTowerC3_ev (thetaTowerK (m + 1) ((1 : ℕ) : ℤ)) ^ 2 /
    artTowerC3_ev (thetaTowerK (m + 1) ((2 ^ (m + 2) - 1 : ℕ) : ℤ)) ^ 2

/-- `((4d - 1)² - 1)/8 = (2d - 1) d/2` for `d = 2^{m+1}`. -/
theorem artTowerC3_exp (m : ℕ) : ((2 ^ (m + 2) - 1) ^ 2 - 1) / 8 = (2 ^ (m + 1) - 1) * 2 ^ m := by
  have e1 : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
  have e2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  have hP : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [e1, e2]
  generalize 2 ^ m = P at hP ⊢
  obtain ⟨Q, rfl⟩ : ∃ Q, P = Q + 1 := ⟨P - 1, by omega⟩
  have h1 : 4 * (Q + 1) - 1 = 4 * Q + 3 := by omega
  have h2 : 2 * (Q + 1) - 1 = 2 * Q + 1 := by omega
  rw [h1, h2]
  have h3 : (4 * Q + 3) ^ 2 = (2 * Q + 1) * (Q + 1) * 8 + 1 := by ring
  rw [h3, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by norm_num)]

/-- **The theta product formula for the root**: `ρ_{m+1}^{2^m} = u_{m+1,2d-1}/u_{m+1,1}`. -/
theorem artTowerC3_rhoz_pow (m : ℕ) :
    artTowerC3_rhoz m ^ (2 ^ m) =
      thetaTowerU modTwoS (m + 1) (2 ^ (m + 2) - 1) / thetaTowerU modTwoS (m + 1) 1 := by
  obtain ⟨φ, hφ⟩ := artTowerC3_ev_hom
  have hlt : 1 ≤ 2 ^ (m + 2) := Nat.one_le_two_pow
  have hodd : Odd (2 ^ (m + 2) - 1) := by
    have : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
    exact ⟨2 ^ (m + 1) - 1, by have := Nat.one_le_two_pow (n := m + 1); omega⟩
  have hp1 := thetaTower_product (m + 1) 1 odd_one (Nat.one_lt_two_pow (by omega))
  have hp2 := thetaTower_product (m + 1) (2 ^ (m + 2) - 1) hodd
    (by rw [show m + 1 + 1 = m + 2 from rfl]; omega)
  have e3 : 2 ^ (m + 1 + 1) - (2 ^ (m + 2) - 1) = 1 := by
    rw [show m + 1 + 1 = m + 2 from rfl]; omega
  rw [e3] at hp2
  rw [show m + 1 + 1 = m + 2 from rfl, artTowerC3_exp] at hp1
  have hcast : (((2 ^ (m + 2) - 1 : ℕ)) : ℤ) = 2 ^ (m + 2) - 1 := by
    push_cast [hlt]; ring
  rw [hcast] at hp1
  rw [Nat.cast_one] at hp2
  norm_num at hp2
  have hE : φ modTwoEta ≠ 0 := by
    rw [hφ]; exact artTowerC3_ev_ne_zero (by rw [modTwoBridge_eta_constantCoeff]; norm_num)
  have hK2 : φ (thetaTowerK (m + 1) ((2 ^ (m + 2) - 1 : ℕ) : ℤ)) ≠ 0 := by
    rw [hφ]
    exact artTowerC3_ev_ne_zero (by rw [thetaTowerK, thetaTowerProd_constantCoeff]; norm_num)
  have hJ : φ thetaTowerJacobi ≠ 0 := by
    rw [hφ]
    exact artTowerC3_ev_ne_zero (by rw [thetaTowerField_jacobi_constantCoeff]; norm_num)
  have hU : ∀ r : ℤ, thetaTowerU modTwoS (m + 1) r =
      φ (thetaTowerLevelTheta (m + 1) r) / φ thetaTowerJacobi := by
    intro r; rw [hφ, hφ]; rfl
  rw [hU, hU, div_div_div_cancel_right₀ hJ, hp1, hp2]
  simp only [map_mul, map_pow]
  rw [artTowerC3_rhoz, ← hφ, ← hφ, ← hφ, div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
    show 2 * 2 ^ m = 2 ^ (m + 1) by ring]
  rw [hcast] at hK2
  simp only [hcast]
  field_simp

/-- Iterated square-root closure of the theta fields. -/
theorem artTowerC3_root_mem (n k : ℕ) {x : Ω} (hx : x ^ (2 ^ k) ∈ thetaTowerField modTwoS n) :
    x ∈ thetaTowerField modTwoS n := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    exact ih (thetaTower_sqrt_closed n _ (by rw [← pow_mul, ← pow_succ]; exact hx))

/-- `ρ_{m+1}` lies in the theta field of level `m + 1`. -/
theorem artTowerC3_rhoz_mem (m : ℕ) : artTowerC3_rhoz m ∈ thetaTowerField modTwoS (m + 1) := by
  refine artTowerC3_root_mem (m + 1) m ?_
  rw [artTowerC3_rhoz_pow]
  refine div_mem (artTower_U_mem (m + 1) ?_) (artTower_U_mem (m + 1) odd_one)
  exact ⟨2 ^ (m + 1) - 1, by ring⟩

/-- `ρ_{m+1}` in the coordinate `y`. -/
noncomputable def artTowerC3_rho (m : ℕ) : Ω := artTower_PhiL (artTowerC3_rhoz m)

/-- `ρ_{m+1} ∈ L_{2^{m+1}}`. -/
theorem artTowerC3_rho_mem (m : ℕ) : artTowerC3_rho m ∈ artTower_Ly (m + 1) :=
  artTowerC3_PhiL_mem_Ly (m + 1) (artTowerC3_rhoz_mem m)

/-- `ρ_{m+1}^{2^m} = Φ((b_{m+2} + b_{m+1})/b_{m+2})`. -/
theorem artTowerC3_rho_pow' (m : ℕ) : artTowerC3_rho m ^ (2 ^ m) =
    artTower_PhiL ((thetaTowerGen (m + 1 + 1) + thetaTowerGen (m + 1)) /
      thetaTowerGen (m + 1 + 1)) := by
  rw [artTowerC3_rho, ← map_pow, artTowerC3_rhoz_pow]
  congr 1
  rw [show (2 : ℤ) ^ (m + 2) = 2 ^ (m + 1 + 1) from rfl, thetaTowerField_gen_sibling (m + 1),
    ← thetaTowerField_gen_succ]

/-- `ρ_{m+1}^{2^m} = 1 + 1/w_m`. -/
theorem artTowerC3_rho_pow (m : ℕ) : artTowerC3_rho m ^ (2 ^ m) = 1 + 1 / artTowerC3_w m := by
  rw [artTowerC3_rho_pow', artTowerC3_w, ← map_one artTower_PhiL, ← map_div₀, ← map_add]
  congr 1
  have h1 := artTower_gen_succ_ne_zero m
  have h2 := artTower_gen_succ_ne_zero (m + 1)
  rw [artTower_w]
  field_simp

/-- **The representative**: `A_{m+1} = (b^{2^{m+1}} ρ_{m+1})^{2^{m+1}}`. -/
theorem artTowerC3_A_eq_R (m : ℕ) :
    artTowerC3_A (m + 1) = (artTowerC3_b ^ (2 ^ (m + 1)) * artTowerC3_rho m) ^ (2 ^ (m + 1)) := by
  rw [artTowerC3_A, artTower_A, map_mul, map_pow, map_pow, artTowerC3_PhiL_beta,
    ← artTowerC3_rho_pow', mul_pow, ← pow_mul, ← pow_mul, show 2 ^ m * 2 = 2 ^ (m + 1) by ring,
    show 2 ^ (m + 1) * 2 ^ (m + 1) = 4 ^ (m + 1) by rw [← mul_pow]; norm_num]

/-! ## The cyclicity input -/

/-- `β ≠ 0` in `F₂((z))`. -/
theorem artTowerC3_beta_ne_zero : algebraMap 𝔽 Ω modTwoBeta ≠ 0 := by
  intro h
  apply artTowerC3_b_ne_zero
  rw [← artTowerC3_PhiL_beta, h, map_zero]

/-- `A_n ≠ 0` (it is not of the form `t² + t`). -/
theorem artTowerC3_Az_ne_zero (n : ℕ) : artTower_A n ≠ 0 := fun h ↦
  artTower_A_not_wp n 0 (zero_mem _) (by rw [h]; ring)

/-- `w_n ≠ 0`. -/
theorem artTowerC3_wz_ne_zero (n : ℕ) : artTower_w n ≠ 0 := fun h ↦
  artTowerC3_Az_ne_zero n (by rw [← artTower_w_sq, h]; ring)

/-- `w_n + 1 ≠ 0`. -/
theorem artTowerC3_wz_add_one_ne_zero (n : ℕ) : artTower_w n + 1 ≠ 0 := fun h ↦
  artTowerC3_Az_ne_zero n (by
    have h1 : artTower_w n = 1 := (artTowerC3_eq_of_add_eq_zero h).symm
    rw [← artTower_w_sq, h1]
    linear_combination artTowerC3_two)

/-- `A_{n+1} = β^{4^{n+1}} ((w_n + 1)/w_n)²`. -/
theorem artTowerC3_A_succ_eq (n : ℕ) : artTower_A (n + 1) =
    algebraMap 𝔽 Ω modTwoBeta ^ (4 ^ (n + 1)) * ((artTower_w n + 1) / artTower_w n) ^ 2 := by
  have h1 := artTower_gen_succ_ne_zero n
  have h2 := artTower_gen_succ_ne_zero (n + 1)
  rw [artTower_A, artTower_w]
  congr 2
  field_simp

/-- `E_n = β^{2·4ⁿ}/A_n`. -/
noncomputable def artTowerC3_E (n : ℕ) : Ω := algebraMap 𝔽 Ω modTwoBeta ^ (2 * 4 ^ n) / artTower_A n

/-- **`E_{n+1} + A_{n+1} = E_n²`**. -/
theorem artTowerC3_E_sq (n : ℕ) :
    artTowerC3_E (n + 1) + artTower_A (n + 1) = artTowerC3_E n ^ 2 := by
  have hw := artTowerC3_wz_ne_zero n
  have hw1 := artTowerC3_wz_add_one_ne_zero n
  have hB := artTowerC3_beta_ne_zero
  have hA := artTower_w_sq n
  rw [artTowerC3_E, artTowerC3_E, artTowerC3_A_succ_eq, ← hA]
  set B := algebraMap 𝔽 Ω modTwoBeta
  set w := artTower_w n
  have e1 : B ^ (2 * 4 ^ (n + 1)) = (B ^ (4 ^ n)) ^ 8 := by rw [← pow_mul]; ring_nf
  have e2 : B ^ (4 ^ (n + 1)) = (B ^ (4 ^ n)) ^ 4 := by rw [← pow_mul]; ring_nf
  have e3 : B ^ (2 * 4 ^ n) = (B ^ (4 ^ n)) ^ 2 := by rw [← pow_mul]; ring_nf
  rw [e1, e2, e3]
  have hC : B ^ (4 ^ n) ≠ 0 := pow_ne_zero _ hB
  set C := B ^ (4 ^ n)
  have hww : w ^ 2 + w ≠ 0 := by
    rw [show w ^ 2 + w = w * (w + 1) by ring]; exact mul_ne_zero hw hw1
  field_simp
  linear_combination (w ^ 4 + 2 * w ^ 3 + 3 * w ^ 2 + 2 * w) * artTowerC3_two

/-- `E_n ∈ L_n` (theta field). -/
theorem artTowerC3_E_mem (n : ℕ) : artTowerC3_E n ∈ thetaTowerField modTwoS n :=
  div_mem (pow_mem (IntermediateField.algebraMap_mem _ _) _) (artTower_A_mem n)

/-- **The cyclicity input**: `E_n + A_n = g² + g` for some `g` in the theta field `L_n`. -/
theorem artTowerC3_E_wp (n : ℕ) :
    ∃ g ∈ thetaTowerField modTwoS n, artTowerC3_E n + artTower_A n = g ^ 2 + g := by
  induction n with
  | zero =>
    refine ⟨0, zero_mem _, ?_⟩
    have hA0 : artTower_A 0 = algebraMap 𝔽 Ω modTwoBeta := by
      rw [artTower_A, artTower_gen_one, show thetaTowerGen 0 = 0 by simp [thetaTowerGen]]
      simp
    rw [artTowerC3_E, hA0]
    have hB := artTowerC3_beta_ne_zero
    field_simp
    linear_combination (algebraMap 𝔽 Ω modTwoBeta) ^ 2 * artTowerC3_two
  | succ n ih =>
    obtain ⟨g, hg, hge⟩ := ih
    have hmono := thetaTower_mono modTwoS (Nat.le_succ n)
    refine ⟨artTowerC3_E n + g + artTower_w n, add_mem (add_mem (hmono (artTowerC3_E_mem n))
      (hmono hg)) (artTower_w_mem n), ?_⟩
    rw [artTowerC3_E_sq, artTowerC3_wp_add, artTowerC3_wp_add, ← hge, artTower_w_sq]
    linear_combination (-(artTowerC3_E n) - artTower_A n) * artTowerC3_two

/-- The `L_n`-coordinate `P_n = β^{4^{n+1}} (1 + (A_n + 1)/A_n²)` of `A_{n+1}`. -/
noncomputable def artTowerC3_P (n : ℕ) : Ω :=
  algebraMap 𝔽 Ω modTwoBeta ^ (4 ^ (n + 1)) * (1 + (artTower_A n + 1) / artTower_A n ^ 2)

/-- **The `w_n`-coordinate of `A_{n+1}` is `E_n²`**: `A_{n+1} = P_n + E_n² w_n`. -/
theorem artTowerC3_A_succ_coeff (n : ℕ) :
    artTower_A (n + 1) = artTowerC3_P n + artTowerC3_E n ^ 2 * artTower_w n := by
  have hw := artTowerC3_wz_ne_zero n
  have hw1 := artTowerC3_wz_add_one_ne_zero n
  have hA := artTower_w_sq n
  rw [artTowerC3_A_succ_eq, artTowerC3_P, artTowerC3_E, ← hA]
  set B := algebraMap 𝔽 Ω modTwoBeta
  set w := artTower_w n
  have e2 : B ^ (4 ^ (n + 1)) = (B ^ (4 ^ n)) ^ 4 := by rw [← pow_mul]; ring_nf
  have e3 : B ^ (2 * 4 ^ n) = (B ^ (4 ^ n)) ^ 2 := by rw [← pow_mul]; ring_nf
  rw [e2, e3]
  set C := B ^ (4 ^ n)
  have hww : w ^ 2 + w ≠ 0 := by
    rw [show w ^ 2 + w = w * (w + 1) by ring]; exact mul_ne_zero hw hw1
  field_simp
  linear_combination (C ^ 4 * w * (w + 1) ^ 2) * artTowerC3_two

/-- `P_n ∈ L_n` (theta field). -/
theorem artTowerC3_P_mem (n : ℕ) : artTowerC3_P n ∈ thetaTowerField modTwoS n :=
  mul_mem (pow_mem (IntermediateField.algebraMap_mem _ _) _) (add_mem (one_mem _)
    (div_mem (add_mem (artTower_A_mem n) (one_mem _)) (pow_mem (artTower_A_mem n) 2)))

/-- The cyclicity input in `y`: `Φ(E_n) + A_n ∈ ℘(L_{2ⁿ})`. -/
theorem artTowerC3_Ey_wp (n : ℕ) : ∃ g ∈ artTower_Ly n,
    artTower_PhiL (artTowerC3_E n) + artTowerC3_A n = g ^ 2 + g := by
  obtain ⟨g, hg, hge⟩ := artTowerC3_E_wp n
  exact ⟨artTower_PhiL g, artTowerC3_PhiL_mem_Ly n hg, by
    rw [artTowerC3_A, ← map_add, hge, map_add, map_pow]⟩

/-- `A_{n+1} = Φ(P_n) + Φ(E_n)² w` in `y`. -/
theorem artTowerC3_Ay_succ (n : ℕ) : artTowerC3_A (n + 1) =
    artTower_PhiL (artTowerC3_P n) + artTower_PhiL (artTowerC3_E n) ^ 2 * artTowerC3_w n := by
  rw [artTowerC3_A, artTowerC3_A_succ_coeff, map_add, map_mul, map_pow, artTowerC3_w]

/-- `A_0 = b(y)`. -/
theorem artTowerC3_A_zero : artTowerC3_A 0 = artTowerC3_b := by
  rw [artTowerC3_A, artTower_A, artTower_gen_one, show thetaTowerGen 0 = 0 by simp [thetaTowerGen]]
  simp [artTowerC3_PhiL_beta]

end Ising3D
