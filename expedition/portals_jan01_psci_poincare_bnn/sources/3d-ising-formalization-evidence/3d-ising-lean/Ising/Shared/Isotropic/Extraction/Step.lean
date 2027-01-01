import Ising.Shared.Isotropic.Extraction.Ramification

/-!
# The quadratic steps of the theta tower in the coordinate `x`

Complement to `lem:diff` (finite places) in the coordinate `x`: the manuscript's argument "at
each quadratic step the minimal polynomial `T² + u_{m-1,1} T + x^{d²/4} u_{m-1,d-1}²` has a unit
derivative" needs `K_{2d} = K_d(u_{m,1})`, which follows from the adjacent-index identity
(`artTower_U_adj`): `u_r u_{r+2}` is a polynomial over `K_d` in `u_{m,1}` and
`u_{m,2^{m-1}-1} = u_{m,1} + u_{m-1,1}`.

* `combI2_U_mem_K`: `u_{l,r} ∈ K_{2^l}` for every odd `r`;
* `combI2_K_succ`: `K_{2d} = K_d(u_{n+1,1})` (`d = 2ⁿ`, coordinate `x`);
* `combI2_AS_x`: the normalised generator `w = u_{n+1,1}/u_{n,1}` satisfies
  `w² + w = x^{4ⁿ} (u_{n,2^{n+1}-1}/u_{n,1})²`, a parameter in the integral closure of
  `F₂[x, x⁻¹]`, and `K_{2d} = K_d(w)`;
* `combI2_w_mem_R`: in the coordinate `y`, the Artin–Schreier generator `w_n` itself is integral
  over `F₂[y, 1/(y(1+y))]`;
* `combI2_R_decomp`: the integral closure `O_{2N}` of `F₂[y, 1/(y(1+y))]` in `L_{2N}` is
  `O_N ⊕ O_N w_n` (via the involution `w_n ↦ w_n + 1`, `combI2_flipAlg`); with `w_n² + w_n = A_n`
  the relative discriminant of the basis `1, w_n` is `1`, so `O_{2N}/O_N` is unramified.
-/

open PowerSeries

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)
local notation "𝔸" => Polynomial (ZMod 2)

/-- Theta elements of level `l` and any odd index lie in `K_{2^l}`. -/
theorem combI2_U_mem_K (l : ℕ) {r : ℤ} (hr : Odd r) :
    thetaTowerU combI2_q0 l r ∈ thetaTowerField combI2_q0 l := by
  obtain ⟨ρ, hρ, e⟩ := artTower_U_rep combI2_q0 l hr
  rw [e]
  exact IntermediateField.subset_adjoin _ _ ⟨l, le_rfl, ρ, hρ, rfl⟩

/-- **`K_{2d} = K_d(u_{n+1,1})`** in the coordinate `x` (`d = 2ⁿ`). -/
theorem combI2_K_succ (n : ℕ) :
    thetaTowerField combI2_q0 (n + 1) = IntermediateField.adjoin 𝔽
      (insert (thetaTowerU combI2_q0 (n + 1) 1) (thetaTowerField combI2_q0 n : Set Ω)) := by
  obtain ⟨hq0, -, hq0ne⟩ := combI2_q0_spec_aux
  set M := IntermediateField.adjoin 𝔽
    (insert (thetaTowerU combI2_q0 (n + 1) 1) (thetaTowerField combI2_q0 n : Set Ω)) with hM
  have hKM : ∀ x ∈ thetaTowerField combI2_q0 n, x ∈ M := fun x hx ↦
    IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ hx)
  have h1 : thetaTowerU combI2_q0 (n + 1) 1 ∈ M :=
    IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
  refine le_antisymm ?_ ?_
  · rw [thetaTowerField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨l, hl, r, hr, rfl⟩
    rcases Nat.lt_or_ge l (n + 1) with hln | hln
    · exact hKM _ (thetaTower_mono combI2_q0 (by omega)
        (IntermediateField.subset_adjoin _ _ ⟨l, le_rfl, r, hr, rfl⟩))
    obtain rfl : l = n + 1 := by omega
    obtain ⟨hrlt, hrodd⟩ := (thetaTowerField_mem_odd _ r).mp hr
    obtain ⟨t, rfl⟩ := hrodd
    rw [show n + 1 + 1 = n + 2 by ring] at hrlt
    clear hr hl hln
    -- induction along the odd representatives `2t + 1`
    have hlast : thetaTowerU combI2_q0 (n + 1) (2 ^ (n + 2) - 1) ∈ M := by
      have hs := artTower_U_sibling combI2_q0 hq0 n 1
      have e : thetaTowerU combI2_q0 (n + 1) (2 ^ (n + 2) - 1) =
          thetaTowerU combI2_q0 n 1 - thetaTowerU combI2_q0 (n + 1) 1 := by
        rw [← hs]
        ring
      rw [e]
      exact sub_mem (hKM _ (combI2_U_mem_K n odd_one)) h1
    induction t with
    | zero => simpa using h1
    | succ t ih =>
      have ht : 2 * t + 1 < 2 ^ (n + 2) := by omega
      have hu := ih (by omega)
      -- `2t + 2 = 2^k m`, `m` odd, `1 ≤ k ≤ n + 1`
      obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd (n := 2 * t + 2) (by omega)
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · rw [pow_zero, one_mul] at hkm
          exact absurd (hkm ▸ hm) (by rw [Nat.not_odd_iff_even]; exact ⟨t + 1, by ring⟩)
        · exact hk
      have hkn : k ≤ n + 1 := by
        by_contra hcon
        have h2 : 2 ^ (n + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h3 : 2 ^ k ≤ 2 * t + 2 := by
          rw [hkm]
          exact Nat.le_mul_of_pos_right _ hm.pos
        have : 2 * (t + 1) + 1 < 2 ^ (n + 2) := by omega
        omega
      obtain ⟨v, rfl⟩ : ∃ v, k = v + 1 := ⟨k - 1, by omega⟩
      obtain ⟨l', hl'⟩ : ∃ l', n = l' + v := ⟨n - v, by omega⟩
      have hmz : Odd (m : ℤ) := by exact_mod_cast hm
      have hrz : ((2 * t + 1 : ℕ) : ℤ) + 1 = 2 ^ (v + 1) * (m : ℤ) := by
        have : ((2 * t + 2 : ℕ) : ℤ) = ((2 ^ (v + 1) * m : ℕ) : ℤ) := by rw [hkm]
        push_cast at this ⊢
        linarith
      have hadj := artTower_U_adj combI2_q0 hq0 l' v hmz hrz
      rw [combI2_Delta_q0, ← hl'] at hadj
      have hodd1 : Odd ((2 * t + 1 : ℕ) : ℤ) := by exact_mod_cast (⟨t, rfl⟩ : Odd (2 * t + 1))
      have hne := artTower_U_ne_zero combI2_q0 hq0 hq0ne (n + 1) hodd1
      have e2 : (((2 * (t + 1) + 1 : ℕ) : ℤ)) = ((2 * t + 1 : ℕ) : ℤ) + 2 := by push_cast; ring
      have e : thetaTowerU combI2_q0 (n + 1) ((2 * (t + 1) + 1 : ℕ) : ℤ) =
          combI2_x ^ (4 ^ v) *
            (thetaTowerU combI2_q0 l' (m : ℤ) ^ (8 * 4 ^ v) * thetaTowerU combI2_q0 (n + 1) 1 ^ 2 +
              thetaTowerU combI2_q0 l' ((m : ℤ) + 2 ^ (l' + 1)) ^ (8 * 4 ^ v) *
                thetaTowerU combI2_q0 (n + 1) (2 ^ (n + 2) - 1) ^ 2) /
            thetaTowerU combI2_q0 (n + 1) ((2 * t + 1 : ℕ) : ℤ) := by
        rw [eq_div_iff hne, e2, mul_comm, hadj]
      have hb1 : thetaTowerU combI2_q0 l' (m : ℤ) ∈ M :=
        hKM _ (thetaTower_mono combI2_q0 (by omega) (combI2_U_mem_K l' hmz))
      have hb2 : thetaTowerU combI2_q0 l' ((m : ℤ) + 2 ^ (l' + 1)) ∈ M := by
        have hodd : Odd ((m : ℤ) + 2 ^ (l' + 1)) :=
          hmz.add_even (Even.pow_of_ne_zero even_two (by omega))
        exact hKM _ (thetaTower_mono combI2_q0 (by omega) (combI2_U_mem_K l' hodd))
      have hx : combI2_x ∈ M := by
        rw [combI2_x_eq_aux]
        exact IntermediateField.algebraMap_mem _ _
      rw [e]
      exact div_mem (mul_mem (pow_mem hx _) (add_mem (mul_mem (pow_mem hb1 _) (pow_mem h1 _))
        (mul_mem (pow_mem hb2 _) (pow_mem hlast _)))) hu
  · rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | hx)
    · exact combI2_U_mem_K (n + 1) odd_one
    · exact thetaTower_mono combI2_q0 (Nat.le_succ n) hx

/-- **The quadratic steps in `x`, Artin–Schreier form**: with `w = u_{n+1,1}/u_{n,1}`,
`K_{2d} = K_d(w)`, `w² + w = a` with `a = x^{4ⁿ} (u_{n,2^{n+1}-1}/u_{n,1})² ∈ K_d`, and `a` is
integral over `F₂[x, x⁻¹]`. By Hasse's criterion every place of `K_d` not above `x = 0, ∞` is
unramified in `K_{2d}`. -/
theorem combI2_AS_x (n : ℕ) :
    thetaTowerField combI2_q0 (n + 1) = IntermediateField.adjoin 𝔽
      (insert (thetaTowerU combI2_q0 (n + 1) 1 / thetaTowerU combI2_q0 n 1)
        (thetaTowerField combI2_q0 n : Set Ω)) ∧
      (thetaTowerU combI2_q0 (n + 1) 1 / thetaTowerU combI2_q0 n 1) ^ 2 +
          thetaTowerU combI2_q0 (n + 1) 1 / thetaTowerU combI2_q0 n 1 =
        combI2_x ^ 4 ^ n * (thetaTowerU combI2_q0 n (2 ^ (n + 1) - 1) /
          thetaTowerU combI2_q0 n 1) ^ 2 ∧
      combI2_x ^ 4 ^ n * (thetaTowerU combI2_q0 n (2 ^ (n + 1) - 1) /
          thetaTowerU combI2_q0 n 1) ^ 2 ∈ thetaTowerField combI2_q0 n ∧
      combI2_x ^ 4 ^ n * (thetaTowerU combI2_q0 n (2 ^ (n + 1) - 1) /
          thetaTowerU combI2_q0 n 1) ^ 2 ∈ combI2_Rx := by
  obtain ⟨hq, hi1, hi2, hinv⟩ := combI2_diff_AS_x_aux n
  have hu0 := (combI2_U_int n odd_one).2.1
  have hodd : Odd ((2 : ℤ) ^ (n + 1) - 1) :=
    Even.sub_odd (Even.pow_of_ne_zero even_two (by omega)) odd_one
  have hK1 := combI2_U_mem_K n odd_one
  have hK2 := combI2_U_mem_K n hodd
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [combI2_K_succ]
    refine le_antisymm ?_ ?_
    · rw [IntermediateField.adjoin_le_iff]
      rintro x (rfl | hx)
      · have hmem := mul_mem
          (IntermediateField.subset_adjoin 𝔽 (insert (thetaTowerU combI2_q0 (n + 1) 1 /
            thetaTowerU combI2_q0 n 1) (thetaTowerField combI2_q0 n : Set Ω)) (Set.mem_insert _ _))
          (IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ hK1))
        rwa [div_mul_cancel₀ _ hu0] at hmem
      · exact IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ hx)
    · rw [IntermediateField.adjoin_le_iff]
      rintro x (rfl | hx)
      · exact div_mem (IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _))
          (IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ hK1))
      · exact IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ hx)
  · have hv : thetaTowerU combI2_q0 n 1 * (thetaTowerU combI2_q0 n 1)⁻¹ = 1 :=
      mul_inv_cancel₀ hu0
    have h2 := artTowerC4I_two
    simp only [div_eq_mul_inv]
    linear_combination ((thetaTowerU combI2_q0 n 1)⁻¹) ^ 2 * hq +
      (-(thetaTowerU combI2_q0 (n + 1) 1 * (thetaTowerU combI2_q0 n 1)⁻¹)) * hv +
      (-(combI2_x ^ 4 ^ n * thetaTowerU combI2_q0 n (2 ^ (n + 1) - 1) ^ 2 *
        ((thetaTowerU combI2_q0 n 1)⁻¹) ^ 2)) * h2
  · exact mul_mem (pow_mem (combI2_x_mem n) _) (pow_mem (div_mem hK2 hK1) 2)
  · rw [div_eq_mul_inv]
    exact mul_mem (pow_mem (combI2_Rx_of_isIntegral combI2_x_isIntegral) _)
      (pow_mem (mul_mem (combI2_Rx_of_isIntegral hi2) hinv) 2)

/-- **The Artin–Schreier generator of `L_{2d}/L_d` in `y` is integral over
`F₂[y, 1/(y(1+y))]`** (a root of `T² + T + A_n` with `A_n` integral there). -/
theorem combI2_w_mem_R (n : ℕ) : artTowerC4I_w n ∈ artTowerC4I_R :=
  artTowerC4I_R_root (one_mem _) (neg_mem (combI2_diff_AS_y_aux n).2.2.2.2)
    (by linear_combination (combI2_diff_AS_y_aux n).2.2.2.1)

/-! ## The integral closure of `F₂[y, 1/(y(1+y))]` along the tower -/

/-- The identity is a ring homomorphism on any intermediate field. -/
theorem combI2_id_homOn (L : IntermediateField 𝔽 Ω) : artTowerC4I_HomOn L id :=
  ⟨rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

/-- The involution `a + b w_n ↦ a + b (w_n + 1)` of `L_{2N}` is `x ↦ x + b(x)`. -/
theorem combI2_flip_apply (n : ℕ) (x : Ω) :
    artTowerC4I_ext n id (artTowerC4I_w n + 1) x = x + artTowerC4I_cB n x := by
  rw [artTowerC4I_ext, id, id]
  ring

/-- The involution of `L_{2N}` over `L_N` with `w_n ↦ w_n + 1`, as an `F₂(y)`-algebra map. -/
noncomputable def combI2_flipAlg (n : ℕ) : artTower_Ly (n + 1) →ₐ[𝔽] artTower_Ly (n + 1) :=
  have hf : artTowerC4I_HomOn (artTower_Ly (n + 1)) (artTowerC4I_ext n id (artTowerC4I_w n + 1)) :=
    artTowerC4I_ext_homOn n (combI2_id_homOn _) (by
      rw [id, ← artTowerC4I_w_sq]
      linear_combination (artTowerC4I_w n + 1) * artTowerC4I_two)
  { toFun := fun x ↦ ⟨artTowerC4I_ext n id (artTowerC4I_w n + 1) x, by
      rw [combI2_flip_apply]
      exact add_mem x.2 (artTowerC4I_mono (Nat.le_succ n) (artTowerC4I_cB_spec n x.2).1)⟩
    map_one' := Subtype.ext hf.1
    map_mul' := fun x y ↦ Subtype.ext (hf.2.2 x x.2 y y.2)
    map_zero' := Subtype.ext (artTowerC4I_HomOn_zero hf)
    map_add' := fun x y ↦ Subtype.ext (hf.2.1 x x.2 y y.2)
    commutes' := fun r ↦ Subtype.ext (artTowerC4I_ext_of_mem n (combI2_id_homOn _) _
      (IntermediateField.algebraMap_mem _ r)) }

/-- **The integral closure along an Artin–Schreier step**: an element `x ∈ L_{2N}` integral over
`F₂[y, 1/(y(1+y))]` is `a + b w_n` with `a, b ∈ L_N` integral over `F₂[y, 1/(y(1+y))]`
(`b = σ(x) - x` for the involution `σ : w_n ↦ w_n + 1`, and automorphisms preserve `R`). -/
theorem combI2_R_decomp (n : ℕ) {x : Ω} (hx : x ∈ artTower_Ly (n + 1))
    (hxR : x ∈ artTowerC4I_R) :
    ∃ a ∈ artTower_Ly n, a ∈ artTowerC4I_R ∧ ∃ b ∈ artTower_Ly n, b ∈ artTowerC4I_R ∧
      x = a + b * artTowerC4I_w n := by
  set σ := AlgEquiv.ofBijective (combI2_flipAlg n) (Algebra.IsAlgebraic.algHom_bijective _)
  have hσ := artTowerC4I_gal_R (n + 1) σ ⟨x, hx⟩ hxR
  have e : ((σ ⟨x, hx⟩ : artTower_Ly (n + 1)) : Ω) = x + artTowerC4I_cB n x := by
    show artTowerC4I_ext n id (artTowerC4I_w n + 1) x = _
    exact combI2_flip_apply n x
  rw [e] at hσ
  have hbR : artTowerC4I_cB n x ∈ artTowerC4I_R := by
    have := sub_mem hσ hxR
    rwa [add_sub_cancel_left] at this
  obtain ⟨hb, ha⟩ := artTowerC4I_cB_spec n hx
  exact ⟨_, ha, sub_mem hxR (mul_mem hbR (combI2_w_mem_R n)), _, hb, hbR, by ring⟩

end Ising3D
