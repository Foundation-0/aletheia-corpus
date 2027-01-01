import Ising.Shared.Theta.Integrality.Emb

/-!
# Stage C4 (integrality, part 3): the Galois group of `L_N/F₂(y)`

For every odd `c`, the iterated extension of the identity of `F₂(y)` sending the generators
`g_{k+1} = ũ_{k,1}` to `ũ_{k,c}` (`artTowerC4I_seq artTowerC4_s c`) is an `F₂(y)`-automorphism
`ι_c` of `L_N = artTower_Ly n` (`N = 2ⁿ`); it commutes with the Hasse derivatives. This is the
action `u_{n,r} ↦ u_{n,cr}` of Proposition 4.1 of the article, constructed here along the
Artin–Schreier tower from the quadratic relation and the sibling relation of the theta ratios
(`artTowerC4I_seq_recur`).

The `ι_c`, `c` odd with `0 < c < 2^{n+1}`, are pairwise distinct (the theta ratios `ũ_{n,c}` have
distinct orders `(c² - 1)/8` at `y = 0`, `artTowerC4I_U_inj`), so
`|Gal(L_N/F₂(y))| = N = [L_N : F₂(y)]`: the extension is Galois (`artTowerC4I_isGalois`) and every
automorphism is one of the `ι_c` (`artTowerC4I_gal_eq`).
-/

open PowerSeries

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)

/-! ## The generator sequences at a point -/

/-- The theta ratios of level `0` are `1` for every odd index. -/
theorem artTowerC4I_U_zero (g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0) {r : ℤ} (hr : Odd r) :
    thetaTowerU g 0 r = 1 := by
  have h1 := thetaTowerField_U_zero g hg
  rw [Nat.cast_one] at h1
  rw [← h1]
  refine artTower_U_congr g 0 ?_
  obtain ⟨t, rfl⟩ := hr
  norm_num
  rcases Int.emod_two_eq_zero_or_one t with h | h
  · left
    omega
  · right
    omega

/-- The generator sequence `β_0 = 0`, `β_{k+1} = u_{k,c}(g)` of the theta ratios of index `c` at
a point `g`. -/
noncomputable def artTowerC4I_seq (g : (ZMod 2)⟦X⟧) (c : ℤ) : ℕ → Ω
  | 0 => 0
  | k + 1 => thetaTowerU g k c

/-- **The generator recursion at a point**: `β_{k+2}² + β_{k+1} β_{k+2} =
Δ(g)^{4^k} (β_{k+1} + β_k)²` (the quadratic relation of the theta ratios together with the
sibling relation `u_{k,2^{k+1}-c} = u_{k,c} + u_{k-1,c}`). -/
theorem artTowerC4I_seq_recur (g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0) {c : ℤ} (hc : Odd c)
    (k : ℕ) :
    artTowerC4I_seq g c (k + 2) ^ 2 + artTowerC4I_seq g c (k + 1) * artTowerC4I_seq g c (k + 2) =
      HahnSeries.ofPowerSeries ℤ (ZMod 2) (modTwoComp (X * thetaTowerJacobi ^ 8) g) ^ (4 ^ k) *
        (artTowerC4I_seq g c (k + 1) + artTowerC4I_seq g c k) ^ 2 := by
  have h2 := artTowerC4I_two
  have hq := thetaTowerField_U_quadratic g hg k c hc
  have hs : thetaTowerU g k (2 ^ (k + 1) - c) =
      artTowerC4I_seq g c (k + 1) + artTowerC4I_seq g c k := by
    rcases k with _ | k
    · have hodd : Odd ((2 : ℤ) ^ (0 + 1) - c) := by
        rw [pow_one]
        exact Even.sub_odd even_two hc
      rw [artTowerC4I_U_zero g hg hodd]
      show (1 : Ω) = thetaTowerU g 0 c + 0
      rw [artTowerC4I_U_zero g hg hc, add_zero]
    · have hsib := artTower_U_sibling g hg k c
      show thetaTowerU g (k + 1) (2 ^ (k + 2) - c) = thetaTowerU g (k + 1) c + thetaTowerU g k c
      linear_combination hsib - thetaTowerU g (k + 1) c * h2
  show thetaTowerU g (k + 1) c ^ 2 + thetaTowerU g k c * thetaTowerU g (k + 1) c = _
  rw [← hs]
  linear_combination hq - HahnSeries.ofPowerSeries ℤ (ZMod 2)
    (modTwoComp (X * thetaTowerJacobi ^ 8) g) ^ (4 ^ k) * thetaTowerU g k (2 ^ (k + 1) - c) ^ 2 * h2

/-! ## The automorphisms `ι_c` -/

/-- The identity is a ring homomorphism on `F₂(y)` commuting with the Hasse derivatives. -/
theorem artTowerC4I_id_homOn : artTowerC4I_HomOn ⊥ (id : Ω → Ω) :=
  ⟨rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

/-- The sequence `β_{k+1} = ũ_{k,c}` at the `b`-point is an admissible sequence over the
identity of `F₂(y)`. -/
theorem artTowerC4I_seq_b {c : ℤ} (hc : Odd c) :
    artTowerC4I_Seq id (artTowerC4I_seq artTowerC4_s c) where
  base := artTowerC4I_id_homOn
  zero := rfl
  one := artTowerC4I_U_zero _ artTowerC4_s_constantCoeff hc
  ne k := artTower_U_ne_zero _ artTowerC4_s_constantCoeff artTowerC4_s_ne_zero k hc
  recur k := by
    have h := artTowerC4I_seq_recur _ artTowerC4_s_constantCoeff hc k
    rwa [artTowerC4I_delta_b] at h

/-- The map `ι_c` on `L_N` (`N = 2ⁿ`). -/
noncomputable def artTowerC4I_iota (n : ℕ) (c : ℤ) : Ω → Ω :=
  artTowerC4I_emb id (artTowerC4I_seq artTowerC4_s c) n

/-- `ι_c` is a ring homomorphism on `L_N`. -/
theorem artTowerC4I_iota_homOn (n : ℕ) {c : ℤ} (hc : Odd c) :
    artTowerC4I_HomOn (artTower_Ly n) (artTowerC4I_iota n c) :=
  (artTowerC4I_emb_spec (artTowerC4I_seq_b hc) n).1

/-- `ι_c` fixes `F₂(y)`. -/
theorem artTowerC4I_iota_bot (n : ℕ) {c : ℤ} (hc : Odd c) {x : Ω}
    (hx : x ∈ (⊥ : IntermediateField 𝔽 Ω)) : artTowerC4I_iota n c x = x :=
  (artTowerC4I_emb_spec (artTowerC4I_seq_b hc) n).2.1 x hx

/-- `ι_c(ũ_{n,1}) = ũ_{n,c}`. -/
theorem artTowerC4I_iota_gen (n : ℕ) {c : ℤ} (hc : Odd c) :
    artTowerC4I_iota n c (artTowerC4I_g (n + 1)) = thetaTowerU artTowerC4_s n c :=
  (artTowerC4I_emb_spec (artTowerC4I_seq_b hc) n).2.2 (n + 1) le_rfl

/-- `ι_c` maps `L_N` into itself. -/
theorem artTowerC4I_iota_mem (n : ℕ) {c : ℤ} (hc : Odd c) {x : Ω} (hx : x ∈ artTower_Ly n) :
    artTowerC4I_iota n c x ∈ artTower_Ly n :=
  artTowerC4I_emb_mem (fun _ hx ↦ hx) (fun k ↦ artTowerC4_U_mem k hc) n hx

/-- `ι_c` commutes with the Hasse derivatives on `L_N`. -/
theorem artTowerC4I_iota_comm (n : ℕ) {c : ℤ} (hc : Odd c) :
    artTowerC4I_Comm (artTower_Ly n) (artTowerC4I_iota n c) :=
  artTowerC4I_emb_comm (artTowerC4I_seq_b hc) (fun _ _ _ ↦ rfl) n

/-- `ι_c` as an `F₂(y)`-algebra endomorphism of `L_N`. -/
noncomputable def artTowerC4I_iotaAlg (n : ℕ) (c : ℤ) (hc : Odd c) :
    artTower_Ly n →ₐ[𝔽] artTower_Ly n where
  toFun x := ⟨artTowerC4I_iota n c x, artTowerC4I_iota_mem n hc x.2⟩
  map_one' := Subtype.ext (artTowerC4I_iota_homOn n hc).1
  map_mul' x y := Subtype.ext ((artTowerC4I_iota_homOn n hc).2.2 x x.2 y y.2)
  map_zero' := Subtype.ext (artTowerC4I_HomOn_zero (artTowerC4I_iota_homOn n hc))
  map_add' x y := Subtype.ext ((artTowerC4I_iota_homOn n hc).2.1 x x.2 y y.2)
  commutes' r := Subtype.ext
    (artTowerC4I_iota_bot n hc (IntermediateField.algebraMap_mem _ r))

/-- `ι_c` as an `F₂(y)`-automorphism of `L_N`. -/
noncomputable def artTowerC4I_iotaEquiv (n : ℕ) (c : ℤ) (hc : Odd c) :
    artTower_Ly n ≃ₐ[𝔽] artTower_Ly n :=
  AlgEquiv.ofBijective (artTowerC4I_iotaAlg n c hc)
    (Algebra.IsAlgebraic.algHom_bijective _)

/-- The automorphism `ι_c` on elements. -/
theorem artTowerC4I_iotaEquiv_apply (n : ℕ) (c : ℤ) (hc : Odd c) (x : artTower_Ly n) :
    ((artTowerC4I_iotaEquiv n c hc x : artTower_Ly n) : Ω) = artTowerC4I_iota n c x := rfl

/-! ## Distinctness and the order of the Galois group -/

/-- **Distinct theta ratios**: for odd representatives `0 < c, c' < 2^{n+1}`, `ũ_{n,c} = ũ_{n,c'}`
forces `c = c'` (their orders `(c² - 1)/8` at `y = 0` differ). -/
theorem artTowerC4I_U_inj (n : ℕ) {c c' : ℕ} (hc : c ∈ thetaTowerOdd n)
    (hc' : c' ∈ thetaTowerOdd n)
    (h : thetaTowerU artTowerC4_s n c = thetaTowerU artTowerC4_s n c') : c = c' := by
  obtain ⟨hlt, hodd⟩ := (thetaTowerField_mem_odd n c).mp hc
  obtain ⟨hlt', hodd'⟩ := (thetaTowerField_mem_odd n c').mp hc'
  obtain ⟨w, hw1, hw⟩ := thetaTower_order n c hodd hlt
  obtain ⟨w', hw1', hw'⟩ := thetaTower_order n c' hodd' hlt'
  obtain ⟨φ, hφ⟩ := thetaTowerField_exists_hom artTowerC4_s artTowerC4_s_constantCoeff
  have hne : ∀ f : (ZMod 2)⟦X⟧, constantCoeff f ≠ 0 → φ f ≠ 0 := fun f hf ↦ by
    rw [hφ]
    exact thetaTowerField_comp_ne_zero _ artTowerC4_s_constantCoeff f hf
  have hY : φ thetaTowerJacobi ≠ 0 :=
    hne _ (by rw [thetaTowerField_jacobi_constantCoeff]; exact one_ne_zero)
  have hX : φ X ≠ 0 := by
    rw [hφ, modTwoComp, PowerSeries.subst_X
      (HasSubst.of_constantCoeff_zero' artTowerC4_s_constantCoeff)]
    exact fun h0 ↦ artTowerC4_s_ne_zero (HahnSeries.ofPowerSeries_injective
      (h0.trans (map_zero _).symm))
  have h' : φ (thetaTowerLevelTheta n c) = φ (thetaTowerLevelTheta n c') := by
    have := h
    rw [thetaTowerU, thetaTowerU, ← hφ, ← hφ, ← hφ, div_left_inj₀ hY] at this
    exact this
  rw [hw, hw', map_mul, map_mul, map_pow, map_pow] at h'
  -- the exponents agree
  have key : ∀ {e e' : ℕ} {v v' : (ZMod 2)⟦X⟧}, constantCoeff v = 1 →
      φ X ^ e * φ v = φ X ^ e' * φ v' → ¬ e < e' := by
    intro e e' v v' hv heq hlt2
    have h1 : φ v = φ X ^ (e' - e) * φ v' := by
      apply mul_left_cancel₀ (pow_ne_zero e hX)
      rw [heq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt2.le]
    refine hne (v - X ^ (e' - e) * v') ?_ ?_
    · rw [map_sub, map_mul, map_pow, constantCoeff_X, zero_pow (by omega), zero_mul, sub_zero, hv]
      exact one_ne_zero
    · rw [map_sub, map_mul, map_pow, h1, sub_self]
  have he : (c ^ 2 - 1) / 8 = (c' ^ 2 - 1) / 8 := by
    rcases lt_trichotomy ((c ^ 2 - 1) / 8) ((c' ^ 2 - 1) / 8) with hl | hl | hl
    · exact absurd hl (key hw1 h')
    · exact hl
    · exact absurd hl (key hw1' h'.symm)
  obtain ⟨j, hj⟩ := thetaTowerLattice_odd_sq hodd
  obtain ⟨j', hj'⟩ := thetaTowerLattice_odd_sq hodd'
  rw [hj, hj', Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by norm_num),
    Nat.mul_div_cancel_left _ (by norm_num)] at he
  have hsq : c ^ 2 = c' ^ 2 := by rw [hj, hj', he]
  exact Nat.pow_left_injective two_ne_zero hsq

/-- `g_{n+1} ∈ L_N` as an element of the subtype. -/
noncomputable def artTowerC4I_gL (n : ℕ) : artTower_Ly n :=
  ⟨artTowerC4I_g (n + 1), artTowerC4I_g_mem n⟩

/-- The automorphisms `ι_c`, `c` an odd representative of level `n`. -/
noncomputable def artTowerC4I_galMap (n : ℕ) (c : thetaTowerOdd n) :
    artTower_Ly n ≃ₐ[𝔽] artTower_Ly n :=
  artTowerC4I_iotaEquiv n (c : ℕ)
    (by exact_mod_cast ((thetaTowerField_mem_odd n c).mp c.2).2)

/-- The automorphisms `ι_c` are pairwise distinct. -/
theorem artTowerC4I_galMap_injective (n : ℕ) : Function.Injective (artTowerC4I_galMap n) := by
  intro c c' h
  have h1 := congrArg (fun σ : artTower_Ly n ≃ₐ[𝔽] artTower_Ly n ↦
    ((σ (artTowerC4I_gL n) : artTower_Ly n) : Ω)) h
  simp only [artTowerC4I_galMap, artTowerC4I_iotaEquiv_apply, artTowerC4I_gL] at h1
  rw [artTowerC4I_iota_gen _ (by exact_mod_cast ((thetaTowerField_mem_odd n c).mp c.2).2),
    artTowerC4I_iota_gen _ (by exact_mod_cast ((thetaTowerField_mem_odd n c').mp c'.2).2)] at h1
  exact Subtype.ext (artTowerC4I_U_inj n c.2 c'.2 h1)

/-- **`|Gal(L_N/F₂(y))| = N`.** -/
theorem artTowerC4I_card_gal (n : ℕ) :
    Nat.card (artTower_Ly n ≃ₐ[𝔽] artTower_Ly n) = 2 ^ n := by
  have hle : Nat.card (artTower_Ly n ≃ₐ[𝔽] artTower_Ly n) ≤ 2 ^ n := by
    rw [Nat.card_eq_fintype_card, ← (artIndep_S_basis n).1]
    exact AlgEquiv.card_le
  have hge : 2 ^ n ≤ Nat.card (artTower_Ly n ≃ₐ[𝔽] artTower_Ly n) := by
    have := Nat.card_le_card_of_injective _ (artTowerC4I_galMap_injective n)
    rwa [Nat.card_eq_fintype_card, Fintype.card_coe, artTowerC4_odd_card] at this
  omega

/-- **`L_N/F₂(y)` is Galois.** -/
theorem artTowerC4I_isGalois (n : ℕ) : IsGalois 𝔽 (artTower_Ly n) :=
  IsGalois.of_card_aut_eq_finrank _ _ (by rw [artTowerC4I_card_gal, (artIndep_S_basis n).1])

/-- **Every automorphism of `L_N/F₂(y)` is one of the `ι_c`.** -/
theorem artTowerC4I_gal_eq (n : ℕ) (σ : artTower_Ly n ≃ₐ[𝔽] artTower_Ly n) :
    ∃ c : ℤ, Odd c ∧ ∀ x : artTower_Ly n, ((σ x : artTower_Ly n) : Ω) = artTowerC4I_iota n c x := by
  have hbij : Function.Bijective (artTowerC4I_galMap n) := by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨artTowerC4I_galMap_injective n, ?_⟩
    rw [artTowerC4I_card_gal, Nat.card_eq_fintype_card, Fintype.card_coe, artTowerC4_odd_card]
  obtain ⟨c, rfl⟩ := hbij.2 σ
  exact ⟨(c : ℕ), by exact_mod_cast ((thetaTowerField_mem_odd n c).mp c.2).2, fun x ↦ rfl⟩

end Ising3D
