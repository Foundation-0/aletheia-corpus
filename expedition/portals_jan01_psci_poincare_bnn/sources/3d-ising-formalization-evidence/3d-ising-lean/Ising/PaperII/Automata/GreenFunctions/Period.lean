import Ising.PaperII.Automata.GreenFunctions.Green

/-!
# Stage AK: periodization of the Green function (Lemma `mod:lem-propagation`, tex l.2360-2401)

For cell representatives `u, v ∈ {0, …, L-1}³` (`(u i).val`),
`[z^k] (G_L)_{(u,α),(v,β)} = ∑_{w ∈ ℤ³} g_{αβ}(v - u + L w; k)` (equation
`mod:eq-periodization`), a sum with finitely many nonzero terms (`cubAK_GL_coeff`). Proof: the
quotient `X_i^L = 1` (`ℤ[ℤ³] → ℤ[(ℤ/L)³]`) followed by the regular representation of the torus
group ring sends `A₀`, `𝒜₁`, `A₀⁻¹` to the block matrices of `A_L(0)`, of the intercell part of
`A_L` and of `A_L(0)⁻¹`; both inverses are geometric series (`cubAK_coeff_inv_geom`), so the ring
homomorphism maps `[z^k] 𝒢` to `[z^k] G_L`.

For `L = 2n + 3` and `k ≤ n` only windings `w ∈ {-1, 0, 1}³` contribute (`cubAK_windings`,
`cubAK_GL_coeff_box`). The periodization holds for every `L ≥ 1`.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-! ### The quotient `X_i^L = 1` and the block regular representation -/

/-- The reduction `ℤ³ → (ℤ/L)³`, `r ↦ (r_i mod L)_i`, as an additive homomorphism. -/
def cubAK_pd_red (L : ℕ) : (Fin 3 → ℤ) →+ InfraSite L where
  toFun r i := (r i : ZMod L)
  map_zero' := by funext i; simp
  map_add' r s := by funext i; simp

/-- A sum over the vertices `(s, γ)` of `𝒟_L` is a double sum over cells and labels. -/
theorem cubAK_pd_sum_vtx (L : ℕ) [NeZero L] (F : cubAK_Vtx L → ℤ) :
    ∑ z : cubAK_Vtx L, F z = ∑ s : InfraSite L, ∑ γ : Fin 18, F (cubAK_cell L s γ) :=
  Fintype.sum_prod_type F

/-- The block regular representation of an `18 × 18` matrix `M` over the torus group ring
`ℤ[(ℤ/L)³]`: the entry from `(u, α)` to `(v, β)` is the coefficient of `X^{v-u}` in `M_{αβ}`. -/
def cubAK_pd_regFun (L : ℕ) (M : Matrix (Fin 18) (Fin 18) (AddMonoidAlgebra ℤ (InfraSite L))) :
    Matrix (cubAK_Vtx L) (cubAK_Vtx L) ℤ :=
  Matrix.of fun x y ↦ (M (cubAK_label x) (cubAK_label y)).coeff (cubAK_site y - cubAK_site x)

/-- The entries of the block regular representation. -/
theorem cubAK_pd_regFun_apply (L : ℕ)
    (M : Matrix (Fin 18) (Fin 18) (AddMonoidAlgebra ℤ (InfraSite L))) (x y : cubAK_Vtx L) :
    cubAK_pd_regFun L M x y =
      (M (cubAK_label x) (cubAK_label y)).coeff (cubAK_site y - cubAK_site x) := rfl

/-- The block regular representation is multiplicative: the convolution over the finite group
`(ℤ/L)³` becomes the matrix product over the cells. -/
theorem cubAK_pd_regFun_mul (L : ℕ) [NeZero L]
    (M N : Matrix (Fin 18) (Fin 18) (AddMonoidAlgebra ℤ (InfraSite L))) :
    cubAK_pd_regFun L (M * N) = cubAK_pd_regFun L M * cubAK_pd_regFun L N := by
  ext x y
  rw [Matrix.mul_apply, cubAK_pd_sum_vtx]
  simp only [cubAK_pd_regFun_apply, Matrix.mul_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_mul_apply_left, cubAK_site_cell,
    cubAK_label_cell]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
  refine (Fintype.sum_equiv (Equiv.addRight (cubAK_site x)) _ _ fun t ↦ ?_)
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  congr 2
  abel

/-- The block regular representation sends the identity to the identity. -/
theorem cubAK_pd_regFun_one (L : ℕ) [NeZero L] :
    cubAK_pd_regFun L 1 = 1 := by
  ext x y
  rw [cubAK_pd_regFun_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases hl : cubAK_label x = cubAK_label y
  · by_cases hs : cubAK_site x = cubAK_site y
    · have hxy : x = y := cubAK_vtx_ext hs hl
      simp [hxy, AddMonoidAlgebra.one_def]
    · have hxy : x ≠ y := fun h ↦ hs (h ▸ rfl)
      have hne : (0 : InfraSite L) ≠ cubAK_site y - cubAK_site x := by
        intro h; exact hs (sub_eq_zero.mp h.symm).symm
      simp [hl, hxy, AddMonoidAlgebra.one_def, hne]
  · have hxy : x ≠ y := fun h ↦ hl (h ▸ rfl)
    simp [hl, hxy]

/-- The block regular representation `M_{18}(ℤ[(ℤ/L)³]) → M_{𝒟_L}(ℤ)` as a ring
homomorphism. -/
noncomputable def cubAK_pd_reg (L : ℕ) [NeZero L] :
    Matrix (Fin 18) (Fin 18) (AddMonoidAlgebra ℤ (InfraSite L)) →+*
      Matrix (cubAK_Vtx L) (cubAK_Vtx L) ℤ where
  toFun := cubAK_pd_regFun L
  map_one' := cubAK_pd_regFun_one L
  map_mul' := cubAK_pd_regFun_mul L
  map_zero' := by ext x y; rfl
  map_add' M N := by ext x y; rfl

/-- The quotient `Λ → ℤ[(ℤ/L)³]` by the relations `X_i^L = 1`. -/
noncomputable def cubAK_pd_quot (L : ℕ) : cubAK_Lau →+* AddMonoidAlgebra ℤ (InfraSite L) :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (cubAK_pd_red L)

/-- The periodization ring homomorphism `M_{18}(Λ) → M_{𝒟_L}(ℤ)`: the quotient `X_i^L = 1`
entrywise, followed by the block regular representation. -/
noncomputable def cubAK_pd_per (L : ℕ) [NeZero L] :
    Matrix (Fin 18) (Fin 18) cubAK_Lau →+* Matrix (cubAK_Vtx L) (cubAK_Vtx L) ℤ :=
  (cubAK_pd_reg L).comp (cubAK_pd_quot L).mapMatrix

/-- The entry from `(u, α)` to `(v, β)` of the periodization of `M` is the sum of the
coefficients of `M_{αβ}` over the displacements congruent to `v - u` modulo `L`. -/
theorem cubAK_pd_per_apply (L : ℕ) [NeZero L] (M : Matrix (Fin 18) (Fin 18) cubAK_Lau)
    (x y : cubAK_Vtx L) :
    cubAK_pd_per L M x y = (Finsupp.mapDomain (cubAK_pd_red L)
      (M (cubAK_label x) (cubAK_label y)).coeff) (cubAK_site y - cubAK_site x) := by
  rfl

/-- The periodization of `A₀` is `A_L(0)`, the block-diagonal copy of `A₀`. -/
theorem cubAK_pd_per_A0 (L : ℕ) [NeZero L] :
    cubAK_pd_per L (cubAK_A0 cubAK_Lau) = cubAK_AL ℤ L 0 := by
  ext x y
  rw [cubAK_AL_apply, ← cubAK_A0_map (Int.castRingHom cubAK_Lau), cubAK_pd_per_apply]
  simp only [Matrix.map_apply, eq_intCast, AddMonoidAlgebra.intCast_def, Int.cast_id,
    AddMonoidAlgebra.coeff_single, Finsupp.mapDomain_single, Finsupp.single_apply, map_zero]
  simp only [ite_self, sub_self, Finset.sum_const_zero, add_zero]
  exact if_congr (by rw [eq_comm, sub_eq_zero, eq_comm]) rfl rfl

/-- The periodization of the matrix unit `X^r E_{ab}`: the entry from `(u, α)` to `(v, β)` is `1`
if `(α, β) = (a, b)` and `r ≡ v - u` modulo `L`, and `0` otherwise. -/
theorem cubAK_pd_per_single (L : ℕ) [NeZero L] (a b : Fin 18) (r : Fin 3 → ℤ)
    (x y : cubAK_Vtx L) :
    cubAK_pd_per L (Matrix.single a b (cubAK_mono r)) x y =
      if cubAK_label x = a ∧ cubAK_label y = b ∧
        cubAK_pd_red L r = cubAK_site y - cubAK_site x then 1 else 0 := by
  rw [cubAK_pd_per_apply, Matrix.single_apply]
  by_cases h : a = cubAK_label x ∧ b = cubAK_label y
  · obtain ⟨rfl, rfl⟩ := h
    simp [cubAK_mono, AddMonoidAlgebra.coeff_single, Finsupp.mapDomain_single,
      Finsupp.single_apply]
  · have hn : ¬(cubAK_label x = a ∧ cubAK_label y = b ∧
        cubAK_pd_red L r = cubAK_site y - cubAK_site x) := fun hc ↦ h ⟨hc.1.symm, hc.2.1.symm⟩
    simp only [h, hn, ↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.mapDomain_zero,
      Finsupp.coe_zero, Pi.zero_apply]

/-- The reduction of the coordinate vector `e_{i+1} ∈ ℤ³` is the torus unit `infraUnit L i`. -/
theorem cubAK_pd_red_unit (L : ℕ) (i : Fin 3) :
    cubAK_pd_red L (cubAK_unit i) = infraUnit L i := by
  funext j
  by_cases h : j = i
  · subst h; simp [cubAK_pd_red, cubAK_unit, infraUnit]
  · simp [cubAK_pd_red, cubAK_unit, infraUnit, h]

/-- The periodization of the intercell part `𝒜₁` of the symbol: `+1` on the oriented intercell
edges `(u, a_i) → (u + e_i, b_i)` and `-1` on their reversals. -/
theorem cubAK_pd_per_A1 (L : ℕ) [NeZero L] (x y : cubAK_Vtx L) :
    cubAK_pd_per L cubAK_A1 x y =
      ∑ i : Fin 3,
        ((if cubAK_label x = cubAK_out i ∧ cubAK_label y = cubAK_in i ∧
            cubAK_site y = cubAK_site x + infraUnit L i then 1 else 0) -
          (if cubAK_label x = cubAK_in i ∧ cubAK_label y = cubAK_out i ∧
            cubAK_site x = cubAK_site y + infraUnit L i then 1 else 0)) := by
  rw [cubAK_A1, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sub, Matrix.sub_apply, cubAK_pd_per_single, cubAK_pd_per_single, map_neg,
    cubAK_pd_red_unit]
  congr 1
  · refine if_congr (and_congr Iff.rfl (and_congr Iff.rfl ?_)) rfl rfl
    rw [eq_sub_iff_add_eq, add_comm, eq_comm]
  · refine if_congr (and_congr Iff.rfl (and_congr Iff.rfl ?_)) rfl rfl
    rw [neg_eq_iff_eq_neg, neg_sub, eq_sub_iff_add_eq, eq_comm, add_comm]

/-- Over `ℤ⟦z⟧`, `A_L(z) = A_L(0) + z A_{1,L}` with `A_{1,L}` the periodization of `𝒜₁`. -/
theorem cubAK_pd_AL_X (L : ℕ) [NeZero L] :
    cubAK_AL (PowerSeries ℤ) L PowerSeries.X =
      (cubAK_AL ℤ L 0).map PowerSeries.C +
        (PowerSeries.X : PowerSeries ℤ) • (cubAK_pd_per L cubAK_A1).map PowerSeries.C := by
  refine Matrix.ext fun x y ↦ ?_
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply, cubAK_AL_apply,
    cubAK_AL_apply, cubAK_pd_per_A1, ← cubAK_A0_map (PowerSeries.C (R := ℤ))]
  simp only [ite_self, sub_self, Finset.sum_const_zero, add_zero, Matrix.map_apply,
    smul_eq_mul, map_sum, map_sub, Finset.mul_sum, mul_sub, mul_ite, mul_one, mul_zero,
    apply_ite PowerSeries.C, map_zero, map_one]

/-- `A₀⁻¹ A₀ = 1` over the Laurent polynomial ring. -/
theorem cubAK_pd_B_mul_A0 : cubAK_B * cubAK_A0 cubAK_Lau = 1 := by
  rw [cubAK_B, ← cubAK_A0_map (Int.castRingHom cubAK_Lau), ← Matrix.map_mul,
    cubAK_A0_inv.2.2.1, Matrix.map_one _ (map_zero _) (map_one _)]

/-- The periodization commutes with the geometric inverse: `[z^k] G_L` is the periodization of
`[z^k] 𝒢 = (-A₀⁻¹ 𝒜₁)^k A₀⁻¹`. -/
theorem cubAK_pd_GL_coeffMat (L : ℕ) [NeZero L] (k : ℕ) :
    (cubAK_GL L).map (PowerSeries.coeff k) =
      cubAK_pd_per L (cubAK_G.map (PowerSeries.coeff k)) := by
  have hB : cubAK_pd_per L cubAK_B * cubAK_AL ℤ L 0 = 1 := by
    rw [← cubAK_pd_per_A0, ← map_mul, cubAK_pd_B_mul_A0, map_one]
  have hG := (cubAK_GL_inv L).2.1
  rw [cubAK_pd_AL_X] at hG
  rw [cubAK_coeff_inv_geom _ _ _ hB _ hG k, cubAK_G_coeff, map_mul, map_pow, map_neg, map_mul]

/-- The coefficient at `d ∈ (ℤ/L)³` of the reduction of `f` is the sum of `f` over the fibre
`{r ∈ ℤ³ : r ≡ d mod L}`. -/
theorem cubAK_pd_mapDomain_apply (L : ℕ) (f : (Fin 3 → ℤ) →₀ ℤ) (d : InfraSite L) :
    Finsupp.mapDomain (cubAK_pd_red L) f d = ∑ᶠ r ∈ {r | cubAK_pd_red L r = d}, f r := by
  classical
  rw [finsum_mem_def, finsum_eq_sum_of_support_subset
    ({r | cubAK_pd_red L r = d}.indicator f) (s := f.support)
    (fun r hr ↦ Finsupp.mem_support_iff.mpr fun h ↦ hr (by simp [Set.indicator_apply, h]))]
  simp only [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.single_apply, Set.indicator_apply,
    Set.mem_ofPred_eq]
  rfl

/-- The windings `w ↦ v - u + L w` (representatives in `{0, …, L-1}`) are injective. -/
theorem cubAK_pd_wind_injective (L : ℕ) [NeZero L] (u v : InfraSite L) :
    Function.Injective fun w : Fin 3 → ℤ ↦ fun i ↦ ((v i).val : ℤ) - (u i).val + L * w i := by
  intro w w2 h
  funext i
  have h1 := congrFun h i
  have hL : (L : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne L
  exact mul_left_cancel₀ hL (by linarith)

/-- The windings `v - u + L w`, `w ∈ ℤ³`, are exactly the displacements `r ≡ v - u` modulo
`L`. -/
theorem cubAK_pd_wind_range (L : ℕ) [NeZero L] (u v : InfraSite L) :
    Set.range (fun w : Fin 3 → ℤ ↦ fun i ↦ ((v i).val : ℤ) - (u i).val + L * w i) =
      {r | cubAK_pd_red L r = v - u} := by
  ext r
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, rfl⟩
    funext i
    simp [cubAK_pd_red]
  · intro h
    have hi : ∀ i, (L : ℤ) ∣ r i - (((v i).val : ℤ) - (u i).val) := by
      intro i
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h1 := congrFun h i
      simp only [cubAK_pd_red, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.sub_apply] at h1
      push_cast
      rw [h1]
      simp
    refine ⟨fun i ↦ (r i - (((v i).val : ℤ) - (u i).val)) / L, ?_⟩
    funext i
    simp only
    rw [Int.mul_ediv_cancel' (hi i)]
    ring

/-- If `0 ≤ a, b < L` and `|w| ≥ 2`, then `|a - b + L w| ≥ 2L - (L - 1) = L + 1`. -/
theorem cubAK_pd_abs_ge (L a b w : ℤ) (ha : 0 ≤ a) (ha2 : a < L) (hb : 0 ≤ b) (hb2 : b < L)
    (hw : 2 ≤ |w|) : L + 1 ≤ |a - b + L * w| := by
  rcases le_abs.mp hw with h | h
  · have h1 : 2 * L ≤ L * w := by nlinarith
    exact (by linarith : L + 1 ≤ a - b + L * w).trans (le_abs_self _)
  · have h1 : 2 * L ≤ L * (-w) := by nlinarith
    exact (by linarith : L + 1 ≤ -(a - b + L * w)).trans (neg_le_abs _)

/-- The `z^k`-coefficient matrix of `P + z Q` (`P, Q` constant in `z`) is `P` for `k = 0`, `Q` for
`k = 1` and `0` otherwise. -/
theorem cubAK_pd_coeff_lin {R : Type*} [CommRing R] {m : Type*} (P Q : Matrix m m R) (k : ℕ) :
    (P.map PowerSeries.C + (PowerSeries.X : PowerSeries R) • Q.map PowerSeries.C).map
        (PowerSeries.coeff k) = (if k = 0 then P else 0) + (if k = 1 then Q else 0) := by
  refine Matrix.ext fun i j ↦ ?_
  rcases k with _ | _ | k <;> simp [PowerSeries.coeff_X]

/-- The symbol is `A₀ + z 𝒜₁` with `A₀` and `𝒜₁` constant in `z`. -/
theorem cubAK_pd_symbol_eq :
    cubAK_symbol = (cubAK_A0 cubAK_Lau).map PowerSeries.C +
      (PowerSeries.X : PowerSeries cubAK_Lau) • cubAK_A1.map PowerSeries.C := by
  rw [cubAK_symbol, cubAK_A0_map]

/-- The periodization maps the coefficient matrices of the symbol to those of `A_L(z)`:
`[z^k] A_L(z)` is the periodization of `[z^k] 𝒜`. -/
theorem cubAK_pd_AL_coeffMat (L : ℕ) [NeZero L] (k : ℕ) :
    (cubAK_AL (PowerSeries ℤ) L PowerSeries.X).map (PowerSeries.coeff k) =
      cubAK_pd_per L (cubAK_symbol.map (PowerSeries.coeff k)) := by
  rw [cubAK_pd_AL_X, cubAK_pd_symbol_eq, cubAK_pd_coeff_lin, cubAK_pd_coeff_lin]
  simp only [map_add, apply_ite (cubAK_pd_per L), map_zero, cubAK_pd_per_A0]

/-- The coefficient of `X^{v-u}` in the reduction modulo `X_i^L = 1` of a Laurent polynomial `f`
is the sum of its coefficients at the windings `v - u + L w`, `w ∈ ℤ³`, finitely many of which
are nonzero. -/
theorem cubAK_pd_fibre (L : ℕ) [NeZero L] (u v : InfraSite L) (f : cubAK_Lau) :
    (Function.support fun w : Fin 3 → ℤ ↦
        f.coeff (fun i ↦ ((v i).val : ℤ) - (u i).val + L * w i)).Finite ∧
      Finsupp.mapDomain (cubAK_pd_red L) f.coeff (v - u) =
        ∑ᶠ w : Fin 3 → ℤ, f.coeff (fun i ↦ ((v i).val : ℤ) - (u i).val + L * w i) := by
  have hinj := cubAK_pd_wind_injective L u v
  constructor
  · have hfin : (Function.support f.coeff).Finite := by
      rw [Finsupp.fun_support_eq]
      exact Finset.finite_toSet _
    exact (hfin.preimage hinj.injOn).subset fun w hw ↦ hw
  · rw [cubAK_pd_mapDomain_apply, ← cubAK_pd_wind_range L u v, finsum_mem_range hinj]

/-- **Displacement convention** (tex l.2349-2352): `A_L(z)` is the periodization of the symbol.
The `z^k`-coefficient of the entry of `A_L(z)` from `(u, α)` to `(v, β)` is the sum over the
windings `w ∈ ℤ³` (finitely many nonzero terms) of the coefficients of `z^k X^{v - u + L w}` in
`𝒜_{αβ}`, for every `L ≥ 1`. -/
theorem cubAK_AL_coeff (L : ℕ) [NeZero L] (u v : InfraSite L) (α β : Fin 18) (k : ℕ) :
    (Function.support fun w : Fin 3 → ℤ ↦
        (PowerSeries.coeff k (cubAK_symbol α β)).coeff
          (fun i ↦ ((v i).val : ℤ) - (u i).val + L * w i)).Finite ∧
      PowerSeries.coeff k
          (cubAK_AL (PowerSeries ℤ) L PowerSeries.X (cubAK_cell L u α) (cubAK_cell L v β)) =
        ∑ᶠ w : Fin 3 → ℤ, (PowerSeries.coeff k (cubAK_symbol α β)).coeff
          (fun i ↦ ((v i).val : ℤ) - (u i).val + L * w i) := by
  have h := congrFun (congrFun (cubAK_pd_AL_coeffMat L k) (cubAK_cell L u α))
    (cubAK_cell L v β)
  rw [Matrix.map_apply, cubAK_pd_per_apply, cubAK_site_cell, cubAK_site_cell] at h
  obtain ⟨h1, h2⟩ := cubAK_pd_fibre L u v (PowerSeries.coeff k (cubAK_symbol α β))
  exact ⟨h1, h.trans h2⟩

/-- **Periodization** (equation `mod:eq-periodization`): for every `L ≥ 1`, cells `u, v` with
representatives `(u i).val, (v i).val ∈ {0, …, L-1}` and labels `α, β`, only finitely many
windings `w ∈ ℤ³` give a nonzero `g_{αβ}(v - u + L w; k)`, and
`[z^k] (G_L)_{(u,α),(v,β)} = ∑_{w ∈ ℤ³} g_{αβ}(v - u + L w; k)`. -/
theorem cubAK_GL_coeff (L : ℕ) [NeZero L] (u v : InfraSite L) (α β : Fin 18) (k : ℕ) :
    (Function.support fun w : Fin 3 → ℤ ↦
        cubAK_g (fun i ↦ ((v i).val : ℤ) - (u i).val + L * w i) k α β).Finite ∧
      PowerSeries.coeff k (cubAK_GL L (cubAK_cell L u α) (cubAK_cell L v β)) =
        ∑ᶠ w : Fin 3 → ℤ, cubAK_g (fun i ↦ ((v i).val : ℤ) - (u i).val + L * w i) k α β := by
  have h := congrFun (congrFun (cubAK_pd_GL_coeffMat L k) (cubAK_cell L u α))
    (cubAK_cell L v β)
  rw [Matrix.map_apply, cubAK_pd_per_apply, cubAK_site_cell, cubAK_site_cell] at h
  obtain ⟨h1, h2⟩ := cubAK_pd_fibre L u v (PowerSeries.coeff k (cubAK_G α β))
  exact ⟨h1, h.trans h2⟩

/-- **Windings** (last assertion of Lemma `mod:lem-propagation`): for `L = 2n + 3` and
`0 ≤ k ≤ n`, a winding `w` with some `|w_i| ≥ 2` contributes nothing. -/
theorem cubAK_windings (n k : ℕ) (hk : k ≤ n) (L : ℕ) [NeZero L] (hL : L = 2 * n + 3)
    (u v : InfraSite L) (α β : Fin 18) (w : Fin 3 → ℤ) (hw : ∃ i, 2 ≤ |w i|) :
    cubAK_g (fun i ↦ ((v i).val : ℤ) - (u i).val + L * w i) k α β = 0 := by
  obtain ⟨i, hi⟩ := hw
  have hv : ((v i).val : ℤ) < L := by exact_mod_cast ZMod.val_lt (v i)
  have hu : ((u i).val : ℤ) < L := by exact_mod_cast ZMod.val_lt (u i)
  have hb := cubAK_pd_abs_ge L (v i).val (u i).val (w i) (Nat.cast_nonneg _) hv
    (Nat.cast_nonneg _) hu hi
  have hsum : |((v i).val : ℤ) - (u i).val + L * w i| ≤
      ∑ j, |((v j).val : ℤ) - (u j).val + L * w j| :=
    Finset.single_le_sum (f := fun j ↦ |((v j).val : ℤ) - (u j).val + L * w j|)
      (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hLk : (k : ℤ) < L + 1 := by
    have hkn : (k : ℤ) ≤ n := by exact_mod_cast hk
    rw [hL]; push_cast; omega
  rw [cubAK_g_eq_zero _ k (by linarith), Matrix.zero_apply]

/-- For `L = 2n + 3` and `k ≤ n` the periodization is a sum over `w ∈ {-1, 0, 1}³`. -/
theorem cubAK_GL_coeff_box (n k : ℕ) (hk : k ≤ n) (L : ℕ) [NeZero L] (hL : L = 2 * n + 3)
    (u v : InfraSite L) (α β : Fin 18) :
    PowerSeries.coeff k (cubAK_GL L (cubAK_cell L u α) (cubAK_cell L v β)) =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Finset.Icc (-1 : ℤ) 1),
        cubAK_g (fun i ↦ ((v i).val : ℤ) - (u i).val + L * w i) k α β := by
  rw [(cubAK_GL_coeff L u v α β k).2]
  refine finsum_eq_sum_of_support_subset _ fun w hw ↦ ?_
  rw [Function.mem_support] at hw
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  by_contra hc
  refine hw (cubAK_windings n k hk L hL u v α β w ⟨i, ?_⟩)
  rw [le_abs]
  omega

end Ising3D
