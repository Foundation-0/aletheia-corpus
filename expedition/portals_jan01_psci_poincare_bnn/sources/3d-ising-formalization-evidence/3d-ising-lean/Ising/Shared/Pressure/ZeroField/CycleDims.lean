import Ising.Shared.Pressure.ZeroField.Definitions
import Ising.Shared.Criticality.InfraredBounds.Torus

/-!
# Zero-field reductions, stage Z4 (homology): dimensions of the cycle spaces of the torus

* `zeroField_cycle_dims`: for the torus `(ℤ/L)³`, `L ≥ 4`, with `N = L³` sites, the cycle space
  `C = ker ∂₁` has dimension `2N + 1`, the space `C_triv = im ∂₂` of null-homologous cycles has
  dimension `2N - 2`, and `C_triv ≤ C` (ZF-CYCLE-v1, dimensions).

## Proof (the mod-2 homology of the cubical 3-torus, `H₁ = F₂³`)

* Coordinates (`L ≥ 3`): `zeroField_dim_coord` identifies the edge vectors with the chains
  `c : InfraSite L × Fin 3 → ZMod 2` (`zeroField_dim_Ch`), `c(x, i)` being the coefficient of
  the bond `s(x, x + e_i)`. The boundary map becomes `zeroField_dim_bd`,
  `(∂c)(v) = Σ_i (c(v, i) + c(v - e_i, i))` (`zeroField_dim_bdry_eq`), a plaquette boundary
  becomes `zeroField_dim_q` (`zeroField_dim_coord_plaqVec`), and `C_triv` becomes
  `zeroField_dim_triv`.
* `zeroField_dim_triv_le_ker`: `∂₁ ∂₂ = 0`.
* `zeroField_dim_finrank_ker`: `dim ker ∂₁ = 3N - (N - 1)`, since the image of `∂₁` is the
  kernel of the augmentation (`zeroField_dim_range_bd`, by the connectivity principle
  `zeroField_dim_induction`).
* `zeroField_dim_cut`: the three cut-plane functionals `φ_i(c) = Σ_{x_i = 0} c(x, i)`; they
  vanish on `C_triv` (`zeroField_dim_triv_le_cut`) and are dual to the winding lines
  `zeroField_dim_line L j 0` through the origin (`zeroField_dim_cut_line`).
* `zeroField_dim_ker_le`: every cycle is a sum of plaquette boundaries plus a combination of
  the three winding lines through the origin. Tools: the push `zeroField_dim_push` (move the
  bonds of direction `i` along direction `j` onto the plane `x_j = 0`), the peeling
  `zeroField_dim_peel` (remove full lines of direction `i`), and the strip
  `zeroField_dim_strip` (parallel winding lines are homologous, `zeroField_dim_line_mem`).
* `zeroField_dim_finrank_triv`: `dim C_triv + 3 = dim C`, by rank-nullity for the cut-plane
  functionals restricted to the cycle space.
-/

open Filter Topology MeasureTheory
open scoped Polynomial

namespace Ising3D

noncomputable section

open Classical

/-! ### Coordinates on the edge vectors -/

/-- Chains in coordinates: `F₂`-valued functions on the oriented bonds `(x, i)`, standing for
the bond `s(x, x + e_i)`. -/
abbrev zeroField_dim_Ch (L : ℕ) : Type := InfraSite L × Fin 3 → ZMod 2

/-- The bijection `(x, i) ↦ s(x, x + e_i)` between oriented bonds and bonds of the torus,
`L ≥ 3`. -/
def zeroField_dim_bondEquiv (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    InfraSite L × Fin 3 ≃ ↥(infraEdges L) :=
  Equiv.ofBijective
    (fun p ↦ ⟨s(p.1, p.1 + infraUnit L p.2), infraEdges_mk_add_mem L p.1 p.2⟩)
    ⟨fun _ _ h ↦ infra_bond_injective L hL (congrArg Subtype.val h), fun e ↦ by
      obtain ⟨p, -, hp⟩ := Finset.mem_image.1 e.2
      exact ⟨p, Subtype.ext hp⟩⟩

/-- The bond of the oriented bond `(x, i)` is `s(x, x + e_i)`. -/
theorem zeroField_dim_bondEquiv_coe (L : ℕ) [NeZero L] (hL : 3 ≤ L) (p : InfraSite L × Fin 3) :
    (zeroField_dim_bondEquiv L hL p : Sym2 (InfraSite L)) = s(p.1, p.1 + infraUnit L p.2) :=
  rfl

/-- The coordinate isomorphism `c ↦ ((x, i) ↦ c(s(x, x + e_i)))` from edge vectors to chains
in coordinates, `L ≥ 3`. -/
def zeroField_dim_coord (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    zeroField_EdgeVec L ≃ₗ[ZMod 2] zeroField_dim_Ch L :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (zeroField_dim_bondEquiv L hL)

/-- The coordinates of an edge vector: `(coord c)(x, i) = c(s(x, x + e_i))`. -/
theorem zeroField_dim_coord_apply (L : ℕ) [NeZero L] (hL : 3 ≤ L) (c : zeroField_EdgeVec L)
    (p : InfraSite L × Fin 3) :
    zeroField_dim_coord L hL c p = c (zeroField_dim_bondEquiv L hL p) :=
  rfl

/-- The boundary map in coordinates: `(∂ c)(v) = Σ_i (c(v, i) + c(v - e_i, i))`. -/
def zeroField_dim_bd (L : ℕ) : zeroField_dim_Ch L →ₗ[ZMod 2] (InfraSite L → ZMod 2) where
  toFun c v := ∑ i, (c (v, i) + c (v - infraUnit L i, i))
  map_add' a b := by
    funext v
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  map_smul' r a := by
    funext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The boundary map in coordinates, evaluated. -/
theorem zeroField_dim_bd_apply (L : ℕ) (c : zeroField_dim_Ch L) (v : InfraSite L) :
    zeroField_dim_bd L c v = ∑ i, (c (v, i) + c (v - infraUnit L i, i)) :=
  rfl

/-- The plaquette boundary in coordinates: the four oriented bonds `(x, i)`, `(x + e_i, j)`,
`(x + e_j, i)`, `(x, j)`. -/
def zeroField_dim_q (L : ℕ) (x : InfraSite L) (i j : Fin 3) : zeroField_dim_Ch L :=
  Pi.single (x, i) 1 + Pi.single (x + infraUnit L i, j) 1 + Pi.single (x + infraUnit L j, i) 1 +
    Pi.single (x, j) 1

/-- The null-homologous chains in coordinates: the span of the plaquette boundaries. -/
def zeroField_dim_triv (L : ℕ) : Submodule (ZMod 2) (zeroField_dim_Ch L) :=
  Submodule.span (ZMod 2)
    (Set.range fun p : zeroField_Plaq L ↦ zeroField_dim_q L p.1 p.2.1.1 p.2.1.2)

/-- In an `F₂`-vector space every vector is its own negative: `a + a = 0`. -/
theorem zeroField_dim_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (a : M) :
    a + a = 0 := by
  have h : (2 : ZMod 2) • a = 0 := by
    rw [show (2 : ZMod 2) = 0 from by decide, zero_smul]
  rwa [two_smul] at h

/-- The boundary map of the torus in coordinates, `L ≥ 3`: the bonds through `v` are the six
distinct bonds `s(v, v + e_i)`, `s(v - e_i, v)`. -/
theorem zeroField_dim_bdry_eq (L : ℕ) [NeZero L] (hL : 3 ≤ L) (c : zeroField_EdgeVec L) :
    zeroField_bdry L c = zeroField_dim_bd L (zeroField_dim_coord L hL c) := by
  funext v
  have h1 : zeroField_bdry L c v =
      ∑ e ∈ Finset.univ.filter (fun e : ↥(infraEdges L) ↦ v ∈ (e : Sym2 _)), c e := rfl
  rw [h1, zeroField_dim_bd_apply, Finset.sum_filter,
    ← Equiv.sum_comp (zeroField_dim_bondEquiv L hL), Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne : infraUnit L i ≠ 0 := infraUnit_ne_zero (by omega) i
  have key : ∀ x : InfraSite L,
      (if v ∈ (zeroField_dim_bondEquiv L hL (x, i) : Sym2 (InfraSite L)) then
        c (zeroField_dim_bondEquiv L hL (x, i)) else 0) =
      (if x = v then c (zeroField_dim_bondEquiv L hL (x, i)) else 0) +
        (if x = v - infraUnit L i then c (zeroField_dim_bondEquiv L hL (x, i)) else 0) := by
    intro x
    simp only [zeroField_dim_bondEquiv_coe, Sym2.mem_iff]
    by_cases hx : x = v
    · subst hx
      have h2 : x ≠ x - infraUnit L i := fun h ↦ hne (sub_eq_self.mp h.symm)
      simp [h2]
    · by_cases hx2 : x = v - infraUnit L i
      · subst hx2
        simp [hne]
      · have h3 : ¬ (v = x ∨ v = x + infraUnit L i) := by
          rintro (h | h)
          · exact hx h.symm
          · exact hx2 (by rw [h]; abel)
        simp [hx, hx2, h3]
  simp only [key, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    zeroField_dim_coord_apply]

/-- The plaquette boundaries in coordinates, `L ≥ 3`. -/
theorem zeroField_dim_coord_plaqVec (L : ℕ) [NeZero L] (hL : 3 ≤ L) (p : zeroField_Plaq L) :
    zeroField_dim_coord L hL (zeroField_plaqVec L p) =
      zeroField_dim_q L p.1 p.2.1.1 p.2.1.2 := by
  obtain ⟨x, ⟨⟨i, j⟩, hij⟩⟩ := p
  have hij' : i ≠ j := ne_of_lt hij
  funext ⟨y, d⟩
  have hb : ∀ (a b : InfraSite L) (k l : Fin 3),
      s(a, a + infraUnit L k) = s(b, b + infraUnit L l) ↔ a = b ∧ k = l := by
    intro a b k l
    constructor
    · intro h
      have := infra_bond_injective L hL (a₁ := (a, k)) (a₂ := (b, l)) h
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  have hi : infraUnit L i ≠ 0 := infraUnit_ne_zero (by omega) i
  have hj : infraUnit L j ≠ 0 := infraUnit_ne_zero (by omega) j
  have h1 : zeroField_dim_coord L hL (zeroField_plaqVec L (x, ⟨(i, j), hij⟩)) (y, d) =
      if s(y, y + infraUnit L d) ∈ zeroField_plaqEdges L x i j then 1 else 0 := rfl
  have h3 : s(x + infraUnit L j, x + infraUnit L i + infraUnit L j) =
      s(x + infraUnit L j, x + infraUnit L j + infraUnit L i) := by
    rw [add_right_comm]
  rw [h1]
  simp only [zeroField_plaqEdges, Finset.mem_insert, Finset.mem_singleton, h3, hb,
    zeroField_dim_q, Pi.add_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases hy : y = x
  · subst hy
    have e1 : y ≠ y + infraUnit L i := fun h ↦ hi (by simpa using h)
    have e2 : y ≠ y + infraUnit L j := fun h ↦ hj (by simpa using h)
    by_cases hd : d = i
    · subst hd
      simp [e1, e2, hij']
    · by_cases hd2 : d = j
      · subst hd2
        simp [e1, e2, hd]
      · simp [hd, hd2]
  · by_cases hd : d = i
    · subst hd
      simp [hy, hij']
    · by_cases hd2 : d = j
      · subst hd2
        simp [hy, hd]
      · simp [hd, hd2]

/-! ### The cycle space in coordinates and its dimension -/

/-- In an `F₂`-vector space `a + b + (b + c) + (d + c) + (a + d) = 0`. -/
theorem zeroField_dim_add_four {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (a b c d : M) :
    a + b + (b + c) + (d + c) + (a + d) = 0 := by
  have h : a + b + (b + c) + (d + c) + (a + d) = (a + a) + (b + b) + (c + c) + (d + d) := by
    abel
  simp only [h, zeroField_dim_add_self]

/-- In an `F₂`-vector space `(a + b) + (a + c) = b + c`. -/
theorem zeroField_dim_add_cancel {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (a b c : M) :
    (a + b) + (a + c) = b + c := by
  have h : (a + b) + (a + c) = (a + a) + (b + c) := by abel
  rw [h, zeroField_dim_add_self, zero_add]

/-- In an `F₂`-vector space `a + s + b + s = a + b`. -/
theorem zeroField_dim_add_mid {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (a s b : M) :
    a + s + b + s = a + b := by
  have h : a + s + b + s = (s + s) + (a + b) := by abel
  rw [h, zeroField_dim_add_self, zero_add]

/-- The boundary of the oriented bond `(x, i)` is `δ_x + δ_{x + e_i}`. -/
theorem zeroField_dim_bd_single (L : ℕ) (x : InfraSite L) (i : Fin 3) :
    zeroField_dim_bd L (Pi.single (x, i) 1) =
      Pi.single x 1 + Pi.single (x + infraUnit L i) 1 := by
  funext v
  rw [zeroField_dim_bd_apply]
  simp only [Pi.single_apply, Prod.mk.injEq, Pi.add_apply]
  rw [Finset.sum_eq_single i]
  · simp [sub_eq_iff_eq_add]
  · intro d _ hd
    simp [hd]
  · simp

/-- The boundary of a plaquette boundary vanishes: `∂₁ ∂₂ = 0`. -/
theorem zeroField_dim_bd_q (L : ℕ) (x : InfraSite L) (i j : Fin 3) :
    zeroField_dim_bd L (zeroField_dim_q L x i j) = 0 := by
  simp only [zeroField_dim_q, map_add, zeroField_dim_bd_single]
  rw [add_right_comm x (infraUnit L j) (infraUnit L i)]
  exact zeroField_dim_add_four _ _ _ _

/-- The null-homologous chains are cycles (coordinates). -/
theorem zeroField_dim_triv_le_ker (L : ℕ) :
    zeroField_dim_triv L ≤ LinearMap.ker (zeroField_dim_bd L) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨p, rfl⟩
  exact LinearMap.mem_ker.2 (zeroField_dim_bd_q L _ _ _)

/-- Every plaquette boundary `q(x; i, j)`, `i ≠ j` (in either order), is null-homologous. -/
theorem zeroField_dim_q_mem (L : ℕ) (x : InfraSite L) {i j : Fin 3} (hij : i ≠ j) :
    zeroField_dim_q L x i j ∈ zeroField_dim_triv L := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact Submodule.subset_span ⟨(x, ⟨(i, j), h⟩), rfl⟩
  · have h1 : zeroField_dim_q L x i j = zeroField_dim_q L x j i := by
      unfold zeroField_dim_q
      abel
    rw [h1]
    exact Submodule.subset_span ⟨(x, ⟨(j, i), h⟩), rfl⟩

/-- **Connectivity of the torus**: a property of sites that holds at the origin and is stable
under the unit steps `x ↦ x + e_i` holds everywhere. -/
theorem zeroField_dim_induction (L : ℕ) [NeZero L] (P : InfraSite L → Prop) (h0 : P 0)
    (hs : ∀ x i, P x → P (x + infraUnit L i)) : ∀ x, P x := by
  have hn : ∀ (n : ℕ) (x : InfraSite L) (i : Fin 3), P x → P (x + n • infraUnit L i) := by
    intro n
    induction n with
    | zero =>
      intro x i hx
      simpa using hx
    | succ n ih =>
      intro x i hx
      rw [succ_nsmul, ← add_assoc]
      exact hs _ i (ih x i hx)
  intro x
  have hx : x = 0 + (x 0).val • infraUnit L 0 + (x 1).val • infraUnit L 1 +
      (x 2).val • infraUnit L 2 := by
    funext k
    have e : ∀ (n : ℕ) (i : Fin 3),
        (n • infraUnit L i) k = if k = i then (n : ZMod L) else 0 := by
      intro n i
      show n • (infraUnit L i k) = _
      by_cases hk : k = i
      · subst hk
        rw [infraUnit_apply_self]
        simp
      · rw [infraUnit_apply_ne L hk]
        simp [hk]
    simp only [Pi.add_apply, e, zero_add, ZMod.natCast_zmod_val]
    fin_cases k <;> simp
  rw [hx]
  exact hn _ _ _ (hn _ _ _ (hn _ _ _ h0))

/-- The augmentation `ε(f) = Σ_v f(v)` on the `0`-chains of the torus. -/
def zeroField_dim_aug (L : ℕ) [NeZero L] : (InfraSite L → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun f := ∑ v, f v
  map_add' a b := by simp [Finset.sum_add_distrib]
  map_smul' r a := by simp [Finset.mul_sum]

/-- The image of the boundary map is the kernel of the augmentation (the torus is
connected). -/
theorem zeroField_dim_range_bd (L : ℕ) [NeZero L] :
    LinearMap.range (zeroField_dim_bd L) = LinearMap.ker (zeroField_dim_aug L) := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    show ∑ v, ∑ i, (c (v, i) + c (v - infraUnit L i, i)) = 0
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h := Equiv.sum_comp (Equiv.subRight (infraUnit L i)) (fun v ↦ c (v, i))
    simp only [Equiv.subRight_apply] at h
    rw [Finset.sum_add_distrib, h]
    exact zeroField_dim_add_self _
  · intro f hf
    have hf' : ∑ v, f v = 0 := hf
    have hP : ∀ x : InfraSite L, (Pi.single x 1 + Pi.single 0 1 : InfraSite L → ZMod 2) ∈
        LinearMap.range (zeroField_dim_bd L) := by
      refine zeroField_dim_induction L _ ?_ ?_
      · rw [zeroField_dim_add_self]
        exact Submodule.zero_mem _
      · intro x i hx
        rw [← zeroField_dim_add_cancel (Pi.single x 1 : InfraSite L → ZMod 2)]
        exact Submodule.add_mem _ ⟨Pi.single (x, i) 1, zeroField_dim_bd_single L x i⟩ hx
    have hsum : f = ∑ x, f x • (Pi.single x 1 + Pi.single 0 1 : InfraSite L → ZMod 2) := by
      funext v
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Pi.single_apply, smul_eq_mul,
        mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      by_cases hv : v = 0
      · simp [hv, hf']
      · simp [hv]
    rw [hsum]
    exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (hP x)

/-- The torus `(ℤ/L)³` has `L³` sites. -/
theorem zeroField_dim_card_site (L : ℕ) [NeZero L] : Fintype.card (InfraSite L) = L ^ 3 := by
  simp [ZMod.card]

/-- The cycle space in coordinates has dimension `3N - (N - 1) = 2N + 1`, `N = L³`. -/
theorem zeroField_dim_finrank_ker (L : ℕ) [NeZero L] :
    Module.finrank (ZMod 2) (LinearMap.ker (zeroField_dim_bd L)) = 2 * L ^ 3 + 1 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (zeroField_dim_bd L)
  have h2 := LinearMap.finrank_range_add_finrank_ker (zeroField_dim_aug L)
  have h3 : LinearMap.range (zeroField_dim_aug L) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun a ↦ ⟨Pi.single 0 a, ?_⟩
    show ∑ v, (Pi.single 0 a : InfraSite L → ZMod 2) v = a
    simp [Pi.single_apply]
  rw [h3, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
    zeroField_dim_card_site] at h2
  rw [zeroField_dim_range_bd, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    zeroField_dim_card_site, Fintype.card_fin] at h1
  generalize L ^ 3 = N at h1 h2 ⊢
  omega

/-! ### The cut-plane functionals and the winding lines -/

/-- The cut-plane functionals `φ_i(c) = Σ_{x : x_i = 0} c(x, i)`, `i ∈ Fin 3`. -/
def zeroField_dim_cut (L : ℕ) [NeZero L] :
    zeroField_dim_Ch L →ₗ[ZMod 2] (Fin 3 → ZMod 2) where
  toFun c i := ∑ x : InfraSite L, if x i = 0 then c (x, i) else 0
  map_add' a b := by
    funext i
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
  map_smul' r a := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp

/-- The cut-plane functionals, evaluated. -/
theorem zeroField_dim_cut_apply (L : ℕ) [NeZero L] (c : zeroField_dim_Ch L) (i : Fin 3) :
    zeroField_dim_cut L c i = ∑ x : InfraSite L, if x i = 0 then c (x, i) else 0 :=
  rfl

/-- `φ_d(δ_(x, i)) = 1` iff `d = i` and `x_i = 0`. -/
theorem zeroField_dim_cut_single (L : ℕ) [NeZero L] (x : InfraSite L) (i d : Fin 3) :
    zeroField_dim_cut L (Pi.single (x, i) 1) d = if d = i ∧ x i = 0 then 1 else 0 := by
  rw [zeroField_dim_cut_apply]
  simp only [Pi.single_apply, Prod.mk.injEq]
  by_cases hd : d = i
  · subst hd
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [hy]
    · simp
  · simp [hd]

/-- The cut-plane functionals vanish on the plaquette boundaries. -/
theorem zeroField_dim_cut_q (L : ℕ) [NeZero L] (x : InfraSite L) {i j : Fin 3} (hij : i ≠ j) :
    zeroField_dim_cut L (zeroField_dim_q L x i j) = 0 := by
  funext d
  have h1 : (x + infraUnit L i) j = x j := by
    rw [Pi.add_apply, infraUnit_apply_ne L (Ne.symm hij), add_zero]
  have h2 : (x + infraUnit L j) i = x i := by
    rw [Pi.add_apply, infraUnit_apply_ne L hij, add_zero]
  simp only [zeroField_dim_q, map_add, Pi.add_apply, zeroField_dim_cut_single, Pi.zero_apply,
    h1, h2]
  rw [add_assoc, zeroField_dim_add_self]

/-- The cut-plane functionals vanish on the null-homologous chains. -/
theorem zeroField_dim_triv_le_cut (L : ℕ) [NeZero L] :
    zeroField_dim_triv L ≤ LinearMap.ker (zeroField_dim_cut L) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨p, rfl⟩
  exact LinearMap.mem_ker.2 (zeroField_dim_cut_q L _ (ne_of_lt p.2.2))

/-- The winding line through `p` in direction `i`: all oriented bonds `(y, i)` with `y` on
the `i`-line of `p`. -/
def zeroField_dim_line (L : ℕ) (i : Fin 3) (p : InfraSite L) : zeroField_dim_Ch L :=
  fun y ↦ if y.2 = i ∧ ∀ k, k ≠ i → y.1 k = p k then 1 else 0

/-- The winding lines are cycles. -/
theorem zeroField_dim_bd_line (L : ℕ) (i : Fin 3) (p : InfraSite L) :
    zeroField_dim_bd L (zeroField_dim_line L i p) = 0 := by
  funext v
  rw [zeroField_dim_bd_apply]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  simp only [zeroField_dim_line]
  by_cases hd : d = i
  · subst hd
    have h : (∀ k, k ≠ d → (v - infraUnit L d) k = p k) ↔ ∀ k, k ≠ d → v k = p k := by
      refine forall_congr' fun k ↦ imp_congr_right fun hk ↦ ?_
      rw [Pi.sub_apply, infraUnit_apply_ne L hk, sub_zero]
    simp only [h]
    exact zeroField_dim_add_self _
  · simp [hd]

/-- `φ_d` of the winding line through the origin in direction `j` is `[d = j]`. -/
theorem zeroField_dim_cut_line (L : ℕ) [NeZero L] (j : Fin 3) :
    zeroField_dim_cut L (zeroField_dim_line L j 0) = Pi.single j 1 := by
  funext d
  rw [zeroField_dim_cut_apply]
  simp only [zeroField_dim_line, Pi.single_apply, Pi.zero_apply]
  by_cases hd : d = j
  · subst hd
    rw [Finset.sum_eq_single 0]
    · simp
    · intro y _ hy
      have h : ¬ (y d = 0 ∧ ∀ k, k ≠ d → y k = 0) := by
        rintro ⟨h1, h2⟩
        refine hy (funext fun k ↦ ?_)
        by_cases hk : k = d
        · rw [hk]
          exact h1
        · exact h2 k hk
      by_cases h1 : y d = 0
      · have h2 : ¬ ∀ k, k ≠ d → y k = 0 := fun h2 ↦ h ⟨h1, h2⟩
        simp [h2]
      · simp [h1]
    · simp
  · simp [hd]

/-! ### Pushing the bonds of one direction onto a coordinate plane -/

/-- Moving a site one step back along direction `j` does not change its `j`-line. -/
theorem zeroField_dim_update_sub (L : ℕ) (x : InfraSite L) (j : Fin 3) (m : ZMod L) :
    Function.update (x - infraUnit L j) j m = Function.update x j m := by
  funext k
  by_cases hk : k = j
  · subst hk
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hk, Function.update_of_ne hk, Pi.sub_apply,
      infraUnit_apply_ne L hk, sub_zero]

/-- For `x_j ≠ 0` the step back along direction `j` lowers the `j`-coordinate by one. -/
theorem zeroField_dim_val_sub (L : ℕ) [NeZero L] (hL : 2 ≤ L) (x : InfraSite L) (j : Fin 3)
    (hx : x j ≠ 0) : ((x - infraUnit L j) j).val = (x j).val - 1 := by
  have hpos : 0 < (x j).val := ZMod.val_pos.2 hx
  have hone : (1 : ZMod L).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  rw [Pi.sub_apply, infraUnit_apply_self, ZMod.val_sub (by rw [hone]; omega), hone]

/-- The tail sums along the `j`-line of `x`:
`g(x) = Σ_{m : (x j).val < m.val} c(x[j ↦ m], i)`. -/
def zeroField_dim_tail (L : ℕ) [NeZero L] (c : zeroField_dim_Ch L) (i j : Fin 3)
    (x : InfraSite L) : ZMod 2 :=
  ∑ m : ZMod L, if (x j).val < m.val then c (Function.update x j m, i) else 0

/-- Telescoping of the tail sums: `g(x) + g(x - e_j) = c(x, i)` for `x_j ≠ 0`. -/
theorem zeroField_dim_tail_add (L : ℕ) [NeZero L] (hL : 2 ≤ L) (c : zeroField_dim_Ch L)
    (i j : Fin 3) (x : InfraSite L) (hx : x j ≠ 0) :
    zeroField_dim_tail L c i j x + zeroField_dim_tail L c i j (x - infraUnit L j) =
      c (x, i) := by
  unfold zeroField_dim_tail
  have hpos : 0 < (x j).val := ZMod.val_pos.2 hx
  have hval := zeroField_dim_val_sub L hL x j hx
  rw [← Finset.sum_add_distrib, Finset.sum_eq_single (x j)]
  · have h2 : (x j).val - 1 < (x j).val := by omega
    simp only [zeroField_dim_update_sub, hval, lt_irrefl, h2, ↓reduceIte, zero_add,
      Function.update_eq_self]
  · intro m _ hm
    have hmv : m.val ≠ (x j).val := fun h ↦ hm (ZMod.val_injective L h)
    simp only [zeroField_dim_update_sub, hval]
    by_cases h1 : (x j).val < m.val
    · have h2 : (x j).val - 1 < m.val := by omega
      simp only [h1, h2, ↓reduceIte]
      exact zeroField_dim_add_self _
    · have h2 : ¬ (x j).val - 1 < m.val := by omega
      simp only [h1, h2, ↓reduceIte, add_zero]
  · simp

/-- Evaluation of a combination of translated basis chains:
`(Σ_x g(x) δ_(x + z, k))(y, d) = [d = k] g(y - z)`. -/
theorem zeroField_dim_sum_single (L : ℕ) [NeZero L] (g : InfraSite L → ZMod 2)
    (z : InfraSite L) (k : Fin 3) (y : InfraSite L) (d : Fin 3) :
    (∑ x, g x • (Pi.single (x + z, k) 1 : zeroField_dim_Ch L)) (y, d) =
      if d = k then g (y - z) else 0 := by
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, Prod.mk.injEq,
    mul_ite, mul_one, mul_zero]
  by_cases hd : d = k
  · have h : ∀ x : InfraSite L, (y = x + z) ↔ (x = y - z) := fun x ↦ by
      rw [eq_sub_iff_add_eq, eq_comm]
    simp only [hd, and_true, h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · simp [hd]

/-- Evaluation of a combination of plaquette boundaries `Σ_x g(x) q(x; i, j)`. -/
theorem zeroField_dim_sum_q (L : ℕ) [NeZero L] (g : InfraSite L → ZMod 2) (i j : Fin 3)
    (y : InfraSite L) (d : Fin 3) :
    (∑ x, g x • zeroField_dim_q L x i j) (y, d) =
      (if d = i then g y else 0) + (if d = j then g (y - infraUnit L i) else 0) +
        (if d = i then g (y - infraUnit L j) else 0) + (if d = j then g y else 0) := by
  have h0 := zeroField_dim_sum_single L g 0
  simp only [add_zero, sub_zero] at h0
  simp only [zeroField_dim_q, smul_add, Finset.sum_add_distrib, Pi.add_apply,
    zeroField_dim_sum_single, h0]

/-- **The push**: modulo null-homologous chains, the bonds of direction `i` can be moved along
direction `j ≠ i` onto the plane `x_j = 0`, without touching the bonds of the third
direction. -/
theorem zeroField_dim_push (L : ℕ) [NeZero L] (hL : 2 ≤ L) (c : zeroField_dim_Ch L)
    {i j : Fin 3} (hij : i ≠ j) :
    ∃ c' : zeroField_dim_Ch L, c + c' ∈ zeroField_dim_triv L ∧
      (∀ x k, k ≠ i → k ≠ j → c' (x, k) = c (x, k)) ∧ ∀ x, x j ≠ 0 → c' (x, i) = 0 := by
  refine ⟨c + ∑ x, zeroField_dim_tail L c i j x • zeroField_dim_q L x i j, ?_, ?_, ?_⟩
  · rw [← add_assoc, zeroField_dim_add_self, zero_add]
    exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (zeroField_dim_q_mem L x hij)
  · intro x k hki hkj
    rw [Pi.add_apply, zeroField_dim_sum_q]
    simp [hki, hkj]
  · intro x hx
    rw [Pi.add_apply, zeroField_dim_sum_q]
    simp only [hij, ↓reduceIte, add_zero]
    rw [zeroField_dim_tail_add L hL c i j x hx]
    exact zeroField_dim_add_self _

/-! ### Peeling off winding lines -/

/-- If a cycle has no bonds of the directions `d ≠ i` off the plane `x_i = 0`, its bonds of
direction `i` are constant along one step of every `i`-line. -/
theorem zeroField_dim_const (L : ℕ) (c : zeroField_dim_Ch L)
    (hc : zeroField_dim_bd L c = 0) (i : Fin 3)
    (h0 : ∀ v d, d ≠ i → v i ≠ 0 → c (v, d) = 0) (v : InfraSite L) (hv : v i ≠ 0) :
    c (v, i) = c (v - infraUnit L i, i) := by
  have h := congrFun hc v
  rw [zeroField_dim_bd_apply, Pi.zero_apply, Finset.sum_eq_single i] at h
  · exact CharTwo.add_eq_zero.1 h
  · intro d _ hd
    have hv' : (v - infraUnit L d) i ≠ 0 := by
      rwa [Pi.sub_apply, infraUnit_apply_ne L (Ne.symm hd), sub_zero]
    rw [h0 v d hd hv, h0 (v - infraUnit L d) d hd hv', add_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- Under the hypothesis of `zeroField_dim_const` the bonds of direction `i` are constant
along every `i`-line. -/
theorem zeroField_dim_const_line (L : ℕ) [NeZero L] (hL : 2 ≤ L) (c : zeroField_dim_Ch L)
    (hc : zeroField_dim_bd L c = 0) (i : Fin 3)
    (h0 : ∀ v d, d ≠ i → v i ≠ 0 → c (v, d) = 0) (x : InfraSite L) :
    c (x, i) = c (Function.update x i 0, i) := by
  have key : ∀ (n : ℕ) (x : InfraSite L), (x i).val = n →
      c (x, i) = c (Function.update x i 0, i) := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have hx0 : x i = 0 := (ZMod.val_eq_zero _).1 hx
      rw [← hx0, Function.update_eq_self]
    | succ n ih =>
      intro x hx
      have hx0 : x i ≠ 0 := fun h ↦ by
        rw [h, ZMod.val_zero] at hx
        omega
      have hval : ((x - infraUnit L i) i).val = n := by
        rw [zeroField_dim_val_sub L hL x i hx0, hx]
        rfl
      rw [zeroField_dim_const L c hc i h0 x hx0, ih _ hval, zeroField_dim_update_sub]
  exact key _ x rfl

/-- **Peeling**: a cycle without bonds of the directions `d ≠ i` off the plane `x_i = 0` is,
modulo winding lines of direction `i`, a chain without bonds of direction `i` and with the
same bonds in the other directions. -/
theorem zeroField_dim_peel (L : ℕ) [NeZero L] (hL : 2 ≤ L) (c : zeroField_dim_Ch L)
    (hc : zeroField_dim_bd L c = 0) (i : Fin 3)
    (h0 : ∀ v d, d ≠ i → v i ≠ 0 → c (v, d) = 0) :
    ∃ c' : zeroField_dim_Ch L,
      c + c' ∈ Submodule.span (ZMod 2) (Set.range (zeroField_dim_line L i)) ∧
        (∀ x, c' (x, i) = 0) ∧ ∀ x d, d ≠ i → c' (x, d) = c (x, d) := by
  refine ⟨c + ∑ p, (if p i = 0 then c (p, i) else 0) • zeroField_dim_line L i p, ?_, ?_, ?_⟩
  · rw [← add_assoc, zeroField_dim_add_self, zero_add]
    exact Submodule.sum_mem _ fun p _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  · intro x
    have hs : (∑ p, (if p i = 0 then c (p, i) else 0) • zeroField_dim_line L i p) (x, i) =
        c (Function.update x i 0, i) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zeroField_dim_line, true_and]
      rw [Finset.sum_eq_single (Function.update x i 0)]
      · have h1 : (∀ k, k ≠ i → x k = Function.update x i 0 k) = True :=
          eq_true fun k hk ↦ by rw [Function.update_of_ne hk]
        simp only [Function.update_self, ↓reduceIte, h1, mul_one]
      · intro p _ hp
        by_cases h1 : p i = 0
        · have h2 : ¬ ∀ k, k ≠ i → x k = p k := by
            intro h2
            apply hp
            funext k
            by_cases hk : k = i
            · subst hk
              rw [Function.update_self, h1]
            · rw [Function.update_of_ne hk, h2 k hk]
          simp [h2]
        · simp [h1]
      · simp
    rw [Pi.add_apply, hs, zeroField_dim_const_line L hL c hc i h0 x]
    exact zeroField_dim_add_self _
  · intro x d hd
    have hs : (∑ p, (if p i = 0 then c (p, i) else 0) • zeroField_dim_line L i p) (x, d) =
        0 := by
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have h1 : zeroField_dim_line L i p (x, d) = 0 := by
        simp [zeroField_dim_line, hd]
      rw [Pi.smul_apply, h1, smul_zero]
    rw [Pi.add_apply, hs, add_zero]

/-- A winding line is the sum of its oriented bonds. -/
theorem zeroField_dim_line_eq_sum (L : ℕ) [NeZero L] (i : Fin 3) (p : InfraSite L) :
    zeroField_dim_line L i p = ∑ m : ZMod L, Pi.single (Function.update p i m, i) 1 := by
  funext ⟨y, d⟩
  have hiff : ∀ m : ZMod L,
      (y = Function.update p i m) ↔ (m = y i ∧ ∀ k, k ≠ i → y k = p k) := by
    intro m
    constructor
    · intro h
      exact ⟨by rw [h, Function.update_self], fun k hk ↦ by rw [h, Function.update_of_ne hk]⟩
    · rintro ⟨rfl, h⟩
      funext k
      by_cases hk : k = i
      · subst hk
        rw [Function.update_self]
      · rw [Function.update_of_ne hk, h k hk]
  simp only [zeroField_dim_line, Finset.sum_apply, Pi.single_apply, Prod.mk.injEq, hiff]
  by_cases hP : d = i ∧ ∀ k, k ≠ i → y k = p k
  · have e : ∀ m : ZMod L, ((m = y i ∧ ∀ k, k ≠ i → y k = p k) ∧ d = i) ↔ m = y i :=
      fun m ↦ ⟨fun h ↦ h.1.1, fun h ↦ ⟨⟨h, hP.2⟩, hP.1⟩⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hP)]
    simp only [e, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · have e : ∀ m : ZMod L, ((m = y i ∧ ∀ k, k ≠ i → y k = p k) ∧ d = i) ↔ False :=
      fun m ↦ ⟨fun h ↦ hP ⟨h.2, h.1.2⟩, False.elim⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false hP)]
    simp only [e, ↓reduceIte, Finset.sum_const_zero]

/-- **Strip**: two adjacent parallel winding lines differ by a strip of plaquettes. -/
theorem zeroField_dim_strip (L : ℕ) [NeZero L] (p : InfraSite L) {i j : Fin 3} (hij : i ≠ j) :
    zeroField_dim_line L i p + zeroField_dim_line L i (p + infraUnit L j) ∈
      zeroField_dim_triv L := by
  have h1 : ∀ m : ZMod L,
      Function.update p i m + infraUnit L i = Function.update p i (m + 1) := by
    intro m
    funext k
    by_cases hk : k = i
    · subst hk
      rw [Pi.add_apply, Function.update_self, Function.update_self, infraUnit_apply_self]
    · rw [Pi.add_apply, Function.update_of_ne hk, Function.update_of_ne hk,
        infraUnit_apply_ne L hk, add_zero]
  have h2 : ∀ m : ZMod L,
      Function.update p i m + infraUnit L j = Function.update (p + infraUnit L j) i m := by
    intro m
    funext k
    by_cases hk : k = i
    · subst hk
      rw [Pi.add_apply, Function.update_self, Function.update_self, infraUnit_apply_ne L hij,
        add_zero]
    · rw [Pi.add_apply, Function.update_of_ne hk, Function.update_of_ne hk, Pi.add_apply]
  have h3 := Equiv.sum_comp (Equiv.addRight (1 : ZMod L))
    (fun m ↦ (Pi.single (Function.update p i m, j) 1 : zeroField_dim_Ch L))
  simp only [Equiv.coe_addRight] at h3
  have key : ∑ m : ZMod L, zeroField_dim_q L (Function.update p i m) i j =
      zeroField_dim_line L i p + zeroField_dim_line L i (p + infraUnit L j) := by
    have e1 : ∑ m : ZMod L,
        (Pi.single (Function.update p i m + infraUnit L i, j) 1 : zeroField_dim_Ch L) =
        ∑ m : ZMod L, Pi.single (Function.update p i m, j) 1 := by
      simp only [h1]
      exact h3
    have e2 : ∑ m : ZMod L,
        (Pi.single (Function.update p i m + infraUnit L j, i) 1 : zeroField_dim_Ch L) =
        zeroField_dim_line L i (p + infraUnit L j) := by
      simp only [h2]
      exact (zeroField_dim_line_eq_sum L i _).symm
    unfold zeroField_dim_q
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, e1, e2,
      ← zeroField_dim_line_eq_sum]
    exact zeroField_dim_add_mid _ _ _
  rw [← key]
  exact Submodule.sum_mem _ fun m _ ↦ zeroField_dim_q_mem L _ hij

/-- A winding line only depends on the `i`-line of its base point. -/
theorem zeroField_dim_line_add_self (L : ℕ) (i : Fin 3) (p : InfraSite L) :
    zeroField_dim_line L i (p + infraUnit L i) = zeroField_dim_line L i p := by
  funext y
  have h : (∀ k, k ≠ i → y.1 k = (p + infraUnit L i) k) ↔ ∀ k, k ≠ i → y.1 k = p k := by
    refine forall_congr' fun k ↦ imp_congr_right fun hk ↦ ?_
    rw [Pi.add_apply, infraUnit_apply_ne L hk, add_zero]
  simp only [zeroField_dim_line, h]

/-- Every winding line of direction `i` is homologous to the one through the origin. -/
theorem zeroField_dim_line_mem (L : ℕ) [NeZero L] (i : Fin 3) (p : InfraSite L) :
    zeroField_dim_line L i p + zeroField_dim_line L i 0 ∈ zeroField_dim_triv L := by
  revert p
  refine zeroField_dim_induction L _ ?_ ?_
  · rw [zeroField_dim_add_self]
    exact Submodule.zero_mem _
  · intro x d hx
    by_cases hd : d = i
    · subst hd
      rwa [zeroField_dim_line_add_self]
    · rw [← zeroField_dim_add_cancel (zeroField_dim_line L i x)]
      exact Submodule.add_mem _ (zeroField_dim_strip L x (Ne.symm hd)) hx

/-! ### Cycles are plaquette sums plus winding lines; the dimension of `C_triv` -/

/-- The span of the three winding lines through the origin. -/
def zeroField_dim_wind (L : ℕ) : Submodule (ZMod 2) (zeroField_dim_Ch L) :=
  Submodule.span (ZMod 2) (Set.range fun i : Fin 3 ↦ zeroField_dim_line L i 0)

/-- **`H₁` is generated by the winding lines**: every cycle of the torus is a sum of plaquette
boundaries plus a combination of the three winding lines through the origin. -/
theorem zeroField_dim_ker_le (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    LinearMap.ker (zeroField_dim_bd L) ≤ zeroField_dim_triv L ⊔ zeroField_dim_wind L := by
  have hlines : ∀ i, Submodule.span (ZMod 2) (Set.range (zeroField_dim_line L i)) ≤
      zeroField_dim_triv L ⊔ zeroField_dim_wind L := by
    intro i
    refine Submodule.span_le.2 ?_
    rintro _ ⟨p, rfl⟩
    have h : zeroField_dim_line L i p =
        (zeroField_dim_line L i p + zeroField_dim_line L i 0) + zeroField_dim_line L i 0 := by
      rw [add_assoc, zeroField_dim_add_self, add_zero]
    rw [h]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (zeroField_dim_line_mem L i p))
      (Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩))
  have hWk : zeroField_dim_triv L ⊔ zeroField_dim_wind L ≤
      LinearMap.ker (zeroField_dim_bd L) := by
    refine sup_le (zeroField_dim_triv_le_ker L) (Submodule.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.2 (zeroField_dim_bd_line L i 0)
  have hstep : ∀ c c' : zeroField_dim_Ch L, zeroField_dim_bd L c = 0 →
      c + c' ∈ zeroField_dim_triv L ⊔ zeroField_dim_wind L → zeroField_dim_bd L c' = 0 := by
    intro c c' hc h
    have h1 : c' = c + (c + c') := by
      rw [← add_assoc, zeroField_dim_add_self, zero_add]
    rw [h1, map_add, hc, zero_add]
    exact LinearMap.mem_ker.1 (hWk h)
  have hback : ∀ c c' : zeroField_dim_Ch L,
      c + c' ∈ zeroField_dim_triv L ⊔ zeroField_dim_wind L →
      c' ∈ zeroField_dim_triv L ⊔ zeroField_dim_wind L →
      c ∈ zeroField_dim_triv L ⊔ zeroField_dim_wind L := by
    intro c c' h h'
    have h1 : c = (c + c') + c' := by
      rw [add_assoc, zeroField_dim_add_self, add_zero]
    rw [h1]
    exact Submodule.add_mem _ h h'
  intro c hc
  rw [LinearMap.mem_ker] at hc
  -- direction 0: push the 2- and 1-bonds onto the plane `x 0 = 0`, peel the 0-lines
  obtain ⟨c1, h1, -, h1i⟩ := zeroField_dim_push L hL c (i := 2) (j := 0) (by decide)
  have h1W := Submodule.mem_sup_left (T := zeroField_dim_wind L) h1
  have hc1 := hstep c c1 hc h1W
  obtain ⟨c2, h2, h2k, h2i⟩ := zeroField_dim_push L hL c1 (i := 1) (j := 0) (by decide)
  have h2W := Submodule.mem_sup_left (T := zeroField_dim_wind L) h2
  have hc2 := hstep c1 c2 hc1 h2W
  obtain ⟨c3, h3, h3i, h3d⟩ := zeroField_dim_peel L hL c2 hc2 0 (by
    intro v d hd hv
    fin_cases d
    · exact absurd rfl hd
    · exact h2i v hv
    · exact (h2k v 2 (by decide) (by decide)).trans (h1i v hv))
  have h3W := hlines 0 h3
  have hc3 := hstep c2 c3 hc2 h3W
  -- direction 1: push the 2-bonds onto the plane `x 1 = 0`, peel the 1-lines
  obtain ⟨c4, h4, h4k, h4i⟩ := zeroField_dim_push L hL c3 (i := 2) (j := 1) (by decide)
  have h4W := Submodule.mem_sup_left (T := zeroField_dim_wind L) h4
  have hc4 := hstep c3 c4 hc3 h4W
  have h40 : ∀ x, c4 (x, 0) = 0 := fun x ↦
    (h4k x 0 (by decide) (by decide)).trans (h3i x)
  obtain ⟨c5, h5, h5i, h5d⟩ := zeroField_dim_peel L hL c4 hc4 1 (by
    intro v d hd hv
    fin_cases d
    · exact h40 v
    · exact absurd rfl hd
    · exact h4i v hv)
  have h5W := hlines 1 h5
  have hc5 := hstep c4 c5 hc4 h5W
  have h50 : ∀ x, c5 (x, 0) = 0 := fun x ↦ (h5d x 0 (by decide)).trans (h40 x)
  -- direction 2: peel the 2-lines; nothing is left
  obtain ⟨c6, h6, h6i, h6d⟩ := zeroField_dim_peel L hL c5 hc5 2 (by
    intro v d hd _
    fin_cases d
    · exact h50 v
    · exact h5i v
    · exact absurd rfl hd)
  have h6W := hlines 2 h6
  have hc6 : c6 = 0 := by
    funext ⟨x, d⟩
    fin_cases d
    · exact (h6d x 0 (by decide)).trans (h50 x)
    · exact (h6d x 1 (by decide)).trans (h5i x)
    · exact h6i x
  have m6 : c6 ∈ zeroField_dim_triv L ⊔ zeroField_dim_wind L := by
    rw [hc6]
    exact Submodule.zero_mem _
  exact hback c c1 h1W (hback c1 c2 h2W (hback c2 c3 h3W (hback c3 c4 h4W
    (hback c4 c5 h5W (hback c5 c6 h6W m6)))))

/-- The null-homologous chains have codimension three in the cycle space (coordinates):
`dim C_triv + 3 = dim C`. -/
theorem zeroField_dim_finrank_triv (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    Module.finrank (ZMod 2) (zeroField_dim_triv L) + 3 =
      Module.finrank (ZMod 2) (LinearMap.ker (zeroField_dim_bd L)) := by
  have hcomb : ∀ g : Fin 3 → ZMod 2, zeroField_dim_cut L (∑ j, g j • zeroField_dim_line L j 0) =
      g := by
    intro g
    simp only [map_sum, map_smul, zeroField_dim_cut_line]
    funext d
    simp [Finset.sum_apply, Pi.single_apply]
  have hmem : ∀ g : Fin 3 → ZMod 2, ∑ j, g j • zeroField_dim_line L j 0 ∈
      LinearMap.ker (zeroField_dim_bd L) := fun g ↦
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
      (LinearMap.mem_ker.2 (zeroField_dim_bd_line L j 0))
  have hsurj : LinearMap.range ((zeroField_dim_cut L).comp
      (LinearMap.ker (zeroField_dim_bd L)).subtype) = ⊤ :=
    LinearMap.range_eq_top.2 fun g ↦ ⟨⟨_, hmem g⟩, hcomb g⟩
  have hker : LinearMap.ker ((zeroField_dim_cut L).comp
      (LinearMap.ker (zeroField_dim_bd L)).subtype) =
      Submodule.comap (LinearMap.ker (zeroField_dim_bd L)).subtype (zeroField_dim_triv L) := by
    ext ⟨c, hc⟩
    rw [LinearMap.mem_ker, Submodule.mem_comap, LinearMap.comp_apply, Submodule.subtype_apply]
    constructor
    · intro h
      obtain ⟨t, ht, w, hw, rfl⟩ := Submodule.mem_sup.1 (zeroField_dim_ker_le L hL hc)
      obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 hw
      rw [map_add, LinearMap.mem_ker.1 (zeroField_dim_triv_le_cut L ht), zero_add, hcomb g] at h
      subst h
      simpa using ht
    · intro h
      exact LinearMap.mem_ker.1 (zeroField_dim_triv_le_cut L h)
  have h := LinearMap.finrank_range_add_finrank_ker ((zeroField_dim_cut L).comp
    (LinearMap.ker (zeroField_dim_bd L)).subtype)
  rw [hsurj, hker, finrank_top, Module.finrank_fin_fun,
    (Submodule.comapSubtypeEquivOfLe (zeroField_dim_triv_le_ker L)).finrank_eq] at h
  omega

/-! ### The dimensions of the cycle spaces -/

/-- **(dimensions)** `dim C = 2N + 1`, `dim C_triv = 2N - 2`, `C_triv ≤ C`, for `L ≥ 4`. -/
theorem zeroField_cycle_dims (L : ℕ) [NeZero L] (hL : 4 ≤ L) :
    zeroField_trivCycles L ≤ zeroField_cycles L ∧
      Module.finrank (ZMod 2) (zeroField_cycles L) = 2 * L ^ 3 + 1 ∧
      Module.finrank (ZMod 2) (zeroField_trivCycles L) = 2 * L ^ 3 - 2 := by
  have hL3 : 3 ≤ L := by omega
  have hC : Submodule.map (zeroField_dim_coord L hL3 : zeroField_EdgeVec L →ₗ[ZMod 2] _)
      (zeroField_cycles L) = LinearMap.ker (zeroField_dim_bd L) := by
    ext c
    rw [Submodule.mem_map_equiv, zeroField_cycles, LinearMap.mem_ker, LinearMap.mem_ker,
      zeroField_dim_bdry_eq L hL3, LinearEquiv.apply_symm_apply]
  have hT : Submodule.map (zeroField_dim_coord L hL3 : zeroField_EdgeVec L →ₗ[ZMod 2] _)
      (zeroField_trivCycles L) = zeroField_dim_triv L := by
    rw [zeroField_trivCycles, Submodule.map_span, ← Set.range_comp]
    congr 2
    funext p
    exact zeroField_dim_coord_plaqVec L hL3 p
  have h1 := LinearEquiv.finrank_map_eq (zeroField_dim_coord L hL3) (zeroField_cycles L)
  have h2 := LinearEquiv.finrank_map_eq (zeroField_dim_coord L hL3) (zeroField_trivCycles L)
  rw [hC, zeroField_dim_finrank_ker] at h1
  rw [hT] at h2
  have h3 := zeroField_dim_finrank_triv L (by omega)
  rw [zeroField_dim_finrank_ker] at h3
  refine ⟨?_, h1.symm, ?_⟩
  · intro c hc
    have hc' : zeroField_dim_coord L hL3 c ∈ zeroField_dim_triv L := by
      rw [← hT]
      exact Submodule.mem_map_of_mem hc
    rw [zeroField_cycles, LinearMap.mem_ker, zeroField_dim_bdry_eq L hL3]
    exact LinearMap.mem_ker.1 (zeroField_dim_triv_le_ker L hc')
  · rw [← h2]
    omega

end

end Ising3D
