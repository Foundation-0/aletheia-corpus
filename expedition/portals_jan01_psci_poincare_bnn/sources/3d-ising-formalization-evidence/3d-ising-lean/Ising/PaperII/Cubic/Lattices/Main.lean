import Ising.PaperII.Cubic.Lattices.Lattice
import Ising.PaperII.Cubic.Lattices.Bridge
import Ising.PaperII.Cubic.Lattices.Planar

/-!
# Stage AB of `manuscript/cubic_ising_ams.tex`: entry points

Lattice edge multiplicities, translation classes, the formal reduced pressures `Φ₃`, `Φ₂` as class
sums (Definition 2.4), exact box placement (Lemma 2.5), the bridges to the library and
integrality (Lemma 8.1). One theorem per inventory entry
(`IsingNonDFinite_data/evidence/cubic_ams_2026_12_01/inventory.txt`):

| entry | paper | Lean |
|---|---|---|
| I02 | tex 103-115, `𝕃_d`, `C_ℓ`, `C_L`, `T_L` | `cubAB_I02_lattice` |
| I06 | tex 173-194, multiplicities (lattice part) | `cubAB_I06_multiplicities` |
| I08 | tex 217-223, span, translation, orbits | `cubAB_I08_span_translation` |
| I09 | Lemma 2.3, tex 225-246 | `cubAB_I09_span_parity` |
| I10 | tex 248-253, finitely many classes | `cubAB_I10_finite_classes` |
| I11 | Definition 2.4, tex 255-281 | `cubAB_I11_formal_pressure` |
| I12 | Lemma 2.5, tex 283-318 | `cubAB_I12_box_placement` |
| I27 | tex 846-854, `ord_tot`, `O_tot`, `ord_z` | `cubAB_I27_orders` |
| I46 | Lemma 8.1, tex 1709-1735 | `cubAB_I46_integrality` |
| bridges | convention G1 of the plan | `cubAB_bridges` |

Conventions: `ℤ^d = Fin d → ℤ`; a lattice edge `{v, v + e_i}` is the bond `(v, i)`; an edge
multiplicity is `ν : cubAB_Bond d →₀ ℕ` (nonempty support stated as `ν ≠ 0`). Lean index
`i : Fin d` is the paper's direction `i + 1`; for the planar objects `b = X 1`, `c = X 2`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset Filter Topology

/-- **I02** (tex 103-115): the edges of `𝕃_d` are the pairs `{v, v + e_i}`, each with a unique
direction `i` (the bond map is injective); the box `C_ℓ` has vertex set
`∏_i {0, …, ℓ_i - 1}` and is the induced subgraph; for `d = 3` boxes are the library's `box ℓ`
and `latticeEdges (box ℓ)`; for `L ≥ 3` every torus edge `{v, v ± e_i}` of `(ℤ/Lℤ)^d` has a
unique direction, and for `d = 3` the torus is the library's `infraEdges L`. -/
theorem cubAB_I02_lattice :
    (∀ (d : ℕ) (e : Sym2 (Fin d → ℤ)),
      e ∈ cubAB_latEdges d ↔ ∃ (v : Fin d → ℤ) (i : Fin d), e = s(v, v + Pi.single i 1)) ∧
    (∀ d : ℕ, Function.Injective (@cubAB_edge d)) ∧
    (∀ (d : ℕ) (ℓ : Fin d → ℕ) (x : Fin d → ℤ),
      x ∈ cubAB_box d ℓ ↔ ∀ i, 0 ≤ x i ∧ x i < ℓ i) ∧
    (∀ (d : ℕ) (ℓ : Fin d → ℕ) (e : Sym2 (Fin d → ℤ)),
      e ∈ cubAB_boxEdges d ℓ ↔ e ∈ cubAB_latEdges d ∧ ∀ v ∈ e, v ∈ cubAB_box d ℓ) ∧
    (∀ ℓ : Fin 3 → ℕ, cubAB_box 3 ℓ = box ℓ ∧ cubAB_boxEdges 3 ℓ = latticeEdges (box ℓ)) ∧
    (∀ d L : ℕ, 3 ≤ L →
      Function.Injective fun p : (Fin d → ZMod L) × Fin d ↦ s(p.1, p.1 + Pi.single p.2 1)) ∧
    (∀ (L : ℕ) [NeZero L], cubAB_torusEdges 3 L = infraEdges L) :=
  ⟨fun _ ↦ cubAB_mem_latEdges, cubAB_edge_injective, fun _ _ _ ↦ cubAB_mem_box,
    fun _ ↦ cubAB_mem_boxEdges, fun ℓ ↦ ⟨cubAB_box_three ℓ, cubAB_boxEdges_three ℓ⟩,
    fun _ _ hL ↦ cubAB_torus_edge_injective hL, fun L _ ↦ cubAB_torusEdges_three L⟩

/-- **I06**, lattice part (tex 173-194): for an edge multiplicity `ν` of `𝕃_d`,
`λ(ν) = [x^ν] log P_G(x)` for every finite graph `G` containing its support (independence of the
containing graph); the support consists of lattice edges; `|ν| = Σ_i α_i(ν)` with
`α_i(ν) = Σ_{e of direction i} ν_e`; and `ν` is even iff `Σ_{e ∋ v} ν_e` is even at every
vertex. -/
theorem cubAB_I06_multiplicities {d : ℕ} (ν : cubAB_Bond d →₀ ℕ) :
    (∀ E : Finset (Sym2 (Fin d → ℤ)), (cubAB_toEdge ν).support ⊆ E →
      MvPowerSeries.coeff (cubAB_toEdge ν) (cubAA_logP E) = cubAB_lam ν) ∧
    ((cubAB_toEdge ν).support : Set (Sym2 (Fin d → ℤ))) ⊆ cubAB_latEdges d ∧
    ν.degree = ∑ i, cubAB_alpha ν i ∧
    (∀ i, cubAB_alpha ν i = ∑ b ∈ ν.support.filter (fun b ↦ b.2 = i), ν b) ∧
    (cubAB_IsEven ν ↔ ∀ v : Fin d → ℤ,
      Even (∑ b ∈ ν.support, if v ∈ cubAB_edge b then ν b else 0)) :=
  ⟨fun _ hE ↦ cubAB_coeff_logP_toEdge ν hE, cubAB_support_toEdge_subset ν,
    by rw [← cubAB_degree_alpha, Finsupp.degree_eq_sum], cubAB_alpha_apply ν, cubAB_isEven_iff ν⟩

/-- **I08** (tex 217-223): the span `s_i(ν) = max_{v ∈ V(ν)} v_i - min_{v ∈ V(ν)} v_i` (minimum
and maximum attained); translation by `w ∈ ℤ^d` is an action that translates the support and
keeps the values; it preserves `α`, `|ν|`, the spans and `λ`; the orbit `[ν]` is the class of `ν`
for the orbit relation; and a nonempty finite multiplicity has no nonzero stabiliser. -/
theorem cubAB_I08_span_translation {d : ℕ} :
    (∀ ν : cubAB_Bond d →₀ ℕ, ν ≠ 0 → ∀ i : Fin d,
      (∃ x ∈ cubAB_verts ν, x i = cubAB_lo ν i) ∧ (∃ x ∈ cubAB_verts ν, x i = cubAB_hi ν i) ∧
      (∀ x ∈ cubAB_verts ν, cubAB_lo ν i ≤ x i ∧ x i ≤ cubAB_hi ν i) ∧
      (cubAB_span ν i : ℤ) = cubAB_hi ν i - cubAB_lo ν i) ∧
    (∀ ν : cubAB_Bond d →₀ ℕ, cubAB_translate 0 ν = ν) ∧
    (∀ (v w : Fin d → ℤ) (ν : cubAB_Bond d →₀ ℕ),
      cubAB_translate (v + w) ν = cubAB_translate w (cubAB_translate v ν)) ∧
    (∀ (w : Fin d → ℤ) (ν : cubAB_Bond d →₀ ℕ) (b : cubAB_Bond d),
      cubAB_translate w ν b = ν (b.1 - w, b.2)) ∧
    (∀ (w : Fin d → ℤ) (ν : cubAB_Bond d →₀ ℕ),
      cubAB_verts (cubAB_translate w ν) = (cubAB_verts ν).image (· + w)) ∧
    (∀ (w : Fin d → ℤ) (ν : cubAB_Bond d →₀ ℕ),
      cubAB_alpha (cubAB_translate w ν) = cubAB_alpha ν ∧
      (cubAB_translate w ν).degree = ν.degree ∧
      (∀ i, cubAB_span (cubAB_translate w ν) i = cubAB_span ν i) ∧
      cubAB_lam (cubAB_translate w ν) = cubAB_lam ν) ∧
    (∀ ν μ : cubAB_Bond d →₀ ℕ, μ ∈ cubAB_orbit ν ↔ (⟦ν⟧ : cubAB_Orbit d) = ⟦μ⟧) ∧
    (∀ (w : Fin d → ℤ) (ν : cubAB_Bond d →₀ ℕ), ν ≠ 0 → cubAB_translate w ν = ν → w = 0) :=
  ⟨fun _ hν i ↦ ⟨cubAB_exists_lo hν i, cubAB_exists_hi hν i,
      fun _ hx ↦ ⟨cubAB_lo_le hx i, cubAB_le_hi hx i⟩, cubAB_span_eq _ i⟩,
    cubAB_translate_zero, cubAB_translate_add, cubAB_translate_apply, cubAB_verts_translate,
    fun w ν ↦ ⟨cubAB_alpha_translate w ν, cubAB_degree_translate w ν,
      cubAB_span_translate w ν, cubAB_lam_translate w ν⟩,
    cubAB_mem_orbit_iff, fun _ _ hν h ↦ cubAB_eq_zero_of_translate_eq hν h⟩

/-- **I09**, Lemma 2.3 (`lem:span`, tex 225-246): for a connected even edge multiplicity,
`α_i(ν) ≥ 2 s_i(ν)`, `α_i(ν) ≡ 0 (mod 2)` and `|ν| ≥ 2 Σ_i s_i(ν)` (the paper's hypothesis
"nonempty" is not needed). -/
theorem cubAB_I09_span_parity {d : ℕ} (ν : cubAB_Bond d →₀ ℕ) (hc : cubAB_IsConn ν)
    (he : cubAB_IsEven ν) :
    (∀ i, 2 * cubAB_span ν i ≤ cubAB_alpha ν i) ∧ (∀ i, Even (cubAB_alpha ν i)) ∧
      2 * ∑ i, cubAB_span ν i ≤ ν.degree :=
  ⟨cubAB_two_mul_span_le_alpha hc he, cubAB_even_alpha he,
    cubAB_two_mul_sum_span_le_degree hc he⟩

/-- **I10** (tex 248-253): for fixed `N` there are finitely many translation classes of
(nonempty) connected edge multiplicities with `|ν| = N`. -/
theorem cubAB_I10_finite_classes (d N : ℕ) :
    {c : cubAB_Orbit d | ∃ ν : cubAB_Bond d →₀ ℕ, (⟦ν⟧ : cubAB_Orbit d) = c ∧ ν ≠ 0 ∧
      cubAB_IsConn ν ∧ ν.degree = N}.Finite :=
  cubAB_finite_classes d N

open Classical in
/-- **I11**, Definition 2.4 (`def:bulk-formal`, tex 255-281): the coefficient of `t^α` in
`Φ_d = Σ_{[ν]} λ(ν) t^{α(ν)}` is a sum over a finite set of translation classes of nonempty
connected even multiplicities; `F₃ = Φ₃(z, z, z)`, `H₃ = F₃'`, `G₃ = exp F₃` with `F₃(0) = 0`;
`E₀ = 0`, `h_n = E_{n+1}`, `F₃ = Σ_n h_n z^{n+1}/(n+1)`; `Φ_d` is even in each variable; and
`h_{2n} = 0`. -/
theorem cubAB_I11_formal_pressure :
    (∀ (d : ℕ) (α : Fin d →₀ ℕ),
      {c : cubAB_Orbit d | cubAB_IsCEClass c ∧ cubAB_orbitAlpha c = α}.Finite ∧
      MvPowerSeries.coeff α (cubAB_Phi d) = ∑ᶠ c : cubAB_Orbit d,
        if cubAB_IsCEClass c ∧ cubAB_orbitAlpha c = α then cubAB_orbitLam c else 0) ∧
    cubAB_F3 = MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) cubAB_Phi3 ∧
    cubAB_H3 = PowerSeries.derivative cubAB_F3 ∧
    PowerSeries.constantCoeff cubAB_F3 = 0 ∧ cubAB_G3 = (PowerSeries.exp ℚ).subst cubAB_F3 ∧
    (∀ n, cubAB_h n = PowerSeries.coeff n cubAB_H3) ∧
    (∀ n, cubAB_E n = PowerSeries.coeff n (PowerSeries.X * cubAB_H3)) ∧
    cubAB_E 0 = 0 ∧ (∀ n, cubAB_h n = cubAB_E (n + 1)) ∧
    cubAB_F3 = PowerSeries.X * PowerSeries.mk (fun n ↦ cubAB_h n / ((n : ℚ) + 1)) ∧
    (∀ (d : ℕ) (α : Fin d →₀ ℕ) (i : Fin d), Odd (α i) →
      MvPowerSeries.coeff α (cubAB_Phi d) = 0) ∧
    (∀ n, cubAB_h (2 * n) = 0) :=
  ⟨fun d α ↦ ⟨cubAB_finite_CEClasses d α, rfl⟩, rfl, rfl, cubAB_constantCoeff_F3, rfl,
    fun _ ↦ rfl, fun _ ↦ rfl, cubAB_E_zero, fun n ↦ (cubAB_E_succ n).symm, cubAB_F3_eq_sum,
    fun _ α _ h ↦ cubAB_coeff_Phi_eq_zero_of_odd α h, cubAB_h_even⟩

open Classical in
/-- **I12**, Lemma 2.5 (`lem:box-placement`, tex 283-318): for every box `C_ℓ` (`d ≥ 1`, all
`ℓ ∈ ℕ^d`; the paper has `d ∈ {2, 3}` and `ℓ_i > 0`),
`log P_{C_ℓ}(t) = Σ_{[ν]} λ(ν) ∏_i (ℓ_i - s_i(ν))_+ t^{α(ν)}` coefficientwise; the cube limit
`L^{-d} log P_{C_L}(t) → Φ_d(t)` holds coefficientwise over `ℚ`; for `d = 3`,
`log P_{C_ℓ}(t)` is the library's `htLog (box ℓ)`. -/
theorem cubAB_I12_box_placement :
    (∀ (d : ℕ) [NeZero d] (ℓ : Fin d → ℕ) (α : Fin d →₀ ℕ),
      MvPowerSeries.coeff α (cubAB_logBox d ℓ) =
        ∑ᶠ c : cubAB_Orbit d, if cubAB_IsCEClass c ∧ cubAB_orbitAlpha c = α then
          cubAB_orbitLam c * ∏ i, ((ℓ i - cubAB_orbitSpan c i : ℕ) : ℚ) else 0) ∧
    (∀ (d : ℕ) [NeZero d] (α : Fin d →₀ ℕ),
      Tendsto (fun L : ℕ ↦
          MvPowerSeries.coeff α (cubAB_logBox d (cubAB_cube d L)) / (L : ℚ) ^ d)
        atTop (𝓝 (MvPowerSeries.coeff α (cubAB_Phi d)))) ∧
    (∀ ℓ : Fin 3 → ℕ, cubAB_logBox 3 ℓ = htLog (box ℓ)) :=
  ⟨fun _ _ ℓ α ↦ cubAB_box_placement ℓ α, fun _ _ α ↦ cubAB_tendsto_cube α,
    cubAB_logBox_three⟩

/-- **I27** (tex 846-854): `ord_tot F` (least total degree with nonzero coefficient, `∞` for
`0`) is Mathlib's `MvPowerSeries.order`; `F = O_tot(t^m)` iff all coefficients of total degree
`< m` vanish; `ord_z` is Mathlib's `PowerSeries.order`. -/
theorem cubAB_I27_orders {σ R : Type*} [Semiring R] :
    (∀ F : MvPowerSeries σ R, cubAB_ordTot F = F.order) ∧
    (∀ F : MvPowerSeries σ R, cubAB_ordTot F = ⊤ ↔ F = 0) ∧
    (∀ (F : MvPowerSeries σ R) (m : ℕ),
      cubAB_IsOTot F m ↔ ∀ α : σ →₀ ℕ, α.degree < m → MvPowerSeries.coeff α F = 0) ∧
    (∀ F : PowerSeries R, cubAB_ordZ F = F.order) :=
  ⟨cubAB_ordTot_eq_order, cubAB_ordTot_eq_top_iff, cubAB_isOTot_iff, cubAB_ordZ_eq_order⟩

/-- **I46**, Lemma 8.1 (`bulk:integrality`, tex 1709-1735): every `E_n = [zⁿ] z H₃(z)` and every
`h_n = E_{n+1}` is an integer. (Proof through `F₃ = expand 2 isotropicSeries` and the library's
`n a_n ∈ 2ℤ`, not through the torus formula of the paper.) -/
theorem cubAB_I46_integrality :
    (∀ n, ∃ k : ℤ, cubAB_E n = k) ∧ (∀ n, ∃ k : ℤ, cubAB_h n = k) :=
  ⟨cubAB_E_int, cubAB_h_int⟩

/-- **Bridges** (plan convention G1): `Φ₃ = expand 2 htFreeEnergy`,
`F₃ = expand 2 isotropicSeries`, `Φ₃(0, b, c) = Φ₂(b, c)`, `h_{2n+1} = 2(n+1) a_{n+1}` and
`h_{2n} = 0` where `a_n = [tⁿ] isotropicSeries`. -/
theorem cubAB_bridges :
    cubAB_Phi3 = MvPowerSeries.expand 2 two_ne_zero htFreeEnergy ∧
    cubAB_F3 = PowerSeries.expand 2 two_ne_zero isotropicSeries ∧
    MvPowerSeries.killCompl (Fin.succEmb 2) cubAB_Phi3 = cubAB_Phi2 ∧
    (∀ n : ℕ, cubAB_h (2 * n + 1) =
      2 * ((n : ℚ) + 1) * PowerSeries.coeff (n + 1) isotropicSeries) ∧
    (∀ n : ℕ, cubAB_h (2 * n) = 0) :=
  ⟨cubAB_Phi3_eq_expand, cubAB_F3_eq, cubAB_Phi2_eq, cubAB_h_odd, cubAB_h_even⟩

end

end Ising3D
