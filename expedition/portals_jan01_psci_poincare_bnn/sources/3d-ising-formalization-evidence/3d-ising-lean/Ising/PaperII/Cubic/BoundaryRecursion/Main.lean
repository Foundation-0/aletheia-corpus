import Ising.PaperII.Cubic.BoundaryRecursion.Algebra
import Ising.PaperII.Cubic.BoundaryRecursion.Torus
import Ising.PaperII.Cubic.BoundaryRecursion.Pressure

/-!
# Stage AD: finite-volume identities, boundary-source recursion, real thermodynamic limit

Entry points of stage AD of `manuscript/cubic_ising_ams.tex` (tex 509-841), one theorem per
inventory entry I18-I26 (`IsingNonDFinite_data/evidence/cubic_ams_2026_12_01/inventory.txt`).

* `cubAD_I18_boundary` (tex 509-528): the vertex boundary `B_L`, `b_L = L³ - max(L - 2, 0)³`,
  `P^□_L = htPolynomial (box L)`, `N_L(∅) = P^□_L`;
* `cubAD_I19_subcubes_cut` (tex 530-550): the eight subcubes partition `C_{2L}`, `J_L` has `4L²`
  edges per direction, `S_ε(F, S) ⊆ B_L`;
* `cubAD_I20_boundary_recursion` (Theorem 3.3, tex 552-593);
* `cubAD_I21_boundary_functional` (tex 595-632);
* `cubAD_I22_definitions` (tex 637-647);
* `cubAD_I23_increment` (Lemma 4.1, tex 649-675);
* `cubAD_I24_thermodynamic` (Theorem 4.2, tex 677-773);
* `cubAD_I25_physical_pressure` (eq. 4.4, tex 775-790);
* `cubAD_I26_boundary_independence` (Proposition 4.3, tex 792-841).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset Filter Topology

/-- **I18** (tex 509-528). `B_L` is the vertex boundary of the open cube `C_L` (the sites of `C_L`
with a lattice neighbour outside `C_L`), its cardinality is `b_L = L³ - max(L - 2, 0)³`
(eq. `bulk:boundary-size`), the cube polynomial `P^□_L = P_{C_L}(t)` is the library's
`htPolynomial` of the cube, and `N_L(∅) = P^□_L`. -/
theorem cubAD_I18_boundary (L : ℕ) :
    cubAD_bdryCube L ⊆ cubAD_cube L ∧
      cubAD_bdryCube L =
        (cubAD_cube L).filter (fun v ↦ ∃ u ∈ cubAD_nbrs v, u ∉ cubAD_cube L) ∧
      ((cubAD_bdryCube L).card : ℤ) = (L : ℤ) ^ 3 - (max ((L : ℤ) - 2) 0) ^ 3 ∧
      cubAD_P L = htPolynomial (box fun _ ↦ L) ∧
      cubAD_N L ∅ = cubAD_P L :=
  ⟨cubAD_bdryCube_subset L, cubAD_bdryCube_eq_nbrs L, cubAD_card_bdryCube L,
    cubAD_P_eq_htPolynomial L, cubAD_N_empty L⟩

/-- **I19** (tex 530-550). For `L ≥ 1`: the eight subcubes `C_{L,ε} = Lε + C_L` are pairwise
disjoint and cover `C_{2L}`; the cut `J_L` contains exactly `4L²` edges in each coordinate
direction; and `S_ε(F, S) ⊆ B_L` for `F ⊆ J_L`, `S ⊆ B_{2L}`. -/
theorem cubAD_I19_subcubes_cut (L : ℕ) (hL : 1 ≤ L) :
    (∀ ε ε' : Fin 3 → Fin 2, ε ≠ ε' →
        Disjoint (cubAD_subcube L ε) (cubAD_subcube L ε')) ∧
      Finset.univ.biUnion (fun ε : Fin 3 → Fin 2 ↦ cubAD_subcube L ε) = cubAD_cube (2 * L) ∧
      (∀ i : Fin 3, ((cubAD_cut L).filter fun e ↦ cubAA_dir e = i).card = 4 * L ^ 2) ∧
      (∀ (ε : Fin 3 → Fin 2) (F : Finset (Sym2 Site)) (S : Finset Site),
        F ⊆ cubAD_cut L → S ⊆ cubAD_bdryCube (2 * L) →
          cubAD_childSource L ε F S ⊆ cubAD_bdryCube L) :=
  ⟨fun _ _ h ↦ cubAD_subcube_disjoint h, cubAD_biUnion_subcube L 2,
    cubAD_card_cut_dir L, fun ε _ _ hF hS ↦ cubAD_childSource_subset hL ε hF hS⟩

/-- **I20** (Theorem 3.3 `bulk:boundary-recursion`, tex 552-593). For every `L ≥ 1` and
`S ⊆ B_{2L}`, `N_{2L}(S) = Σ_{F ⊆ J_L} t^F ∏_{ε ∈ {0,1}³} N_L(S_ε(F, S))`; the initial values are
`N_1(∅) = 1`, `N_1({0}) = 0`; and these identities determine all boundary-source polynomials at
every dyadic side length. -/
theorem cubAD_I20_boundary_recursion :
    (∀ L : ℕ, 1 ≤ L → ∀ S ⊆ cubAD_bdryCube (2 * L),
        cubAD_N (2 * L) S = ∑ F ∈ (cubAD_cut L).powerset,
          cubAD_tPow F * ∏ ε : Fin 3 → Fin 2, cubAD_N L (cubAD_childSource L ε F S)) ∧
      (cubAD_N 1 ∅ = 1 ∧ cubAD_N 1 {0} = 0) ∧
      (∀ M : ℕ → Finset Site → MvPolynomial (Fin 3) ℤ, M 1 ∅ = 1 → M 1 {0} = 0 →
        (∀ k : ℕ, ∀ S ⊆ cubAD_bdryCube (2 * 2 ^ k), M (2 * 2 ^ k) S =
          ∑ F ∈ (cubAD_cut (2 ^ k)).powerset,
            cubAD_tPow F * ∏ ε : Fin 3 → Fin 2, M (2 ^ k) (cubAD_childSource (2 ^ k) ε F S)) →
        ∀ k : ℕ, ∀ S ⊆ cubAD_bdryCube (2 ^ k), M (2 ^ k) S = cubAD_N (2 ^ k) S) :=
  ⟨fun L hL S hS ↦ cubAD_boundary_recursion L hL S hS, cubAD_boundary_initial,
    fun M h0 h1 hrec ↦ cubAD_boundary_determines M h0 h1 hrec⟩

/-- **I21** (eq. `bulk:boundary-functional`, tex 595-632). `A_B = ℤ[t][x_v : v ∈ B]/(x_v² - 1)` is
a free `ℤ[t]`-module with basis `x^S`, `S ⊆ B`, and `x^S x^T = x^{S △ T}`; the coordinates of
`H_L = Σ_{S ⊆ B_L} N_L(S) x^S` are the `N_L(S)`; and for `L ≥ 1`, with `U = ⋃_ε (Lε + B_L)` and
`B = B_{2L} ⊆ U`,
`H_{2L} = π_B(∏_ε H_L((x_{Lε+v})_{v ∈ B_L}) ∏_{{u,v} ∈ J_L} (1 + t_{uv} x_u x_v))`. -/
theorem cubAD_I21_boundary_functional :
    (∀ (B : Type) [DecidableEq B] (S : Finset B), cubAD_basis B S = cubAD_mon S) ∧
      (∀ (B : Type) [DecidableEq B] (S T : Finset B),
        cubAD_mon S * cubAD_mon T = cubAD_mon (symmDiff S T)) ∧
      (∀ (L : ℕ) (S : Finset (cubAD_bdryCube L)),
        (cubAD_basis (cubAD_bdryCube L)).repr (cubAD_H L) S =
          cubAD_N L (S.map (Function.Embedding.subtype _))) ∧
      ∀ L : ℕ, 1 ≤ L → cubAD_bdryCube (2 * L) ⊆ cubAD_U L ∧
        cubAD_H (2 * L) = cubAD_proj (cubAD_bdryCube (2 * L)) (cubAD_U L)
          ((∏ ε : Fin 3 → Fin 2,
              cubAD_subst (cubAD_bdryCube L) (cubAD_U L) (· + cubAD_shift L ε) (cubAD_H L)) *
            ∏ e ∈ cubAD_cut L,
              (1 + (MvPolynomial.X (cubAA_dir e) : cubAD_R) • cubAD_edgeMon (cubAD_U L) e)) := by
  exact ⟨fun B _ S ↦ cubAD_basis_apply B S, fun _ _ S T ↦ cubAD_mon_mul S T, cubAD_repr_H,
    fun L hL ↦ ⟨cubAD_bdryCube_subset_U hL, cubAD_boundary_functional L hL⟩⟩

/-- **I22** (tex 637-647). On `[0, 1]³` all denominators of `f_L = L⁻³ log P^□_L`,
`A(t) = Σ_i log(1 + t_i)` and `Q_L = P^□_{2L}/(P^□_L)⁸` are positive (indeed `P^□_L(t) ≥ 1`),
`0 ≤ A(t) ≤ 3 log 2`, and `f_{2L} - f_L = log Q_L / (8L³)` for `L ≥ 1`. -/
theorem cubAD_I22_definitions :
    (∀ (L : ℕ) (t : Fin 3 → ℝ), t ∈ Set.Icc (0 : Fin 3 → ℝ) 1 →
        0 < MvPolynomial.aeval t (cubAD_P L) ∧ 1 ≤ MvPolynomial.aeval t (cubAD_P L)) ∧
      (∀ t : Fin 3 → ℝ, t ∈ Set.Icc (0 : Fin 3 → ℝ) 1 →
        0 ≤ cubAD_A t ∧ cubAD_A t ≤ 3 * Real.log 2) ∧
      ∀ (L : ℕ) (t : Fin 3 → ℝ), 1 ≤ L → t ∈ Set.Icc (0 : Fin 3 → ℝ) 1 →
        cubAD_f (2 * L) t - cubAD_f L t = Real.log (cubAD_Q L t) / (8 * (L : ℝ) ^ 3) :=
  ⟨fun L _ ht ↦ ⟨one_pos.trans_le (cubAD_one_le_P L ht), cubAD_one_le_P L ht⟩,
    fun _ ht ↦ ⟨cubAD_A_nonneg ht, cubAD_A_le ht⟩,
    fun L _ hL ht ↦ cubAD_f_double_sub L hL ht⟩

/-- **I23** (Lemma 4.1 `bulk:increment`, tex 649-675). For every `L ≥ 1` and `t ∈ [0, 1]³`,
`1 ≤ Q_L(t) ≤ ∏_i (1 + t_i)^{4L²}` and `0 ≤ f_{2L}(t) - f_L(t) ≤ A(t)/(2L)`. -/
theorem cubAD_I23_increment (L : ℕ) (hL : 1 ≤ L) (t : Fin 3 → ℝ)
    (ht : t ∈ Set.Icc (0 : Fin 3 → ℝ) 1) :
    (1 ≤ cubAD_Q L t ∧ cubAD_Q L t ≤ ∏ i, (1 + t i) ^ (4 * L ^ 2)) ∧
      (0 ≤ cubAD_f (2 * L) t - cubAD_f L t ∧
        cubAD_f (2 * L) t - cubAD_f L t ≤ cubAD_A t / (2 * L)) :=
  ⟨cubAD_Q_bounds L ht, cubAD_increment L hL ht⟩

/-- **I24** (Theorem 4.2 `bulk:thermodynamic`, tex 677-773). The limit
`φ₃(t) = lim_N N⁻³ log P^□_N(t)` exists for every `t ∈ [0, 1]³` (endpoints included) and the
convergence is uniform on `[0, 1]³`; for every `L ≥ 1`, `0 ≤ φ₃ - f_L ≤ A(t)/L ≤ 3 log 2 / L`;
`φ₃ = Σ_{m ≥ 0} log Q_{2^m} / (8 · 2^{3m})` with uniform convergence; and the normalised
logarithms of the periodic polynomials `P_{T_N}` (`N ≥ 3`) have the same limit, uniformly, with
`0 ≤ N⁻³ log P_{T_N} - f_N ≤ A(t)/N`. -/
theorem cubAD_I24_thermodynamic :
    (∀ t ∈ Set.Icc (0 : Fin 3 → ℝ) 1,
        Tendsto (fun N : ℕ ↦ cubAD_f N t) atTop (𝓝 (cubAD_phi3 t))) ∧
      TendstoUniformlyOn (fun N : ℕ ↦ cubAD_f N) cubAD_phi3 atTop
        (Set.Icc (0 : Fin 3 → ℝ) 1) ∧
      (∀ t ∈ Set.Icc (0 : Fin 3 → ℝ) 1, ∀ L : ℕ, 1 ≤ L →
        0 ≤ cubAD_phi3 t - cubAD_f L t ∧ cubAD_phi3 t - cubAD_f L t ≤ cubAD_A t / L ∧
          cubAD_A t / L ≤ 3 * Real.log 2 / L) ∧
      (∀ t ∈ Set.Icc (0 : Fin 3 → ℝ) 1,
        HasSum (fun m : ℕ ↦ Real.log (cubAD_Q (2 ^ m) t) / (8 * (2 : ℝ) ^ (3 * m)))
          (cubAD_phi3 t)) ∧
      TendstoUniformlyOn (fun M : ℕ ↦ fun t : Fin 3 → ℝ ↦
          ∑ m ∈ Finset.range M, Real.log (cubAD_Q (2 ^ m) t) / (8 * (2 : ℝ) ^ (3 * m)))
        cubAD_phi3 atTop (Set.Icc (0 : Fin 3 → ℝ) 1) ∧
      (∀ (N : ℕ) [NeZero N], 3 ≤ N → ∀ t ∈ Set.Icc (0 : Fin 3 → ℝ) 1,
        0 ≤ Real.log (MvPolynomial.aeval t (cubAD_torusP N)) / (N : ℝ) ^ 3 - cubAD_f N t ∧
          Real.log (MvPolynomial.aeval t (cubAD_torusP N)) / (N : ℝ) ^ 3 - cubAD_f N t ≤
            cubAD_A t / N) ∧
      TendstoUniformlyOn (fun n : ℕ ↦ fun t : Fin 3 → ℝ ↦
          Real.log (MvPolynomial.aeval t (cubAD_torusP (n + 3))) / ((n + 3 : ℕ) : ℝ) ^ 3)
        cubAD_phi3 atTop (Set.Icc (0 : Fin 3 → ℝ) 1) :=
  ⟨fun _ ht ↦ cubAD_tendsto_f ht, cubAD_tendstoUniformlyOn_f,
    fun _ ht L hL ↦ cubAD_phi3_error L hL ht, fun _ ht ↦ cubAD_hasSum_dyadic ht,
    cubAD_tendstoUniformlyOn_dyadic, fun N _ hN _ ht ↦ cubAD_torus_bounds N hN ht,
    cubAD_torus_tendstoUniformlyOn⟩

/-- **I25** (eq. `bulk:physical-pressure`, tex 775-790). For finite couplings `K_i ≥ 0` the
thermodynamic pressure `p₃(K) = lim_N N⁻³ log Z_{C_N}(K)` exists and
`p₃(K) = log 2 + Σ_i log cosh K_i + φ₃(tanh K)`; it coincides with the library's pressure
`pressure K 0` (the limit over all boxes). -/
theorem cubAD_I25_physical_pressure (K : Fin 3 → ℝ) (hK : ∀ i, 0 ≤ K i) :
    Tendsto (fun N : ℕ ↦ Real.log (cubAD_Zcube N K) / (N : ℝ) ^ 3) atTop
        (𝓝 (cubAD_p3 K)) ∧
      cubAD_p3 K = Real.log 2 + ∑ i, Real.log (Real.cosh (K i)) +
          cubAD_phi3 (fun i ↦ Real.tanh (K i)) ∧
      pressure K 0 = Real.log 2 + ∑ i, Real.log (Real.cosh (K i)) +
          cubAD_phi3 (fun i ↦ Real.tanh (K i)) := by
  obtain ⟨h1, h2, h3⟩ := cubAD_physical_pressure K hK
  exact ⟨h2 ▸ h1, h2, h3.trans h2⟩

/-- **I26** (Proposition 4.3 `bulk:boundary-independence`, tex 792-841). For every finite
`K ∈ ℝ³`, every `N` and every exterior assignment `τ : ∂_ext C_N → {-1, 1}` (minus set `Tτ`),
`|N⁻³ log Z^τ_{C_N}(K) - N⁻³ log Z_{C_N}(K)| ≤ (2/N) Σ_i |K_i|`; in particular, when the
free-boundary limit exists, every choice of exterior spins, even one depending on `N`, has the
same thermodynamic pressure, and for every real `K` this common limit is `pressure K 0`. -/
theorem cubAD_I26_boundary_independence (K : Fin 3 → ℝ) :
    (∀ (N : ℕ) (Tτ : Finset Site),
        |Real.log (cubAD_Ztau N K Tτ) / (N : ℝ) ^ 3 -
            Real.log (cubAD_Zcube N K) / (N : ℝ) ^ 3| ≤ 2 / N * ∑ i, |K i|) ∧
      (∀ (Tτ : ℕ → Finset Site) (p : ℝ),
        Tendsto (fun N : ℕ ↦ Real.log (cubAD_Zcube N K) / (N : ℝ) ^ 3) atTop (𝓝 p) →
          Tendsto (fun N : ℕ ↦ Real.log (cubAD_Ztau N K (Tτ N)) / (N : ℝ) ^ 3) atTop
            (𝓝 p)) ∧
      ∀ Tτ : ℕ → Finset Site,
        Tendsto (fun N : ℕ ↦ Real.log (cubAD_Ztau N K (Tτ N)) / (N : ℝ) ^ 3) atTop
          (𝓝 (pressure K 0)) :=
  ⟨fun N Tτ ↦ cubAD_boundary_independence N K Tτ,
    fun Tτ p hp ↦ cubAD_boundary_independence_limit K Tτ p hp,
    cubAD_tendsto_Ztau_pressure K⟩

end

end Ising3D
