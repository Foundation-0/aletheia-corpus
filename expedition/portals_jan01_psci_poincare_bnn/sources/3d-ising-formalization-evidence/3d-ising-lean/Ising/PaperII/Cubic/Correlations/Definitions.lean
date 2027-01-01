import Ising.PaperII.Cubic.Lattices.Lattice

/-!
# Torus polynomials and formal lattice correlations (stage AC, definitions)

Definitions for Lemmas 2.6 and 2.7 of `manuscript/cubic_ising_ams.tex` (tex 320-417), for
Section 14, eq. `(mod:eq-bulk-torus)` (tex 2777-2783), and for the remark closing Section 18
(tex 3823-3843). The lattice `𝕃_d`, its boxes, bonds and the torus edge set are those of stage AB
(`cubAB_edge`, `cubAB_boxEdges`, `cubAB_torusEdges`); per-edge polynomials and correlations are
those of stage AA (`cubAA_P`, `cubAA_N`, `cubAA_C`, `cubAA_logP`).

The torus `T_L` on `(ℤ/Lℤ)^d`:
* `cubAC_proj d L`: reduction of the coordinates modulo `L`;
* `cubAC_torusBond e`, `cubAC_torusDir e`: the bond `(q, i)` of the torus edge `e = {q, q + e_i}`
  and its direction `i` (unique for `L ≥ 3`);
* `cubAC_torusP d L = P_{T_L}(t)`, the directional specialisation `x_e = t_{dir e}` of the per-edge
  even-subgraph polynomial of `T_L`; `cubAC_logTorus d L = log P_{T_L}(t)` in `ℚ[[t]]`;
* `cubAC_torusIso d L = P_{T_L}(z)`, the isotropic specialisation `t_1 = ⋯ = t_d = z`.

Formal correlations of `𝕃_d`:
* `cubAC_l1 v = ‖v‖₁`; `cubAC_ball d N S`: the lattice distance-`N` neighbourhood of `S`;
* `cubAC_indEdges d W`: the edge set of the subgraph of `𝕃_d` induced on a finite set `W`;
* `cubAC_dirSpec d E f`: the directional specialisation of a per-edge series on the edge set `E`;
* `cubAC_corrE d E S = C_G(S; t)`, the directional specialisation of `C_G(S; x) = N_G(S)/P_G`;
* `cubAC_corr d S = C_d(S; t)`, the infinite-lattice correlation: its coefficient of `t^α` is that
  of `C_G(S; t)` for the graph induced on the distance-`|α|` neighbourhood of `S` (Lemma 2.7 shows
  that every larger finite induced subgraph gives the same coefficient);
* `cubAC_C2 r = C_2(r; b, c)` (tex 410-417).

Planar source sets of Section 18 (tex 3573-3592, used in the remark tex 3823-3843): an interplane
edge set `F` is encoded by the pairs `(ℓ, u)` of its edges `{(ℓ, u), (ℓ + 1, u)}`;
`cubAC_fiber F ℓ = F_ℓ` and `cubAC_srcSet F ℓ = S_ℓ(F) = F_{ℓ-1} △ F_ℓ`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

/-! ### The torus `T_L` -/

/-- The reduction `ℤ^d → (ℤ/Lℤ)^d` of the coordinates modulo `L`. -/
def cubAC_proj (d L : ℕ) (v : Fin d → ℤ) : Fin d → ZMod L := fun i ↦ (v i : ZMod L)

open Classical in
/-- The bond `(q, i)` of a torus edge `e = {q, q + e_i}`. For `L ≥ 3` it is unique
(`cubAC_torusBond_edge`); on pairs that are not torus edges the value `(0, 0)` is a placeholder. -/
def cubAC_torusBond {d L : ℕ} [NeZero d] (e : Sym2 (Fin d → ZMod L)) :
    (Fin d → ZMod L) × Fin d :=
  if h : ∃ p : (Fin d → ZMod L) × Fin d, s(p.1, p.1 + Pi.single p.2 1) = e then h.choose
  else (0, 0)

/-- The coordinate direction of a torus edge: `cubAC_torusDir {q, q + e_i} = i` for `L ≥ 3`. -/
def cubAC_torusDir {d L : ℕ} [NeZero d] (e : Sym2 (Fin d → ZMod L)) : Fin d :=
  (cubAC_torusBond e).2

/-- The directional torus polynomial `P_{T_L}(t)`: the specialisation `x_e = t_{dir e}` of the
per-edge even-subgraph polynomial of the torus `T_L` on `(ℤ/Lℤ)^d` (tex 111-115, 142-147). -/
def cubAC_torusP (d L : ℕ) [NeZero d] [NeZero L] : MvPolynomial (Fin d) ℤ :=
  MvPolynomial.rename cubAC_torusDir (cubAA_P (cubAB_torusEdges d L))

/-- The formal logarithm `log P_{T_L}(t) = Σ_{r ≥ 1} (-1)^{r+1} (P_{T_L}(t) - 1)^r / r` in
`ℚ[[t_1, …, t_d]]`. -/
def cubAC_logTorus (d L : ℕ) [NeZero d] [NeZero L] : MvPowerSeries (Fin d) ℚ :=
  (PowerSeries.log ℚ).subst
    (((MvPolynomial.map (Int.castRingHom ℚ) (cubAC_torusP d L) : MvPolynomial (Fin d) ℚ) :
      MvPowerSeries (Fin d) ℚ) - 1)

/-- The isotropic torus polynomial `P_{T_L}(z)`: the specialisation `t_1 = ⋯ = t_d = z` of
`P_{T_L}(t)` (tex 142-147). For `d = 3` it is the library's `torusHtPoly L`
(`cubAC_torusIso_three`). -/
def cubAC_torusIso (d L : ℕ) [NeZero d] [NeZero L] : Polynomial ℤ :=
  MvPolynomial.aeval (fun _ ↦ (Polynomial.X : Polynomial ℤ)) (cubAC_torusP d L)

/-! ### Neighbourhoods and induced subgraphs of `𝕃_d` -/

/-- The `ℓ¹` norm `‖v‖₁ = Σ_i |v_i|` of `v ∈ ℤ^d`; `‖u - v‖₁` is the lattice distance. -/
def cubAC_l1 {d : ℕ} (v : Fin d → ℤ) : ℕ := ∑ i, (v i).natAbs

/-- The lattice ball `{w : ‖w‖₁ ≤ N}` of radius `N` around the origin. -/
def cubAC_ball0 (d N : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ ↦ Finset.Icc (-(N : ℤ)) N).filter fun w ↦ cubAC_l1 w ≤ N

/-- The lattice distance-`N` neighbourhood `{v : ‖v - s‖₁ ≤ N for some s ∈ S}` of a finite set
`S ⊂ ℤ^d`. -/
def cubAC_ball (d N : ℕ) (S : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  S.biUnion fun s ↦ (cubAC_ball0 d N).image (s + ·)

/-- The edge set of the subgraph of `𝕃_d` induced on the finite vertex set `W`: the lattice edges
`{v, v + e_i}` with both ends in `W`. For a box, `cubAB_boxEdges d ℓ = cubAC_indEdges d (box)`. -/
def cubAC_indEdges (d : ℕ) (W : Finset (Fin d → ℤ)) : Finset (Sym2 (Fin d → ℤ)) :=
  ((W ×ˢ Finset.univ).filter fun b : cubAB_Bond d ↦ b.1 + cubAB_unit d b.2 ∈ W).image cubAB_edge

/-! ### Formal correlations -/

/-- The directional specialisation `x_e = t_{dir e}` of a per-edge series `f` of a finite lattice
graph with edge set `E` (the variables of the edges outside `E` are set to `0`). -/
def cubAC_dirSpec (d : ℕ) [NeZero d] (E : Finset (Sym2 (Fin d → ℤ)))
    (f : MvPowerSeries (Sym2 (Fin d → ℤ)) ℤ) : MvPowerSeries (Fin d) ℤ :=
  MvPowerSeries.subst (fun e ↦ if e ∈ E then
    (MvPowerSeries.X (cubAB_dir e) : MvPowerSeries (Fin d) ℤ) else 0) f

/-- The directional source correlation `C_G(S; t) = N_G(S; t) / P_G(t) ∈ ℤ[[t]]` of a finite
lattice graph `G` with edge set `E` (Definition 1.1 and tex 142-147): the directional
specialisation of the per-edge correlation `C_G(S; x)`. -/
def cubAC_corrE (d : ℕ) [NeZero d] (E : Finset (Sym2 (Fin d → ℤ))) (S : Finset (Fin d → ℤ)) :
    MvPowerSeries (Fin d) ℤ :=
  cubAC_dirSpec d E (cubAA_C E S)

/-- The infinite-lattice formal correlation `C_d(S; t) ∈ ℤ[[t]]` (Lemma 2.7, tex 373-379): the
coefficient of `t^α` is the stable value of the coefficient of `t^α` in `C_G(S; t)`, here read off
in the graph induced on the lattice distance-`|α|` neighbourhood of `S`; by
`cubAC_coeff_corrE_eq_corr` every finite induced subgraph containing this neighbourhood gives the
same coefficient. -/
def cubAC_corr (d : ℕ) [NeZero d] (S : Finset (Fin d → ℤ)) : MvPowerSeries (Fin d) ℤ :=
  fun α ↦ MvPowerSeries.coeff α (cubAC_corrE d (cubAC_indEdges d (cubAC_ball d α.degree S)) S)

/-- The planar two-point correlation `C_2(r; b, c) = C_2({0, r}; b, c)` for `r ≠ 0` and
`C_2(0; b, c) = 1` (tex 410-414); the variables `b = X 0`, `c = X 1` are the activities of the
two coordinate directions of the plane. -/
def cubAC_C2 (r : Fin 2 → ℤ) : MvPowerSeries (Fin 2) ℤ :=
  if r = 0 then 1 else cubAC_corr 2 {0, r}

/-! ### Planar source sets of an interplane edge set -/

/-- The level set `F_ℓ = {u : {(ℓ, u), (ℓ + 1, u)} ∈ F}` of an interplane edge set `F`, encoded
by the pairs `(ℓ, u)` of its edges (tex 3573-3582). -/
def cubAC_fiber {V : Type*} [DecidableEq V] (F : Finset (ℕ × V)) (ℓ : ℕ) : Finset V :=
  (F.filter fun p ↦ p.1 = ℓ).image Prod.snd

/-- The planar source set `S_ℓ(F) = F_{ℓ-1} △ F_ℓ` (tex 3583-3589); for `F ⊆ J_{L,V}` the levels
of `F` lie in `[1, L - 1]`, so that `F_0 = F_L = ∅` as in the paper. -/
def cubAC_srcSet {V : Type*} [DecidableEq V] (F : Finset (ℕ × V)) (ℓ : ℕ) : Finset V :=
  symmDiff (cubAC_fiber F (ℓ - 1)) (cubAC_fiber F ℓ)

/-! ### Basic facts -/

/-- The projection is additive. -/
theorem cubAC_proj_add (d L : ℕ) (v w : Fin d → ℤ) :
    cubAC_proj d L (v + w) = cubAC_proj d L v + cubAC_proj d L w := by
  funext i
  simp [cubAC_proj]

/-- The projection of `e_i` is the torus unit vector `e_i`. -/
theorem cubAC_proj_unit (d L : ℕ) (i : Fin d) :
    cubAC_proj d L (cubAB_unit d i) = Pi.single i 1 := by
  funext j
  simp only [cubAC_proj, cubAB_unit_apply, Pi.single_apply]
  split_ifs <;> simp

/-- A box is the induced subgraph on its vertex set. -/
theorem cubAC_boxEdges_eq (d : ℕ) (ℓ : Fin d → ℕ) :
    cubAB_boxEdges d ℓ = cubAC_indEdges d (cubAB_box d ℓ) := rfl

end

end Ising3D
