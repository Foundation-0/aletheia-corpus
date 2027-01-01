import Ising.PaperII.Cubic.FiniteGraphs.Bridge

/-!
# Lattices, boxes, edge multiplicities and translation (stage AB, definitions)

Definitions of Section 1 (tex 103-115) and Section 2 (tex 173-223) of
`manuscript/cubic_ising_ams.tex` for the hypercubic lattice `𝕃_d` on `ℤ^d = Fin d → ℤ`
(the paper uses `d ∈ {2, 3}`; the definitions are uniform in `d`).

* The edge `{v, v + e_i}` of `𝕃_d` is parametrised by the bond `(v, i) : cubAB_Bond d`
  (`cubAB_edge`, injective); `cubAB_latEdges d` is the edge set of `𝕃_d`.
* `cubAB_box d ℓ` is the vertex set `∏_i {0, …, ℓ_i - 1}` of the box `C_ℓ`, `cubAB_boxBonds` and
  `cubAB_boxEdges` are the edges of the induced subgraph; `cubAB_cube d L` is the side vector of the
  cube `C_L`; `cubAB_torusEdges d L` is the edge set of the torus `T_L = (ℤ/Lℤ)^d`.
* `cubAB_dir`, `cubAB_boxPoly`, `cubAB_logBox`: the direction of a lattice edge, the directional
  specialisation `P_{C_ℓ}(t)` of the per-edge polynomial of a box, and `log P_{C_ℓ}(t)`.
* An edge multiplicity is `ν : cubAB_Bond d →₀ ℕ` (the paper's `ν : E(𝕃_d) → ℕ` with finite
  support; the paper also requires the support to be nonempty, which is stated as `ν ≠ 0` where
  it matters). `cubAB_toEdge ν` is the same multiplicity on the edges `Sym2 (Fin d → ℤ)`, the
  index type of stage AA; `|ν| = ν.degree`, `α(ν) = cubAB_alpha ν`, `λ(ν) = cubAB_lam ν`,
  evenness `cubAB_IsEven`, connectedness of the support graph `cubAB_IsConn`.
* `cubAB_verts`, `cubAB_lo`, `cubAB_hi`, `cubAB_span`: the support vertices, the minimal and
  maximal coordinates, and the span `s_i(ν) = max v_i - min v_i` (tex 217-219).
* `cubAB_translate v ν` is the translate of `ν` by `v ∈ ℤ^d` (tex 220-222), `cubAB_transSetoid`
  the orbit relation and `cubAB_Orbit d` the type of translation classes `[ν]`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

/-! ### The lattice `𝕃_d` -/

/-- The `i`-th coordinate vector `e_i` of `ℤ^d`. -/
def cubAB_unit (d : ℕ) (i : Fin d) : Fin d → ℤ := Pi.single i 1

/-- A bond `(v, i)` of `𝕃_d`: it stands for the edge `{v, v + e_i}` of direction `i`. -/
abbrev cubAB_Bond (d : ℕ) : Type := (Fin d → ℤ) × Fin d

/-- The edge `{v, v + e_i}` of the bond `(v, i)`. -/
def cubAB_edge {d : ℕ} (b : cubAB_Bond d) : Sym2 (Fin d → ℤ) := s(b.1, b.1 + cubAB_unit d b.2)

/-- The edge set `{{v, v + e_i} : v ∈ ℤ^d, 1 ≤ i ≤ d}` of the lattice `𝕃_d` (tex 103-108). -/
def cubAB_latEdges (d : ℕ) : Set (Sym2 (Fin d → ℤ)) := Set.range (@cubAB_edge d)

/-- The vertex set `∏_i {0, …, ℓ_i - 1}` of the box `C_ℓ` (tex 108-111). -/
def cubAB_box (d : ℕ) (ℓ : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i ↦ Finset.Ico (0 : ℤ) (ℓ i)

/-- The bonds `(v, i)` with both ends `v, v + e_i` in the box `C_ℓ`. -/
def cubAB_boxBonds (d : ℕ) (ℓ : Fin d → ℕ) : Finset (cubAB_Bond d) :=
  (cubAB_box d ℓ ×ˢ Finset.univ).filter fun b ↦ b.1 + cubAB_unit d b.2 ∈ cubAB_box d ℓ

/-- The edge set of the box `C_ℓ`, the subgraph of `𝕃_d` induced on `cubAB_box d ℓ`. -/
def cubAB_boxEdges (d : ℕ) (ℓ : Fin d → ℕ) : Finset (Sym2 (Fin d → ℤ)) :=
  (cubAB_boxBonds d ℓ).image cubAB_edge

/-- The side vector `(L, …, L)` of the cube `C_L`. -/
def cubAB_cube (d L : ℕ) : Fin d → ℕ := fun _ ↦ L

/-- The edge set of the torus `T_L` on `(ℤ/Lℤ)^d`: each vertex is joined to its translates by
`± e_i` (tex 111-115; the paper takes `L ≥ 3`, where each edge has a unique direction). -/
def cubAB_torusEdges (d L : ℕ) [NeZero L] : Finset (Sym2 (Fin d → ZMod L)) :=
  Finset.univ.image fun p : (Fin d → ZMod L) × Fin d ↦ s(p.1, p.1 + Pi.single p.2 1)

/-- The direction of a lattice edge: `cubAB_dir {v, v + e_i} = i` (`cubAB_dir_edge`); value `0`
on pairs that are not lattice edges. -/
def cubAB_dir {d : ℕ} [NeZero d] (e : Sym2 (Fin d → ℤ)) : Fin d :=
  open Classical in if h : ∃ b : cubAB_Bond d, cubAB_edge b = e then h.choose.2 else 0

/-- The directional specialisation `P_{C_ℓ}(t)`, `x_e = t_{dir e}`, of the per-edge even-subgraph
polynomial of the box `C_ℓ` (tex 142-147). -/
def cubAB_boxPoly (d : ℕ) [NeZero d] (ℓ : Fin d → ℕ) : MvPolynomial (Fin d) ℤ :=
  MvPolynomial.rename cubAB_dir (cubAA_P (cubAB_boxEdges d ℓ))

/-- The formal logarithm `log P_{C_ℓ}(t) = Σ_{r ≥ 1} (-1)^{r+1} (P_{C_ℓ}(t) - 1)^r / r` in
`ℚ[[t_1, …, t_d]]`. -/
def cubAB_logBox (d : ℕ) [NeZero d] (ℓ : Fin d → ℕ) : MvPowerSeries (Fin d) ℚ :=
  (PowerSeries.log ℚ).subst
    (((MvPolynomial.map (Int.castRingHom ℚ) (cubAB_boxPoly d ℓ) : MvPolynomial (Fin d) ℚ) :
      MvPowerSeries (Fin d) ℚ) - 1)

/-! ### Edge multiplicities -/

/-- The multiplicity `ν` as a function on edges `Sym2 (Fin d → ℤ)` (the index type of the
per-edge polynomials of stage AA). -/
def cubAB_toEdge {d : ℕ} (ν : cubAB_Bond d →₀ ℕ) : Sym2 (Fin d → ℤ) →₀ ℕ :=
  ν.mapDomain cubAB_edge

/-- The connected coefficient `λ(ν) = [x^ν] log P_G(x)` of a lattice edge multiplicity
(tex 182-191), computed in its support graph. -/
def cubAB_lam {d : ℕ} (ν : cubAB_Bond d →₀ ℕ) : ℚ := cubAA_lam (cubAB_toEdge ν)

/-- The directional degrees `α_i(ν) = Σ_{e of direction i} ν_e` (tex 176-179). -/
def cubAB_alpha {d : ℕ} (ν : cubAB_Bond d →₀ ℕ) : Fin d →₀ ℕ := ν.mapDomain Prod.snd

/-- The multiplicity `ν` is even: `Σ_{e ∋ v} ν_e` is even at every vertex (tex 180-181). -/
def cubAB_IsEven {d : ℕ} (ν : cubAB_Bond d →₀ ℕ) : Prop := cubAA_IsEvenMult (cubAB_toEdge ν)

/-- The support graph of `ν` (edges `{e : ν_e > 0}` and their vertices) is connected. -/
def cubAB_IsConn {d : ℕ} (ν : cubAB_Bond d →₀ ℕ) : Prop :=
  cubAA_IsConn (cubAB_toEdge ν).support

/-- The vertex set `V(ν)` of the support graph of `ν`: the ends of the bonds of the support. -/
def cubAB_verts {d : ℕ} (ν : cubAB_Bond d →₀ ℕ) : Finset (Fin d → ℤ) :=
  ν.support.biUnion fun b ↦ {b.1, b.1 + cubAB_unit d b.2}

/-- The minimal `i`-th coordinate `min_{v ∈ V(ν)} v_i` of a support vertex (`0` if `ν = 0`). -/
def cubAB_lo {d : ℕ} (ν : cubAB_Bond d →₀ ℕ) (i : Fin d) : ℤ :=
  if h : (cubAB_verts ν).Nonempty then (cubAB_verts ν).inf' h fun x ↦ x i else 0

/-- The maximal `i`-th coordinate `max_{v ∈ V(ν)} v_i` of a support vertex (`0` if `ν = 0`). -/
def cubAB_hi {d : ℕ} (ν : cubAB_Bond d →₀ ℕ) (i : Fin d) : ℤ :=
  if h : (cubAB_verts ν).Nonempty then (cubAB_verts ν).sup' h fun x ↦ x i else 0

/-- The span `s_i(ν) = max_{v ∈ V(ν)} v_i - min_{v ∈ V(ν)} v_i` in direction `i` (tex 217-219). -/
def cubAB_span {d : ℕ} (ν : cubAB_Bond d →₀ ℕ) (i : Fin d) : ℕ :=
  (cubAB_hi ν i - cubAB_lo ν i).toNat

/-! ### Translation -/

/-- The translate `(v + w, i)` of the bond `(v, i)` by `w`. -/
def cubAB_shift {d : ℕ} (w : Fin d → ℤ) (b : cubAB_Bond d) : cubAB_Bond d := (b.1 + w, b.2)

/-- Translation of edge multiplicities by `w ∈ ℤ^d`: the support is translated and the values
are kept (tex 220-222). -/
def cubAB_translate {d : ℕ} (w : Fin d → ℤ) (ν : cubAB_Bond d →₀ ℕ) : cubAB_Bond d →₀ ℕ :=
  ν.mapDomain (cubAB_shift w)

/-- The orbit `[ν] = {ν translated by w : w ∈ ℤ^d}` of `ν` under translation. -/
def cubAB_orbit {d : ℕ} (ν : cubAB_Bond d →₀ ℕ) : Set (cubAB_Bond d →₀ ℕ) :=
  Set.range fun w ↦ cubAB_translate w ν

/-- Translation by `0` is the identity on bonds. -/
theorem cubAB_shift_zero {d : ℕ} : cubAB_shift (0 : Fin d → ℤ) = id := by
  funext b
  simp [cubAB_shift]

/-- Translating by `v + w` is translating by `v`, then by `w`. -/
theorem cubAB_shift_add {d : ℕ} (v w : Fin d → ℤ) :
    cubAB_shift (v + w) = cubAB_shift w ∘ cubAB_shift v := by
  funext b
  simp [cubAB_shift, add_assoc]

/-- Translation of bonds is injective. -/
theorem cubAB_shift_injective {d : ℕ} (w : Fin d → ℤ) : Function.Injective (cubAB_shift w) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  simp only [cubAB_shift, Prod.mk.injEq, add_left_inj] at h
  rw [h.1, h.2]

/-- Translation by `0` is the identity. -/
theorem cubAB_translate_zero {d : ℕ} (ν : cubAB_Bond d →₀ ℕ) : cubAB_translate 0 ν = ν := by
  rw [cubAB_translate, cubAB_shift_zero, Finsupp.mapDomain_id]

/-- Translation is an action of `ℤ^d`: translating by `v + w` is translating by `v`, then
by `w`. -/
theorem cubAB_translate_add {d : ℕ} (v w : Fin d → ℤ) (ν : cubAB_Bond d →₀ ℕ) :
    cubAB_translate (v + w) ν = cubAB_translate w (cubAB_translate v ν) := by
  rw [cubAB_translate, cubAB_shift_add, Finsupp.mapDomain_comp]
  rfl

/-- Translating back: `ν` translated by `w`, then by `-w`, is `ν`. -/
theorem cubAB_translate_neg_translate {d : ℕ} (w : Fin d → ℤ) (ν : cubAB_Bond d →₀ ℕ) :
    cubAB_translate (-w) (cubAB_translate w ν) = ν := by
  rw [← cubAB_translate_add, add_neg_cancel, cubAB_translate_zero]

/-- The orbit relation of the translation action: `ν ∼ μ` iff `μ` is a translate of `ν`. -/
def cubAB_transSetoid (d : ℕ) : Setoid (cubAB_Bond d →₀ ℕ) where
  r ν μ := ∃ w, cubAB_translate w ν = μ
  iseqv := ⟨fun ν ↦ ⟨0, cubAB_translate_zero ν⟩,
    fun {ν μ} ⟨w, h⟩ ↦ ⟨-w, by rw [← h, cubAB_translate_neg_translate]⟩,
    fun {ν μ κ} ⟨v, h₁⟩ ⟨w, h₂⟩ ↦ ⟨v + w, by rw [cubAB_translate_add, h₁, h₂]⟩⟩

/-- The translation classes `[ν]` of edge multiplicities on `𝕃_d`. -/
abbrev cubAB_Orbit (d : ℕ) : Type := Quotient (cubAB_transSetoid d)

/-- The class of `μ` is the class of `ν` iff `μ` is a translate of `ν`. -/
theorem cubAB_mk_eq_mk_iff {d : ℕ} (ν μ : cubAB_Bond d →₀ ℕ) :
    (⟦ν⟧ : cubAB_Orbit d) = ⟦μ⟧ ↔ ∃ w, cubAB_translate w ν = μ :=
  Quotient.eq

/-- The orbit `[ν]` is the set of multiplicities with the same class as `ν`. -/
theorem cubAB_mem_orbit_iff {d : ℕ} (ν μ : cubAB_Bond d →₀ ℕ) :
    μ ∈ cubAB_orbit ν ↔ (⟦ν⟧ : cubAB_Orbit d) = ⟦μ⟧ := by
  rw [cubAB_mk_eq_mk_iff]
  rfl

end

end Ising3D
