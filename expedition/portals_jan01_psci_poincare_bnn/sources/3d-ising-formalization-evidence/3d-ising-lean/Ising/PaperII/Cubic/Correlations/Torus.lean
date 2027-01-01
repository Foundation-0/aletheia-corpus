import Ising.PaperII.Cubic.Correlations.Definitions
import Ising.PaperII.Cubic.FiniteGraphs.Corr

/-!
# Exact torus stabilisation (stage AC, Lemma 2.6, first part)

`manuscript/cubic_ising_ams.tex`, Lemma 2.6 (`lem:locality-torus`, tex 320-371): for `L ≥ 3` and
every directional degree `α` with `|α| < L`,

`[t^α] log P_{T_L}(t) = L^d [t^α] Φ_d(t)`   (`cubAC_coeff_logTorus_eq`),

hence `L^{-d} log P_{T_L}(t) ≡ Φ_d(t) mod 𝔪^{N+1}` whenever `N < L` (the paper assumes `L > 2N`).

## Proof

Restricting the per-edge logarithm of the torus to the directional variables,
`[t^α] log P_{T_L}(t) = Σ_μ λ(μ)` over the multiplicities `μ` on the torus edges with directional
degrees `α` (`cubAC_coeff_logTorus`). The right-hand side `L^d Σ_{[ν]} λ(ν)` is a sum over pairs
`(ρ, a)` of a normal representative `ρ` of a class and a torus position `a`. The placement
`(ρ, a) ↦ π_a(ρ)` (`cubAC_place`, `π_a(v) = (v mod L) + a`) is a bijection between the pairs with
`λ(ρ) ≠ 0` and the torus multiplicities with `λ(μ) ≠ 0`, and it preserves `λ`:

* *lifting* (`cubAC_lift`): a torus multiplicity with fewer than `L` support edges misses, in each
  direction `i`, some value `c_i` of the `i`-th coordinate of the bases of its direction-`i` edges
  (a gap, `cubAC_exists_gap`). Cutting the circle `ℤ/Lℤ` at `c_i` gives an injective section
  `ℤ/Lℤ → ℤ` that maps every support edge to a lattice edge (`cubAC_lift_add_unit`). Since `λ` is
  invariant under injective relabelling (`cubAB_lam_mapDomain`), the lift has the same `λ`;
* *uniqueness* (`cubAC_lift_place`): for a connected `ρ` the lift of `π_a(ρ)` is a translate of `ρ`,
  because along every bond of `ρ` the composite map moves by the same unit vector (`cubAC_rigid`);
  normal representatives and the absence of translational stabilisers then recover `(ρ, a)`.

This replaces the paper's spanning-tree argument by the gap section; the threshold `|α| < L`
is the one of the library's isotropic `torusHt_coeff_graphLog_eq`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

variable {d L : ℕ}

/-! ### Torus bonds and directions -/

/-- For `L ≥ 3` the bond of the torus edge `{q, q + e_i}` is `(q, i)`. -/
theorem cubAC_torusBond_edge [NeZero d] (hL : 3 ≤ L) (p : (Fin d → ZMod L) × Fin d) :
    cubAC_torusBond (s(p.1, p.1 + Pi.single p.2 1)) = p := by
  unfold cubAC_torusBond
  split_ifs with h
  · exact cubAB_torus_edge_injective hL h.choose_spec
  · exact absurd ⟨p, rfl⟩ h

/-- For `L ≥ 3` the bond of the torus edge `{q, q + e_i}` is `(q, i)` (pair form). -/
theorem cubAC_torusBond_pair [NeZero d] (hL : 3 ≤ L) (q : Fin d → ZMod L) (i : Fin d) :
    cubAC_torusBond (s(q, q + Pi.single i 1)) = (q, i) :=
  cubAC_torusBond_edge hL (q, i)

/-- For `L ≥ 3` the direction of the torus edge `{q, q + e_i}` is `i`. -/
theorem cubAC_torusDir_edge [NeZero d] (hL : 3 ≤ L) (q : Fin d → ZMod L) (i : Fin d) :
    cubAC_torusDir (s(q, q + Pi.single i 1)) = i := by
  rw [cubAC_torusDir, cubAC_torusBond_pair hL q i]

/-- The torus edges are the pairs `{q, q + e_i}`. -/
theorem cubAC_mem_torusEdges [NeZero L] {e : Sym2 (Fin d → ZMod L)} :
    e ∈ cubAB_torusEdges d L ↔
      ∃ p : (Fin d → ZMod L) × Fin d, s(p.1, p.1 + Pi.single p.2 1) = e := by
  simp [cubAB_torusEdges]

/-- A torus edge is the edge of its bond. -/
theorem cubAC_torusEdge_eq [NeZero d] [NeZero L] (hL : 3 ≤ L) {e : Sym2 (Fin d → ZMod L)}
    (he : e ∈ cubAB_torusEdges d L) :
    s((cubAC_torusBond e).1, (cubAC_torusBond e).1 + Pi.single (cubAC_torusBond e).2 1) = e := by
  obtain ⟨p, rfl⟩ := cubAC_mem_torusEdges.1 he
  rw [cubAC_torusBond_edge hL p]

/-! ### The torus logarithm as a sum of connected coefficients -/

/-- The multiplicities `μ` on the torus edges with directional degrees `α` (and `|μ| = |α|`). -/
def cubAC_torusMults (d L : ℕ) [NeZero d] [NeZero L] (α : Fin d →₀ ℕ) :
    Finset (Sym2 (Fin d → ZMod L) →₀ ℕ) :=
  ((cubAB_torusEdges d L).finsuppAntidiag α.degree).filter fun μ ↦ μ.mapDomain cubAC_torusDir = α

/-- `log P_{T_L}(t)` is the directional specialisation `x_e = t_{dir e}` (torus edges; `0` for the
other variables) of the per-edge logarithm `log P_{T_L}(x)`. -/
theorem cubAC_logTorus_eq_subst [NeZero d] [NeZero L] :
    cubAC_logTorus d L = MvPowerSeries.subst (fun e ↦ if e ∈ cubAB_torusEdges d L then
      (MvPowerSeries.X (cubAC_torusDir e) : MvPowerSeries (Fin d) ℚ) else 0)
      (cubAA_logP (cubAB_torusEdges d L)) := by
  have ha := cubAA_hasSubst_restrict (cubAB_torusEdges d L)
    (fun e ↦ (MvPowerSeries.X (cubAC_torusDir e) : MvPowerSeries (Fin d) ℚ))
    fun _ ↦ MvPowerSeries.constantCoeff_X _
  rw [cubAA_subst_logP _ ha, cubAA_aeval_map_P_congr _
    (b := fun e ↦ (MvPowerSeries.X (cubAC_torusDir e) : MvPowerSeries (Fin d) ℚ))
    fun e he ↦ by simp only [he, ↓reduceIte], cubAB_aeval_X_comp, ← MvPolynomial.map_rename]
  rfl

/-- `[t^α] log P_{T_L}(t) = Σ λ(μ)` over the multiplicities `μ` on the torus edges with
directional degrees `α`. -/
theorem cubAC_coeff_logTorus [NeZero d] [NeZero L] (α : Fin d →₀ ℕ) :
    MvPowerSeries.coeff α (cubAC_logTorus d L) = ∑ μ ∈ cubAC_torusMults d L α, cubAA_lam μ := by
  rw [cubAC_logTorus_eq_subst, cubAA_coeff_subst_restrict]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  exact cubAA_coeff_logP_eq_lam (Finset.mem_finsuppAntidiag.1 (Finset.mem_filter.1 hμ).1).2

/-- Membership in `cubAC_torusMults d L α`. -/
theorem cubAC_mem_torusMults [NeZero d] [NeZero L] {α : Fin d →₀ ℕ}
    {μ : Sym2 (Fin d → ZMod L) →₀ ℕ} :
    μ ∈ cubAC_torusMults d L α ↔ μ.support ⊆ cubAB_torusEdges d L ∧ μ.degree = α.degree ∧
      μ.mapDomain cubAC_torusDir = α := by
  simp only [cubAC_torusMults, Finset.mem_filter, Finset.mem_finsuppAntidiag]
  have key : μ.support ⊆ cubAB_torusEdges d L → (cubAB_torusEdges d L).sum μ = μ.degree :=
    fun h ↦ (Finset.sum_subset h fun _ _ he ↦ Finsupp.notMem_support_iff.1 he).symm
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h2, by rw [← key h2, h1], h3⟩
  · rintro ⟨h2, h1, h3⟩
    exact ⟨⟨by rw [key h2, h1], h2⟩, h3⟩

/-! ### Placements of lattice multiplicities on the torus -/

/-- The map `π_a : ℤ^d → (ℤ/Lℤ)^d`, `v ↦ (v mod L) + a`. -/
def cubAC_shiftProj (d L : ℕ) (a : Fin d → ZMod L) (v : Fin d → ℤ) : Fin d → ZMod L :=
  cubAC_proj d L v + a

/-- The placement `π_a(ρ)` of a lattice multiplicity `ρ` on the torus at position `a`. -/
def cubAC_place (d L : ℕ) (ρ : cubAB_Bond d →₀ ℕ) (a : Fin d → ZMod L) :
    Sym2 (Fin d → ZMod L) →₀ ℕ :=
  (cubAB_toEdge ρ).mapDomain (Sym2.map (cubAC_shiftProj d L a))

/-- `π_a(v + e_i) = π_a(v) + e_i`. -/
theorem cubAC_shiftProj_add_unit (a : Fin d → ZMod L) (v : Fin d → ℤ) (i : Fin d) :
    cubAC_shiftProj d L a (v + cubAB_unit d i) = cubAC_shiftProj d L a v + Pi.single i 1 := by
  rw [cubAC_shiftProj, cubAC_shiftProj, cubAC_proj_add, cubAC_proj_unit, add_right_comm]

/-- The image of the lattice edge of the bond `(v, i)` is the torus edge `{π_a v, π_a v + e_i}`. -/
theorem cubAC_map_edge (a : Fin d → ZMod L) (b : cubAB_Bond d) :
    Sym2.map (cubAC_shiftProj d L a) (cubAB_edge b) =
      s(cubAC_shiftProj d L a b.1, cubAC_shiftProj d L a b.1 + Pi.single b.2 1) := by
  rw [cubAB_edge, Sym2.map_mk, cubAC_shiftProj_add_unit]

/-- For an `ℕ`-valued multiplicity, the image of a support element lies in the support of the
pushforward. -/
theorem cubAC_mem_support_mapDomain {α β : Type*} (f : α → β) {g : α →₀ ℕ} {x : α}
    (hx : x ∈ g.support) : f x ∈ (g.mapDomain f).support := by
  classical
  rw [Finsupp.mem_support_iff] at hx ⊢
  have h : g x ≤ g.mapDomain f (f x) := by
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
    calc g x = (Finsupp.single (f x) (g x)) (f x) := by simp
      _ ≤ ∑ a ∈ g.support, (Finsupp.single (f a) (g a)) (f x) :=
        Finset.single_le_sum (f := fun a ↦ (Finsupp.single (f a) (g a)) (f x))
          (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.2 hx)
  omega

/-! ### Lifting the torus to the lattice -/

/-- The lift of `(ℤ/Lℤ)^d` to `ℤ^d` cut at `c`: the `i`-th coordinate is the representative in
`[c_i + 1, c_i + L]`. -/
def cubAC_lift (c q : Fin d → ZMod L) : Fin d → ℤ :=
  fun i ↦ ((c i).val : ℤ) + 1 + ((q i - c i - 1).val : ℤ)

/-- The lift is a section of the projection. -/
theorem cubAC_proj_lift [NeZero L] (c q : Fin d → ZMod L) :
    cubAC_proj d L (cubAC_lift c q) = q := by
  funext i
  simp only [cubAC_proj, cubAC_lift, Int.cast_add, Int.cast_natCast, Int.cast_one,
    ZMod.natCast_zmod_val]
  ring

/-- The lift is injective. -/
theorem cubAC_lift_injective [NeZero L] (c : Fin d → ZMod L) :
    Function.Injective (cubAC_lift c) := fun q q' h ↦ by
  rw [← cubAC_proj_lift c q, h, cubAC_proj_lift]

/-- `(x + 1).val = x.val + 1` unless `x + 1 = 0`. -/
theorem cubAC_val_add_one [NeZero L] (x : ZMod L) (hx : x + 1 ≠ 0) :
    ((x + 1).val : ℤ) = x.val + 1 := by
  have hlt : x.val + 1 < L := by
    by_contra h
    have hv : x.val + 1 = L := by have := ZMod.val_lt x; omega
    refine hx ?_
    rw [← ZMod.natCast_zmod_val x, ← Nat.cast_one, ← Nat.cast_add, hv, ZMod.natCast_self]
  have h : x + 1 = ((x.val + 1 : ℕ) : ZMod L) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  rw [h, ZMod.val_natCast_of_lt hlt]
  push_cast
  ring

/-- Away from the cut, the lift maps the torus edge `{q, q + e_i}` to the lattice edge
`{lift q, lift q + e_i}`. -/
theorem cubAC_lift_add_unit [NeZero L] (c q : Fin d → ZMod L) (i : Fin d) (hq : q i ≠ c i) :
    cubAC_lift c (q + Pi.single i 1) = cubAC_lift c q + cubAB_unit d i := by
  funext j
  simp only [cubAC_lift, Pi.add_apply, cubAB_unit_apply]
  by_cases hji : j = i
  · subst hji
    simp only [Pi.single_eq_same, ↓reduceIte]
    have h1 : q j + 1 - c j - 1 = (q j - c j - 1) + 1 := by ring
    have h2 : q j - c j - 1 + 1 ≠ 0 := by
      rw [sub_add_cancel]
      exact sub_ne_zero.2 hq
    rw [h1, cubAC_val_add_one _ h2]
    ring
  · simp only [Pi.single_eq_of_ne hji, add_zero, hji, ↓reduceIte]

/-- `c` is a gap of the torus multiplicity `μ`: no support edge of direction `i` has its base on
the cut `x_i = c_i`. -/
def cubAC_IsGap [NeZero d] (c : Fin d → ZMod L) (μ : Sym2 (Fin d → ZMod L) →₀ ℕ) : Prop :=
  ∀ e ∈ μ.support, (cubAC_torusBond e).1 (cubAC_torusBond e).2 ≠ c (cubAC_torusBond e).2

/-- A torus multiplicity with fewer than `L` support edges has a gap. -/
theorem cubAC_exists_gap [NeZero d] [NeZero L] (μ : Sym2 (Fin d → ZMod L) →₀ ℕ)
    (hμ : μ.support.card < L) : ∃ c : Fin d → ZMod L, cubAC_IsGap c μ := by
  classical
  have h : ∀ i : Fin d, ∃ x : ZMod L, x ∉ μ.support.image fun e ↦ (cubAC_torusBond e).1 i := by
    intro i
    obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := μ.support.image fun e ↦ (cubAC_torusBond e).1 i) (t := Finset.univ)
      (by rw [Finset.card_univ, ZMod.card]; exact Finset.card_image_le.trans_lt hμ)
    exact ⟨x, hx⟩
  choose c hc using h
  exact ⟨c, fun e he h ↦ hc _ (Finset.mem_image.2 ⟨e, he, h⟩)⟩

/-- The bond of the lift of a torus edge. -/
def cubAC_liftBond [NeZero d] (c : Fin d → ZMod L) (e : Sym2 (Fin d → ZMod L)) : cubAB_Bond d :=
  (cubAC_lift c (cubAC_torusBond e).1, (cubAC_torusBond e).2)

/-- Away from the cut, the lift of a torus edge is the lattice edge of its lifted bond. -/
theorem cubAC_edge_liftBond [NeZero d] [NeZero L] (hL : 3 ≤ L) (c : Fin d → ZMod L)
    {e : Sym2 (Fin d → ZMod L)} (he : e ∈ cubAB_torusEdges d L)
    (hc : (cubAC_torusBond e).1 (cubAC_torusBond e).2 ≠ c (cubAC_torusBond e).2) :
    cubAB_edge (cubAC_liftBond c e) = Sym2.map (cubAC_lift c) e := by
  conv_rhs => rw [← cubAC_torusEdge_eq hL he]
  rw [Sym2.map_mk, cubAC_lift_add_unit c _ _ hc]
  rfl

/-- The lift of a torus multiplicity with a gap is a lattice multiplicity. -/
theorem cubAC_toEdge_lift [NeZero d] [NeZero L] (hL : 3 ≤ L) {μ : Sym2 (Fin d → ZMod L) →₀ ℕ}
    (hμ : μ.support ⊆ cubAB_torusEdges d L) {c : Fin d → ZMod L} (hgap : cubAC_IsGap c μ) :
    cubAB_toEdge (μ.mapDomain (cubAC_liftBond c)) = μ.mapDomain (Sym2.map (cubAC_lift c)) := by
  rw [cubAB_toEdge, ← Finsupp.mapDomain_comp]
  exact Finsupp.mapDomain_congr rfl fun e he ↦ cubAC_edge_liftBond hL c (hμ he) (hgap e he)

/-- The lift has the directional degrees of the torus multiplicity. -/
theorem cubAC_alpha_lift [NeZero d] (μ : Sym2 (Fin d → ZMod L) →₀ ℕ) (c : Fin d → ZMod L) :
    cubAB_alpha (μ.mapDomain (cubAC_liftBond c)) = μ.mapDomain cubAC_torusDir := by
  rw [cubAB_alpha, ← Finsupp.mapDomain_comp]
  rfl

/-! ### Rigidity of connected lifts -/

/-- **Rigidity**: if a map `ψ : ℤ^d → ℤ^d` satisfies `ψ(v + e_i) = ψ(v) + e_i` along every bond
`(v, i)` of a connected multiplicity `ρ`, then `ψ` is a translation on the support vertices. -/
theorem cubAC_rigid {ρ : cubAB_Bond d →₀ ℕ} (hc : cubAB_IsConn ρ)
    (ψ : (Fin d → ℤ) → Fin d → ℤ)
    (hψ : ∀ b ∈ ρ.support, ψ (b.1 + cubAB_unit d b.2) = ψ b.1 + cubAB_unit d b.2) :
    ∃ w : Fin d → ℤ, ∀ v ∈ cubAB_verts ρ, ψ v = v + w := by
  classical
  by_cases hne : (cubAB_verts ρ).Nonempty
  · obtain ⟨u, hu⟩ := hne
    refine ⟨ψ u - u, fun v hv ↦ ?_⟩
    set G := SimpleGraph.fromEdgeSet ((cubAB_toEdge ρ).support : Set (Sym2 (Fin d → ℤ)))
    have hadj : ∀ x y, G.Adj x y → ψ y - y = ψ x - x := by
      intro x y h
      rw [SimpleGraph.fromEdgeSet_adj] at h
      obtain ⟨hxy, -⟩ := h
      rw [Finset.mem_coe, cubAB_support_toEdge] at hxy
      obtain ⟨b, hb, he⟩ := Finset.mem_image.1 hxy
      have h1 := hψ b hb
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [h1]
        abel
      · rw [h1]
        abel
    have key : ∀ x y (p : G.Walk x y), ψ y - y = ψ x - x := by
      intro x y p
      induction p with
      | nil => rfl
      | cons h _ ih => exact ih.trans (hadj _ _ h)
    obtain ⟨p⟩ := hc u (by rwa [← cubAB_verts_eq]) v (by rwa [← cubAB_verts_eq])
    rw [← key u v p]
    abel
  · exact ⟨0, fun v hv ↦ absurd ⟨v, hv⟩ hne⟩

/-- **Lifting a placement**: for a connected `ρ` and a gap `c` of `π_a(ρ)`, the lift of `π_a(ρ)`
is a translate `τ_w ρ`, and `lift ∘ π_a` is the translation by `w` on the vertices of `ρ`. -/
theorem cubAC_lift_place [NeZero d] [NeZero L] (hL : 3 ≤ L) {ρ : cubAB_Bond d →₀ ℕ}
    (hc : cubAB_IsConn ρ) (a : Fin d → ZMod L) {c : Fin d → ZMod L}
    (hgap : cubAC_IsGap c (cubAC_place d L ρ a)) :
    ∃ w : Fin d → ℤ, (∀ v ∈ cubAB_verts ρ, cubAC_lift c (cubAC_shiftProj d L a v) = v + w) ∧
      (cubAC_place d L ρ a).mapDomain (Sym2.map (cubAC_lift c)) =
        cubAB_toEdge (cubAB_translate w ρ) := by
  have hψ : ∀ b ∈ ρ.support, cubAC_lift c (cubAC_shiftProj d L a (b.1 + cubAB_unit d b.2)) =
      cubAC_lift c (cubAC_shiftProj d L a b.1) + cubAB_unit d b.2 := by
    intro b hb
    have hmem : Sym2.map (cubAC_shiftProj d L a) (cubAB_edge b) ∈
        (cubAC_place d L ρ a).support := by
      refine cubAC_mem_support_mapDomain _ ?_
      rw [cubAB_support_toEdge]
      exact Finset.mem_image_of_mem _ hb
    have h := hgap _ hmem
    rw [cubAC_map_edge, cubAC_torusBond_pair hL] at h
    rw [cubAC_shiftProj_add_unit]
    exact cubAC_lift_add_unit c _ b.2 h
  obtain ⟨w, hw⟩ := cubAC_rigid hc (fun v ↦ cubAC_lift c (cubAC_shiftProj d L a v)) hψ
  refine ⟨w, hw, ?_⟩
  rw [cubAC_place, ← Finsupp.mapDomain_comp, cubAB_toEdge_translate]
  refine Finsupp.mapDomain_congr rfl fun e he ↦ ?_
  rw [cubAB_support_toEdge] at he
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 he
  have h1 : b.1 ∈ cubAB_verts ρ := cubAB_mem_verts.2 ⟨b, hb, Or.inl rfl⟩
  have h2 : b.1 + cubAB_unit d b.2 ∈ cubAB_verts ρ := cubAB_mem_verts.2 ⟨b, hb, Or.inr rfl⟩
  simp only [Function.comp_apply, cubAB_edge, Sym2.map_mk]
  rw [hw _ h1, hw _ h2]

/-! ### Counting placements -/

/-- The number of torus positions is `L^d`. -/
theorem cubAC_card_torus [NeZero L] :
    (Finset.univ : Finset (Fin d → ZMod L)).card = L ^ d := by
  rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- **Torus placement**: for `L ≥ 3` and `|α| < L`, the sum of `λ(μ)` over the torus multiplicities
with directional degrees `α` is `L^d Σ_{[ν]} λ(ν)`, the class sum over the normal representatives
`ρ` of the classes with `α(ρ) = α`: every class has exactly `L^d` torus placements, and every
torus multiplicity with `λ(μ) ≠ 0` is one of them. -/
theorem cubAC_sum_torusMults [NeZero d] [NeZero L] (hL : 3 ≤ L) (α : Fin d →₀ ℕ)
    (hα : α.degree < L) :
    ∑ μ ∈ cubAC_torusMults d L α, cubAA_lam μ =
      (L : ℚ) ^ d * ∑ ρ ∈ cubAB_normReps d α, cubAB_lam ρ := by
  classical
  have hR : (L : ℚ) ^ d * ∑ ρ ∈ cubAB_normReps d α, cubAB_lam ρ =
      ∑ x ∈ cubAB_normReps d α ×ˢ (Finset.univ : Finset (Fin d → ZMod L)), cubAB_lam x.1 := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    dsimp only
    rw [Finset.sum_const, cubAC_card_torus, nsmul_eq_mul]
    push_cast
    ring
  -- the degree of a placement
  have hdeg : ∀ ρ : cubAB_Bond d →₀ ℕ, ∀ a : Fin d → ZMod L,
      (cubAC_place d L ρ a).degree = ρ.degree := by
    intro ρ a
    rw [cubAC_place, Finsupp.degree_mapDomain, cubAB_toEdge, Finsupp.degree_mapDomain]
  -- a gap for a placement of a normal representative
  have hgap : ∀ ρ ∈ cubAB_normReps d α, ∀ a : Fin d → ZMod L,
      ∃ c : Fin d → ZMod L, cubAC_IsGap c (cubAC_place d L ρ a) := by
    intro ρ hρ a
    refine cubAC_exists_gap _ ?_
    refine (cubAA_card_support_le_degree _).trans_lt ?_
    rw [hdeg, (cubAB_mem_normReps.1 hρ).2.1]
    exact hα
  -- `λ` of a placement
  have hlam : ∀ ρ ∈ cubAB_normReps d α, cubAB_IsConn ρ → ∀ a : Fin d → ZMod L,
      cubAB_lam ρ = cubAA_lam (cubAC_place d L ρ a) := by
    intro ρ hρ hc a
    obtain ⟨c, hc'⟩ := hgap ρ hρ a
    obtain ⟨w, -, hmap⟩ := cubAC_lift_place hL hc a hc'
    rw [← cubAB_lam_mapDomain _ (cubAC_lift_injective c), hmap, ← cubAB_lam,
      cubAB_lam_translate]
  rw [hR]
  symm
  refine Finset.sum_bij_ne_zero (fun x _ _ ↦ cubAC_place d L x.1 x.2) ?_ ?_ ?_ ?_
  · -- placements lie in `torusMults α`
    rintro ⟨ρ, a⟩ hx hl
    obtain ⟨hρ, -⟩ := Finset.mem_product.1 hx
    obtain ⟨-, hdρ, -, hαρ⟩ := cubAB_mem_normReps.1 hρ
    refine cubAC_mem_torusMults.2 ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support he)
      rw [cubAB_support_toEdge] at he'
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 he'
      rw [cubAC_map_edge]
      exact cubAC_mem_torusEdges.2 ⟨(cubAC_shiftProj d L a b.1, b.2), rfl⟩
    · rw [hdeg, hdρ]
    · rw [cubAC_place, cubAB_toEdge, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp, ← hαρ,
        cubAB_alpha]
      congr 1
      funext b
      simp only [Function.comp_apply]
      rw [cubAC_map_edge, cubAC_torusDir_edge hL]
  · -- injectivity
    rintro ⟨ρ, a⟩ hx hl ⟨ρ', a'⟩ hx' hl' h
    simp only at h hl hl'
    obtain ⟨hρ, -⟩ := Finset.mem_product.1 hx
    obtain ⟨hρ', -⟩ := Finset.mem_product.1 hx'
    obtain ⟨h0, hc, -⟩ := cubAB_conn_even_of_lam_ne_zero hl
    obtain ⟨-, hc', -⟩ := cubAB_conn_even_of_lam_ne_zero hl'
    obtain ⟨c, hgc⟩ := hgap ρ hρ a
    have hgc' : cubAC_IsGap c (cubAC_place d L ρ' a') := h ▸ hgc
    obtain ⟨w, hw, hmap⟩ := cubAC_lift_place hL hc a hgc
    obtain ⟨w', hw', hmap'⟩ := cubAC_lift_place hL hc' a' hgc'
    rw [h, hmap'] at hmap
    have ht : cubAB_translate w' ρ' = cubAB_translate w ρ :=
      Finsupp.mapDomain_injective (cubAB_edge_injective d) hmap
    have hcls : (⟦ρ⟧ : cubAB_Orbit d) = ⟦ρ'⟧ := by
      refine (cubAB_mk_eq_mk_iff _ _).2 ⟨w + -w', ?_⟩
      rw [cubAB_translate_add, ← ht, ← cubAB_translate_add, add_neg_cancel, cubAB_translate_zero]
    have hρρ : ρ = ρ' := cubAB_normal_eq_of_mk_eq (cubAB_isNormal_of_mem_normReps hρ)
      (cubAB_isNormal_of_mem_normReps hρ') hcls
    subst hρρ
    have hww : w = w' := by
      have h2 : cubAB_translate (w + -w') ρ = ρ := by
        rw [cubAB_translate_add, ← ht, ← cubAB_translate_add, add_neg_cancel,
          cubAB_translate_zero]
      have := cubAB_eq_zero_of_translate_eq h0 h2
      rw [← sub_eq_add_neg, sub_eq_zero] at this
      exact this
    subst hww
    obtain ⟨v, hv⟩ := cubAB_verts_nonempty h0
    have h3 : cubAC_lift c (cubAC_shiftProj d L a v) = cubAC_lift c (cubAC_shiftProj d L a' v) := by
      rw [hw v hv, hw' v hv]
    have h4 := cubAC_lift_injective c h3
    simp only [cubAC_shiftProj, add_right_inj] at h4
    rw [h4]
  · -- surjectivity
    intro μ hμ hl
    obtain ⟨hμE, hμd, hμα⟩ := cubAC_mem_torusMults.1 hμ
    obtain ⟨c, hgc⟩ := cubAC_exists_gap μ ((cubAA_card_support_le_degree μ).trans_lt
      (by rw [hμd]; exact hα))
    set ν := μ.mapDomain (cubAC_liftBond c) with hνdef
    have hνE := cubAC_toEdge_lift hL hμE hgc
    have hlν : cubAB_lam ν = cubAA_lam μ := by
      rw [cubAB_lam, hνE, cubAB_lam_mapDomain _ (cubAC_lift_injective c)]
    have hlν0 : cubAB_lam ν ≠ 0 := by rwa [hlν]
    obtain ⟨h0, hc, -⟩ := cubAB_conn_even_of_lam_ne_zero hlν0
    have hαν : cubAB_alpha ν = α := by rw [cubAC_alpha_lift, hμα]
    refine ⟨(cubAB_normalize ν, cubAC_proj d L (cubAB_corner ν)), ?_, ?_, ?_⟩
    · refine Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩
      rw [← hαν]
      exact cubAB_normalize_mem_normReps h0 hc
    · simp only
      rw [cubAB_normalize, cubAB_lam_translate]
      exact hlν0
    · simp only
      have hsp : cubAC_shiftProj d L (cubAC_proj d L (cubAB_corner ν)) =
          cubAC_proj d L ∘ (· + cubAB_corner ν) := by
        funext v
        simp only [cubAC_shiftProj, Function.comp_apply, cubAC_proj_add]
      rw [cubAC_place, hsp, Sym2.map_comp, Finsupp.mapDomain_comp, ← cubAB_toEdge_translate,
        cubAB_translate_corner_normalize, hνE, ← Finsupp.mapDomain_comp, ← Sym2.map_comp]
      have hid : cubAC_proj d L ∘ cubAC_lift c = id := funext (cubAC_proj_lift c)
      rw [hid, Sym2.map_id, Finsupp.mapDomain_id]
  · -- `λ` is preserved
    rintro ⟨ρ, a⟩ hx hl
    obtain ⟨hρ, -⟩ := Finset.mem_product.1 hx
    exact hlam ρ hρ (cubAB_conn_even_of_lam_ne_zero hl).2.1 a

/-- **Torus coefficients** (Lemma 2.6): for `L ≥ 3` and `|α| < L`,
`[t^α] log P_{T_L}(t) = L^d [t^α] Φ_d(t)`. -/
theorem cubAC_coeff_logTorus_eq [NeZero d] [NeZero L] (hL : 3 ≤ L) (α : Fin d →₀ ℕ)
    (hα : α.degree < L) :
    MvPowerSeries.coeff α (cubAC_logTorus d L) =
      (L : ℚ) ^ d * MvPowerSeries.coeff α (cubAB_Phi d) := by
  rw [cubAC_coeff_logTorus, cubAC_sum_torusMults hL α hα, cubAB_coeff_Phi]

/-- **Exact torus stabilisation, sharp form**: for `L ≥ 3` and `N < L`,
`L^{-d} log P_{T_L}(t) ≡ Φ_d(t) mod 𝔪^{N+1}`: every coefficient of total degree at most `N`
agrees. -/
theorem cubAC_torus_stab [NeZero d] [NeZero L] (hL : 3 ≤ L) {N : ℕ} (hN : N < L)
    (α : Fin d →₀ ℕ) (hα : α.degree ≤ N) :
    MvPowerSeries.coeff α (((L : ℚ) ^ d)⁻¹ • cubAC_logTorus d L) =
      MvPowerSeries.coeff α (cubAB_Phi d) := by
  have hL0 : (L : ℚ) ^ d ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show L ≠ 0 by omega))
  rw [MvPowerSeries.coeff_smul, cubAC_coeff_logTorus_eq hL α (by omega),
    inv_mul_cancel_left₀ hL0]

end

end Ising3D
