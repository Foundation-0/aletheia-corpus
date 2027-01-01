import Ising.PaperII.Arithmetic.Locality.Ratio

set_option autoImplicit false

/-!
# Paper II, stage P2G: the ball `B_{m-1}(G, v)` determines `𝓡_v` modulo `t^{m+1}`

Source: the proof of Lemma `lem:stabilize`, `sections/03-galois-construction.tex`, l.563-584 of
the paper in `IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`, for general finite graphs
with an arbitrary weight on each edge.

"`B_{m-1}(G, v)` determines `𝓡_v` modulo `t^{m+1}`" is stated as: if the rooted balls of radius
`m - 1` of two graphs are isomorphic, edge weights and activities included (`p2G_BallIso`), then
the two occupation ratios have the same coefficients of `t^k` for `k ≤ m`.

* `p2G_ball_peel`: `B_ℓ(G - v, w) ⊆ B_{ℓ+1}(G, v)` for a neighbour `w` of `v` ("prepending the edge
  `{v, w_i}`");
* `p2G_ballIso_enum`, `p2G_ballIso_peel`: the induction step "the ball `B_{m-1}(G, v)` determines
  `B_{m-2}(G - v, w_i)`" together with the shifts in `λ^{(i)}`;
* `p2G_ratio_coeff_le_one`: the case `m = 1`, `𝓡_v = λ_v + O(t²)`;
* `p2G_ratio_local`, `p2G_density_local`: the statement for `𝓡_v` and for `𝓡_v/(1 + 𝓡_v)`;
  `p2G_ratio_local_iso`: the same with a graph isomorphism of the two induced balls.
-/

open Polynomial
open scoped PowerSeries

namespace Ising3D

/-! ### Balls -/

section Balls

variable {Λ : Type*}

/-- On the full vertex set the ball is `{x : dist(v, x) ≤ ℓ}` for the graph distance of `G`. -/
theorem p2G_ball_univ [Fintype Λ] (G : SimpleGraph Λ) (v : Λ) (ℓ : ℕ) :
    p2G_ball G Finset.univ v ℓ = {x | G.edist v x ≤ ℓ} := by
  have h : p2B_induced G Finset.univ = G := by
    ext x y
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Finset.mem_univ _, Finset.mem_univ _⟩⟩
  ext x
  rw [p2G_ball, h]
  exact ⟨fun h1 ↦ h1.2, fun h1 ↦ ⟨Finset.mem_univ _, h1⟩⟩

/-- The root lies in every ball. -/
theorem p2G_self_mem_ball (G : SimpleGraph Λ) {W : Finset Λ} {v : Λ} (hv : v ∈ W) (ℓ : ℕ) :
    v ∈ p2G_ball G W v ℓ := by
  refine ⟨hv, ?_⟩
  rw [SimpleGraph.edist_self]
  exact zero_le

/-- The ball of radius zero is the root. -/
theorem p2G_ball_zero (G : SimpleGraph Λ) {W : Finset Λ} {v : Λ} (hv : v ∈ W) :
    p2G_ball G W v 0 = {v} := by
  ext x
  constructor
  · rintro ⟨-, hx⟩
    rw [Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff] at hx
    exact hx.symm
  · intro hx
    rw [Set.mem_singleton_iff.1 hx]
    exact p2G_self_mem_ball G hv 0

/-- Balls about the same root are nested. -/
theorem p2G_ball_mono (G : SimpleGraph Λ) (W : Finset Λ) (v : Λ) {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') :
    p2G_ball G W v ℓ ⊆ p2G_ball G W v ℓ' :=
  fun _ hx ↦ ⟨hx.1, hx.2.trans (by exact_mod_cast h)⟩

/-- The ball of radius `ℓ + 1` consists of the ball of radius `ℓ` and its neighbours. -/
theorem p2G_mem_ball_succ (G : SimpleGraph Λ) {W : Finset Λ} {v x : Λ} (ℓ : ℕ) :
    x ∈ p2G_ball G W v (ℓ + 1) ↔
      x ∈ p2G_ball G W v ℓ ∨ ∃ z ∈ p2G_ball G W v ℓ, G.Adj z x ∧ x ∈ W := by
  constructor
  · rintro ⟨hxW, hx⟩
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (G := p2B_induced G W) (u := v) (v := x) fun h ↦ by
        rw [h] at hx
        exact absurd hx (by simp)
    rw [← hp] at hx
    have hlen : p.reverse.length ≤ ℓ + 1 := by
      rw [SimpleGraph.Walk.length_reverse]
      exact_mod_cast hx
    cases hq : p.reverse with
    | nil =>
      refine Or.inl ⟨hxW, ?_⟩
      rw [SimpleGraph.edist_self]
      exact zero_le
    | @cons _ z _ h q =>
      rw [hq, SimpleGraph.Walk.length_cons] at hlen
      refine Or.inr ⟨z, ⟨h.2.2, ?_⟩, h.1.symm, hxW⟩
      rw [SimpleGraph.edist_comm]
      exact (SimpleGraph.edist_le q).trans (by exact_mod_cast Nat.le_of_succ_le_succ hlen)
  · rintro (hx | ⟨z, hz, hzx, hxW⟩)
    · exact p2G_ball_mono G W v (Nat.le_succ ℓ) hx
    · refine ⟨hxW, (SimpleGraph.edist_triangle (v := z)).trans ?_⟩
      have h1 : (p2B_induced G W).Adj z x := ⟨hzx, hz.1, hxW⟩
      rw [Nat.cast_add, Nat.cast_one]
      exact add_le_add hz.2 (SimpleGraph.edist_eq_one_iff_adj.2 h1).le

/-- A neighbour of the root lies in every ball of positive radius. -/
theorem p2G_nbr_mem_ball (G : SimpleGraph Λ) {W : Finset Λ} {v u : Λ} (hv : v ∈ W) (hu : u ∈ W)
    (hvu : G.Adj v u) (ℓ : ℕ) : u ∈ p2G_ball G W v (ℓ + 1) :=
  (p2G_mem_ball_succ G ℓ).2 (Or.inr ⟨v, p2G_self_mem_ball G hv ℓ, hvu, hu⟩)

/-- **"Every path of length at most `m - 2` from `w_i` in `G - v` lies in the original ball, as
one sees by prepending the edge `{v, w_i}`"** (§3 l.573-576):
`B_ℓ(G - v, u) ⊆ B_{ℓ+1}(G, v)` for a neighbour `u` of `v`. -/
theorem p2G_ball_peel [DecidableEq Λ] (G : SimpleGraph Λ) {W : Finset Λ} {v u : Λ} (hv : v ∈ W)
    (hu : u ∈ W) (hvu : G.Adj v u) (ℓ : ℕ) :
    p2G_ball G (W.erase v) u ℓ ⊆ p2G_ball G W v (ℓ + 1) := by
  have hu' : u ∈ W.erase v := Finset.mem_erase.2 ⟨hvu.ne', hu⟩
  induction ℓ with
  | zero =>
    intro x hx
    rw [p2G_ball_zero G hu', Set.mem_singleton_iff] at hx
    rw [hx]
    exact (p2G_mem_ball_succ G 0).2 (Or.inr ⟨v, p2G_self_mem_ball G hv 0, hvu, hu⟩)
  | succ ℓ ih =>
    intro x hx
    rcases (p2G_mem_ball_succ G ℓ).1 hx with h | ⟨z, hz, hzx, hxW⟩
    · exact p2G_ball_mono G W v (Nat.le_succ _) (ih h)
    · exact (p2G_mem_ball_succ G (ℓ + 1)).2
        (Or.inr ⟨z, ih hz, hzx, Finset.mem_of_mem_erase hxW⟩)

end Balls

/-! ### Isomorphisms of balls -/

section Iso

variable {Λ Λ' R : Type*} {G : SimpleGraph Λ} {W : Finset Λ} {w : Sym2 Λ → R} {a : Λ → R}
  {v : Λ} {G' : SimpleGraph Λ'} {W' : Finset Λ'} {w' : Sym2 Λ' → R} {a' : Λ' → R} {v' : Λ'}
  {φ : Λ → Λ'}

/-- The inverse of an isomorphism of balls is an isomorphism of balls. -/
theorem p2G_ballIso_symm {ℓ : ℕ} (hv : v ∈ W)
    (hφ : p2G_BallIso G W w a v G' W' w' a' v' ℓ φ) :
    ∃ ψ : Λ' → Λ, p2G_BallIso G' W' w' a' v' G W w a v ℓ ψ ∧
      (∀ x ∈ p2G_ball G W v ℓ, ψ (φ x) = x) ∧ ∀ x ∈ p2G_ball G' W' v' ℓ, φ (ψ x) = x := by
  have : Nonempty Λ := ⟨v⟩
  have hinv := hφ.bijOn.invOn_invFunOn
  set ψ := Function.invFunOn φ (p2G_ball G W v ℓ) with hψ
  have hb : Set.BijOn ψ (p2G_ball G' W' v' ℓ) (p2G_ball G W v ℓ) := hφ.bijOn.symm hinv.symm
  refine ⟨ψ, ⟨hb, ?_, fun x hx y hy ↦ ?_, fun x hx y hy hxy ↦ ?_, fun x hx ↦ ?_⟩,
    fun x hx ↦ hinv.1 hx, fun x hx ↦ hinv.2 hx⟩
  · rw [← hφ.root]
    exact hinv.1 (p2G_self_mem_ball G hv ℓ)
  · rw [← hφ.adj (ψ x) (hb.mapsTo hx) (ψ y) (hb.mapsTo hy), hinv.2 hx, hinv.2 hy]
  · have h := hφ.adj (ψ x) (hb.mapsTo hx) (ψ y) (hb.mapsTo hy)
    rw [hinv.2 hx, hinv.2 hy] at h
    rw [← hφ.weight (ψ x) (hb.mapsTo hx) (ψ y) (hb.mapsTo hy) (h.1 hxy), hinv.2 hx, hinv.2 hy]
  · rw [← hφ.act (ψ x) (hb.mapsTo hx), hinv.2 hx]

/-- An isomorphism of balls maps the ball of radius `k` about `u` in a smaller region `U` into the
ball of radius `k` about `φ(u)` in `U'`, when the first ball lies in the domain of the
isomorphism and `φ` maps the domain inside `U` into `U'`: paths are mapped to paths. -/
theorem p2G_image_ball {ℓ : ℕ} (hφ : p2G_BallIso G W w a v G' W' w' a' v' ℓ φ) {U : Finset Λ}
    {U' : Finset Λ'} {u : Λ} (hu : u ∈ U) (hmap : ∀ x ∈ p2G_ball G W v ℓ, x ∈ U → φ x ∈ U') :
    ∀ k : ℕ, p2G_ball G U u k ⊆ p2G_ball G W v ℓ →
      ∀ x ∈ p2G_ball G U u k, φ x ∈ p2G_ball G' U' (φ u) k := by
  intro k
  induction k with
  | zero =>
    intro hsub x hx
    have hx' : x = u := by
      rw [p2G_ball_zero G hu] at hx
      exact hx
    subst hx'
    exact p2G_self_mem_ball G' (hmap x (hsub hx) hu) 0
  | succ k ih =>
    intro hsub x hx
    have ih' := ih ((p2G_ball_mono G U u (Nat.le_succ k)).trans hsub)
    rcases (p2G_mem_ball_succ G k).1 hx with h | ⟨z, hz, hzx, hxU⟩
    · exact p2G_ball_mono G' U' (φ u) (Nat.le_succ k) (ih' x h)
    · exact (p2G_mem_ball_succ G' k).2 (Or.inr ⟨φ z, ih' z hz,
        (hφ.adj z (hsub (p2G_ball_mono G U u (Nat.le_succ k) hz)) x (hsub hx)).2 hzx,
        hmap x (hsub hx) hxU⟩)

/-- An isomorphism of balls restricts to the balls of smaller radius. -/
theorem p2G_ballIso_mono {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') (hv : v ∈ W) (hv' : v' ∈ W')
    (hφ : p2G_BallIso G W w a v G' W' w' a' v' ℓ' φ) :
    p2G_BallIso G W w a v G' W' w' a' v' ℓ φ := by
  obtain ⟨ψ, hψ, -, h2⟩ := p2G_ballIso_symm hv hφ
  have hsub := p2G_ball_mono G W v h
  have hsub' := p2G_ball_mono G' W' v' h
  refine ⟨⟨fun x hx ↦ ?_, hφ.bijOn.injOn.mono hsub, fun x' hx' ↦ ?_⟩, hφ.root,
    fun x hx y hy ↦ hφ.adj x (hsub hx) y (hsub hy),
    fun x hx y hy ↦ hφ.weight x (hsub hx) y (hsub hy), fun x hx ↦ hφ.act x (hsub hx)⟩
  · have h3 := p2G_image_ball hφ hv (fun x hx _ ↦ (hφ.bijOn.mapsTo hx).1) ℓ hsub x hx
    rwa [hφ.root] at h3
  · have h3 := p2G_image_ball hψ hv' (fun x hx _ ↦ (hψ.bijOn.mapsTo hx).1) ℓ hsub' x' hx'
    rw [hψ.root] at h3
    exact ⟨ψ x', h3, h2 x' (hsub' hx')⟩

/-- An isomorphism of balls of positive radius carries an ordering of the neighbours of `v` to an
ordering of the neighbours of `v'`. -/
theorem p2G_ballIso_enum {ℓ : ℕ} (hv : v ∈ W) (hv' : v' ∈ W')
    (hφ : p2G_BallIso G W w a v G' W' w' a' v' (ℓ + 1) φ) {d : ℕ} {nb : Fin d → Λ}
    (hnb : p2G_Enum G W v nb) : p2G_Enum G' W' v' (fun i ↦ φ (nb i)) := by
  have hvB : v ∈ p2G_ball G W v (ℓ + 1) := p2G_self_mem_ball G hv _
  have hnbB : ∀ i, nb i ∈ p2G_ball G W v (ℓ + 1) := fun i ↦ by
    have h := (hnb.2 (nb i)).1 ⟨i, rfl⟩
    exact p2G_nbr_mem_ball G hv h.1 h.2 ℓ
  refine ⟨fun i j hij ↦ hnb.1 (hφ.bijOn.injOn (hnbB i) (hnbB j) hij), fun x' ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨i, rfl⟩
    refine ⟨(hφ.bijOn.mapsTo (hnbB i)).1, ?_⟩
    rw [← hφ.root]
    exact (hφ.adj v hvB (nb i) (hnbB i)).2 ((hnb.2 (nb i)).1 ⟨i, rfl⟩).2
  · rintro ⟨hx', hadj⟩
    obtain ⟨x, hx, rfl⟩ := hφ.bijOn.surjOn (p2G_nbr_mem_ball G' hv' hx' hadj ℓ)
    rw [← hφ.root] at hadj
    obtain ⟨i, rfl⟩ := (hnb.2 x).2 ⟨hx.1, (hφ.adj v hvB x hx).1 hadj⟩
    exact ⟨i, rfl⟩

/-- **The induction step: "the ball `B_{m-1}(G, v)` determines `B_{m-2}(G - v, w_i)`. The shifts in
`λ^{(i)}` are also determined"** (§3 l.571-577). An isomorphism `φ` of the balls `B_{ℓ+1}(G, v)`
and `B_{ℓ+1}(G', v')` restricts, for every neighbour `w_i` of `v` in an ordering, to an
isomorphism of the balls `B_ℓ(G - v, w_i)` and `B_ℓ(G' - v', φ(w_i))` with the shifted activities
`λ^{(i)}`, the neighbours of `v'` being ordered by `φ`. -/
theorem p2G_ballIso_peel [DecidableEq Λ] [DecidableEq Λ'] {R : Type*} [CommRing R]
    {w : Sym2 Λ → R} {a : Λ → R} {w' : Sym2 Λ' → R} {a' : Λ' → R} {ℓ : ℕ} (hv : v ∈ W)
    (hv' : v' ∈ W') (hφ : p2G_BallIso G W w a v G' W' w' a' v' (ℓ + 1) φ) {d : ℕ}
    {nb : Fin d → Λ} (hnb : p2G_Enum G W v nb) (i : Fin d) :
    p2G_BallIso G (W.erase v) w (p2G_shift w v nb i a) (nb i)
      G' (W'.erase v') w' (p2G_shift w' v' (fun j ↦ φ (nb j)) i a') (φ (nb i)) ℓ φ := by
  obtain ⟨ψ, hψ, h1, h2⟩ := p2G_ballIso_symm hv hφ
  have hvB : v ∈ p2G_ball G W v (ℓ + 1) := p2G_self_mem_ball G hv _
  have hvB' : v' ∈ p2G_ball G' W' v' (ℓ + 1) := p2G_self_mem_ball G' hv' _
  have hnbB : ∀ i, nb i ∈ p2G_ball G W v (ℓ + 1) := fun i ↦ by
    have h := (hnb.2 (nb i)).1 ⟨i, rfl⟩
    exact p2G_nbr_mem_ball G hv h.1 h.2 ℓ
  have hi := (hnb.2 (nb i)).1 ⟨i, rfl⟩
  have hi' := ((p2G_ballIso_enum hv hv' hφ hnb).2 (φ (nb i))).1 ⟨i, rfl⟩
  have hsub := p2G_ball_peel G hv hi.1 hi.2 ℓ
  have hsub' := p2G_ball_peel G' hv' hi'.1 hi'.2 ℓ
  refine ⟨⟨fun x hx ↦ ?_, hφ.bijOn.injOn.mono hsub, fun x' hx' ↦ ?_⟩, rfl,
    fun x hx y hy ↦ hφ.adj x (hsub hx) y (hsub hy),
    fun x hx y hy ↦ hφ.weight x (hsub hx) y (hsub hy), fun x hx ↦ ?_⟩
  · refine p2G_image_ball hφ (Finset.mem_erase.2 ⟨hi.2.ne', hi.1⟩) (fun x hx hxU ↦ ?_) ℓ hsub x hx
    refine Finset.mem_erase.2 ⟨fun h ↦ ?_, (hφ.bijOn.mapsTo hx).1⟩
    rw [← hφ.root] at h
    exact (Finset.mem_erase.1 hxU).1 (hφ.bijOn.injOn hx hvB h)
  · have h3 := p2G_image_ball hψ (U := W'.erase v') (U' := W.erase v)
      (Finset.mem_erase.2 ⟨hi'.2.ne', hi'.1⟩) (fun x hx hxU ↦ by
        refine Finset.mem_erase.2 ⟨fun h ↦ ?_, (hψ.bijOn.mapsTo hx).1⟩
        rw [← hψ.root] at h
        exact (Finset.mem_erase.1 hxU).1 (hψ.bijOn.injOn hx hvB' h)) ℓ hsub' x' hx'
    rw [h1 _ (hnbB i)] at h3
    exact ⟨ψ x', h3, h2 x' (hsub' hx')⟩
  · have hxB := hsub hx
    have h3 : (∃ j : Fin d, (j : ℕ) < i ∧ φ (nb j) = φ x) ↔
        ∃ j : Fin d, (j : ℕ) < i ∧ nb j = x :=
      exists_congr fun j ↦ and_congr_right fun _ ↦
        ⟨fun h ↦ hφ.bijOn.injOn (hnbB j) hxB h, fun h ↦ congrArg φ h⟩
    rw [p2G_shift, p2G_shift, hφ.act x hxB]
    by_cases h4 : ∃ j : Fin d, (j : ℕ) < i ∧ nb j = x
    · have h5 := h3.2 h4
      simp only [h4, h5, ↓reduceIte]
      obtain ⟨j, -, rfl⟩ := h4
      rw [← hφ.root, hφ.weight v hvB (nb j) hxB ((hnb.2 (nb j)).1 ⟨j, rfl⟩).2]
    · have h5 : ¬∃ j : Fin d, (j : ℕ) < i ∧ φ (nb j) = φ x := fun h ↦ h4 (h3.1 h)
      simp only [h4, h5, ↓reduceIte]

end Iso

/-! ### Locality of the occupation ratio -/

section Local

variable {Λ : Type*} [DecidableEq Λ] {Λ' : Type*} [DecidableEq Λ'] {A : Type*} [CommRing A]

/-- Finite products respect congruences modulo `t^{r+1}`. -/
theorem p2G_prod_coeff_congr {ι : Type*} (r : ℕ) (s : Finset ι) (f g : ι → A⟦X⟧)
    (h : ∀ i ∈ s, ∀ k ≤ r, PowerSeries.coeff k (f i) = PowerSeries.coeff k (g i)) :
    ∀ k ≤ r, PowerSeries.coeff k (∏ i ∈ s, f i) = PowerSeries.coeff k (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun _ _ ↦ by rw [Finset.prod_empty, Finset.prod_empty]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact sawT_mul_congr r (h i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- The factor `(1 + q 𝓡)/(1 + 𝓡)` modulo `t^{r+1}` only depends on `𝓡` modulo `t^{r+1}`. -/
theorem p2G_factor_congr (r : ℕ) (q : A⟦X⟧) {F F' : A⟦X⟧}
    (h : ∀ k ≤ r, PowerSeries.coeff k F = PowerSeries.coeff k F') :
    ∀ k ≤ r, PowerSeries.coeff k (p2G_factor q F) = PowerSeries.coeff k (p2G_factor q F') := by
  refine sawT_mul_congr r (fun k hk ↦ ?_) (sawT_invOfUnit_congr 1 r fun k hk ↦ ?_)
  · rw [map_add, map_add, sawT_mul_congr r (fun _ _ ↦ rfl) h k hk]
  · rw [map_add, map_add, h k hk]

/-- `𝓡/(1 + 𝓡)` modulo `t^{r+1}` only depends on `𝓡` modulo `t^{r+1}`. -/
theorem p2G_quot_congr (r : ℕ) {F F' : A⟦X⟧}
    (h : ∀ k ≤ r, PowerSeries.coeff k F = PowerSeries.coeff k F') :
    ∀ k ≤ r, PowerSeries.coeff k (F * PowerSeries.invOfUnit (1 + F) 1) =
      PowerSeries.coeff k (F' * PowerSeries.invOfUnit (1 + F') 1) := by
  refine sawT_mul_congr r h (sawT_invOfUnit_congr 1 r fun k hk ↦ ?_)
  rw [map_add, map_add, h k hk]

/-- The case `m = 1` of the induction: "each factor in the product has constant term one, so
`𝓡_v = λ_v + O(t²)`" (§3 l.567-569); the constant terms are `p2Y_factor_constant_term`. -/
theorem p2G_ratio_coeff_le_one (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → A⟦X⟧)
    (W : Finset Λ) (a : Λ → A⟦X⟧) (ha : ∀ x ∈ W, PowerSeries.constantCoeff (a x) = 0) (v : Λ)
    (hv : v ∈ W) :
    (PowerSeries.X : A⟦X⟧) ^ 2 ∣ p2G_ratio G w W a v - a v := by
  have h1 : PowerSeries.constantCoeff (p2G_P G w (W.erase v) (p2G_full G w v a) *
      PowerSeries.invOfUnit (p2G_P G w (W.erase v) a) 1 - 1) = 0 := by
    rw [map_sub, map_mul, p2G_P_constantCoeff, PowerSeries.constantCoeff_invOfUnit]
    · simp
    · intro x hx
      rw [p2G_full]
      split_ifs
      · rw [map_mul, ha x (Finset.mem_of_mem_erase hx), mul_zero]
      · exact ha x (Finset.mem_of_mem_erase hx)
  have h2 : p2G_ratio G w W a v - a v = a v * (p2G_P G w (W.erase v) (p2G_full G w v a) *
      PowerSeries.invOfUnit (p2G_P G w (W.erase v) a) 1 - 1) := by
    rw [p2G_ratio_eq_full G w W a v hv]
    ring
  rw [h2, pow_two]
  exact mul_dvd_mul (PowerSeries.X_dvd_iff.2 (ha v hv)) (PowerSeries.X_dvd_iff.2 h1)

/-- **`B_{m-1}(G, v)` determines `𝓡_v` modulo `t^{m+1}`** (§3 l.563-584), `m ≥ 1`: if the balls of
radius `m - 1` about `v` in the finite graph `G` on `W` and about `v'` in the finite graph `G'` on
`W'` are isomorphic with their edge weights and activities, then
`[t^k] 𝓡_v = [t^k] 𝓡_{v'}` for `k ≤ m`. The graphs, the edge weights and the activities (of
positive order) are arbitrary. -/
theorem p2G_ratio_local (m : ℕ) (hm : 1 ≤ m) (G : SimpleGraph Λ) [DecidableRel G.Adj]
    (w : Sym2 Λ → A⟦X⟧) (W : Finset Λ) (a : Λ → A⟦X⟧)
    (ha : ∀ x ∈ W, PowerSeries.constantCoeff (a x) = 0) (v : Λ) (hv : v ∈ W)
    (G' : SimpleGraph Λ') [DecidableRel G'.Adj] (w' : Sym2 Λ' → A⟦X⟧) (W' : Finset Λ')
    (a' : Λ' → A⟦X⟧) (ha' : ∀ x ∈ W', PowerSeries.constantCoeff (a' x) = 0) (v' : Λ')
    (hv' : v' ∈ W') (φ : Λ → Λ') (hφ : p2G_BallIso G W w a v G' W' w' a' v' (m - 1) φ) :
    ∀ k ≤ m, PowerSeries.coeff k (p2G_ratio G w W a v) =
      PowerSeries.coeff k (p2G_ratio G' w' W' a' v') := by
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ, m = ℓ + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hφ
  clear hm
  induction ℓ generalizing W a v W' a' v' with
  | zero =>
    intro k hk
    have h1 := PowerSeries.X_pow_dvd_iff.1 (p2G_ratio_coeff_le_one G w W a ha v hv) k (by omega)
    have h2 := PowerSeries.X_pow_dvd_iff.1
      (p2G_ratio_coeff_le_one G' w' W' a' ha' v' hv') k (by omega)
    rw [map_sub, sub_eq_zero] at h1 h2
    rw [h1, h2, ← hφ.act v (p2G_self_mem_ball G hv _), hφ.root]
  | succ ℓ ih =>
    obtain ⟨nb, hnb⟩ := p2G_exists_enum G W v
    have hnb' := p2G_ballIso_enum hv hv' hφ hnb
    have hvB : v ∈ p2G_ball G W v (ℓ + 1) := p2G_self_mem_ball G hv _
    have hav : a' v' = a v := by rw [← hφ.act v hvB, hφ.root]
    obtain ⟨b, hb⟩ := PowerSeries.X_dvd_iff.2 (ha v hv)
    rw [p2G_ratio_rec G w W a ha v hv nb hnb, p2G_ratio_rec G' w' W' a' ha' v' hv' _ hnb', hav,
      hb, mul_assoc, mul_assoc]
    refine sawT_X_mul_congr (ℓ + 1) (sawT_mul_congr (ℓ + 1) (fun _ _ ↦ rfl)
      (p2G_prod_coeff_congr (ℓ + 1) _ _ _ fun i _ ↦ ?_))
    have hi := (hnb.2 (nb i)).1 ⟨i, rfl⟩
    have hi' := (hnb'.2 (φ (nb i))).1 ⟨i, rfl⟩
    have hw : w' s(v', φ (nb i)) = w s(v, nb i) := by
      rw [← hφ.root]
      exact hφ.weight v hvB (nb i) (p2G_nbr_mem_ball G hv hi.1 hi.2 ℓ) hi.2
    rw [hw]
    exact p2G_factor_congr (ℓ + 1) _ (ih (W.erase v) _
      (fun x hx ↦ p2G_shift_constantCoeff w v nb i a x (ha x (Finset.mem_of_mem_erase hx)))
      (nb i) (Finset.mem_erase.2 ⟨hi.2.ne', hi.1⟩) (W'.erase v') _
      (fun x hx ↦ p2G_shift_constantCoeff w' v' _ i a' x (ha' x (Finset.mem_of_mem_erase hx)))
      (φ (nb i)) (Finset.mem_erase.2 ⟨hi'.2.ne', hi'.1⟩) (p2G_ballIso_peel hv hv' hφ hnb i))

/-- The same for the occupation probability `𝓡_v/(1 + 𝓡_v)`: it is determined modulo `t^{m+1}` by
the ball `B_{m-1}(G, v)`. -/
theorem p2G_density_local (m : ℕ) (hm : 1 ≤ m) (G : SimpleGraph Λ) [DecidableRel G.Adj]
    (w : Sym2 Λ → A⟦X⟧) (W : Finset Λ) (a : Λ → A⟦X⟧)
    (ha : ∀ x ∈ W, PowerSeries.constantCoeff (a x) = 0) (v : Λ) (hv : v ∈ W)
    (G' : SimpleGraph Λ') [DecidableRel G'.Adj] (w' : Sym2 Λ' → A⟦X⟧) (W' : Finset Λ')
    (a' : Λ' → A⟦X⟧) (ha' : ∀ x ∈ W', PowerSeries.constantCoeff (a' x) = 0) (v' : Λ')
    (hv' : v' ∈ W') (φ : Λ → Λ') (hφ : p2G_BallIso G W w a v G' W' w' a' v' (m - 1) φ) :
    ∀ k ≤ m, PowerSeries.coeff k (p2G_ratio G w W a v *
        PowerSeries.invOfUnit (1 + p2G_ratio G w W a v) 1) =
      PowerSeries.coeff k (p2G_ratio G' w' W' a' v' *
        PowerSeries.invOfUnit (1 + p2G_ratio G' w' W' a' v') 1) := by
  exact p2G_quot_congr m (p2G_ratio_local m hm G w W a ha v hv G' w' W' a' ha' v' hv' φ hφ)

/-- The statement for two graphs on finite vertex types with the same constant pair weight and the
isomorphism of the induced balls given as a graph isomorphism `B_{m-1}(G, v) ≃ B_{m-1}(G', v')`
that maps `v` to `v'` and preserves the activities. -/
theorem p2G_ratio_local_iso [Fintype Λ] [Fintype Λ'] (m : ℕ) (hm : 1 ≤ m) (q : A⟦X⟧)
    (G : SimpleGraph Λ) [DecidableRel G.Adj] (a : Λ → A⟦X⟧)
    (ha : ∀ x, PowerSeries.constantCoeff (a x) = 0) (v : Λ) (G' : SimpleGraph Λ')
    [DecidableRel G'.Adj] (a' : Λ' → A⟦X⟧) (ha' : ∀ x, PowerSeries.constantCoeff (a' x) = 0)
    (v' : Λ')
    (φ : G.induce {x | G.edist v x ≤ (m - 1 : ℕ)} ≃g G'.induce {x | G'.edist v' x ≤ (m - 1 : ℕ)})
    (hroot : ∀ h, (φ ⟨v, h⟩ : Λ') = v') (hact : ∀ x, a' (φ x) = a x) :
    ∀ k ≤ m, PowerSeries.coeff k (p2G_ratio G (fun _ ↦ q) Finset.univ a v) =
      PowerSeries.coeff k (p2G_ratio G' (fun _ ↦ q) Finset.univ a' v') := by
  classical
  set φ' : Λ → Λ' := fun x ↦
    if h : G.edist v x ≤ (m - 1 : ℕ) then (φ ⟨x, h⟩ : Λ') else v' with hφ'
  have h0 : ∀ x (h : G.edist v x ≤ (m - 1 : ℕ)), φ' x = φ ⟨x, h⟩ := fun x h ↦ by
    simp only [hφ', h, ↓reduceDIte]
  have hvB : G.edist v v ≤ (m - 1 : ℕ) := by
    rw [SimpleGraph.edist_self]
    exact zero_le
  refine p2G_ratio_local m hm G _ Finset.univ a (fun x _ ↦ ha x) v (Finset.mem_univ v) G' _
    Finset.univ a' (fun x _ ↦ ha' x) v' (Finset.mem_univ v') φ' ?_
  constructor
  · rw [p2G_ball_univ, p2G_ball_univ]
    refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_, fun x' hx' ↦ ?_⟩
    · rw [h0 x hx]
      exact (φ ⟨x, hx⟩).2
    · rw [h0 x hx, h0 y hy] at hxy
      exact congrArg Subtype.val (φ.injective (Subtype.ext hxy))
    · refine ⟨φ.symm ⟨x', hx'⟩, (φ.symm ⟨x', hx'⟩).2, ?_⟩
      rw [h0 _ (φ.symm ⟨x', hx'⟩).2]
      exact congrArg Subtype.val (φ.apply_symm_apply ⟨x', hx'⟩)
  · rw [h0 v hvB]
    exact hroot hvB
  · rw [p2G_ball_univ]
    intro x hx y hy
    rw [h0 x hx, h0 y hy]
    exact φ.map_rel_iff (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)
  · exact fun _ _ _ _ _ ↦ rfl
  · rw [p2G_ball_univ]
    intro x hx
    rw [h0 x hx]
    exact hact ⟨x, hx⟩

end Local

end Ising3D
