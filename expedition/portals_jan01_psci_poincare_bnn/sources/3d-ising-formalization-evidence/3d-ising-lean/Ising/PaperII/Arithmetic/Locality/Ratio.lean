import Ising.PaperII.Arithmetic.Locality.Graph

set_option autoImplicit false

/-!
# Paper II, stage P2G: the recursion for the occupation ratio on a general finite graph

Source: `sections/03-galois-construction.tex`, l.503-554 of the paper in
`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`. The graph is arbitrary, the finite set
`W` of vertices is arbitrary, every edge has its own weight `w e ∈ A⟦X⟧` (the paper: the constant
`q = 1/y`), and the activities are arbitrary series `a x ∈ A⟦X⟧` of positive order
(`constantCoeff (a x) = 0`; the paper: `a x = t y³ q^{p_x}`, `A = E = ℚ(y)`, `X = t`). The
quotients are products with `PowerSeries.invOfUnit _ 1` of series with constant term one
(`p2G_P_constantCoeff`, `p2G_ratio_constantCoeff`), so they are honest quotients
(`p2G_P_mul_inv`, `p2G_one_add_ratio_mul_inv`).

* (eq:vertex-split), second line: `p2G_ratio_split`; positive order: `p2G_ratio_constantCoeff`;
* the one-neighbour step: `p2G_neighbour_step`;
* **(eq:vertex-ratio)**: `p2G_ratio_rec`, for any ordering of the neighbours; `p2G_ratio_rec_univ`
  for a graph on a finite vertex type; `p2G_ratio_isolated`, the isolated vertex;
* `θ_v Q_G / Q_G = 𝓡_v/(1 + 𝓡_v)`: `p2G_occ_quot`, `p2G_theta_quot`, `p2G_theta_quot_QD`.
-/

open Polynomial
open scoped PowerSeries

namespace Ising3D

variable {Λ : Type*} [DecidableEq Λ] {A : Type*} [CommRing A]

/-! ### The denominators are units -/

omit [DecidableEq Λ] in
/-- When all activities vanish, `P_G(λ) = 1`. -/
theorem p2G_P_zero {R : Type*} [CommRing R] (G : SimpleGraph Λ) [DecidableRel G.Adj]
    (w : Sym2 Λ → R) (W : Finset Λ) (a : Λ → R) (ha : ∀ x ∈ W, a x = 0) :
    p2G_P G w W a = 1 := by
  rw [p2G_P, Finset.sum_eq_single ∅]
  · exact p2G_wt_empty G w a
  · intro S hS hne
    obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.1 hne
    rw [p2G_wt, Finset.prod_eq_zero hx (ha x (Finset.mem_powerset.1 hS hx)), zero_mul]
  · exact fun h ↦ absurd (Finset.empty_mem_powerset W) h

/-- When the activity of `v` vanishes, so does the contribution with `v` occupied. -/
theorem p2G_occ_zero {R : Type*} [CommRing R] (G : SimpleGraph Λ) [DecidableRel G.Adj]
    (w : Sym2 Λ → R) (W : Finset Λ) (a : Λ → R) (v : Λ) (hv : a v = 0) :
    p2G_occ G w W a v = 0 :=
  Finset.sum_eq_zero fun S hS ↦ by
    rw [p2G_wt, Finset.prod_eq_zero (Finset.mem_filter.1 hS).2 hv, zero_mul]

omit [DecidableEq Λ] in
/-- For activities of positive order `P_G(λ)` has constant term one (§3 l.500-501). -/
theorem p2G_P_constantCoeff (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → A⟦X⟧)
    (W : Finset Λ) (a : Λ → A⟦X⟧) (ha : ∀ x ∈ W, PowerSeries.constantCoeff (a x) = 0) :
    PowerSeries.constantCoeff (p2G_P G w W a) = 1 := by
  rw [p2G_P_map, p2G_P_zero G _ W _ ha]

omit [DecidableEq Λ] in
/-- `P_G(λ)` is a unit: `P_G(λ) · P_G(λ)⁻¹ = 1`. -/
theorem p2G_P_mul_inv (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → A⟦X⟧)
    (W : Finset Λ) (a : Λ → A⟦X⟧) (ha : ∀ x ∈ W, PowerSeries.constantCoeff (a x) = 0) :
    p2G_P G w W a * PowerSeries.invOfUnit (p2G_P G w W a) 1 = 1 :=
  PowerSeries.mul_invOfUnit _ 1 (by simp [p2G_P_constantCoeff G w W a ha])

/-- The shifts preserve the positive order of the activities ("every shifted activity remains
proportional to `t`", Appendix G). -/
theorem p2G_shift_constantCoeff (w : Sym2 Λ → A⟦X⟧) (v : Λ) {d : ℕ} (nb : Fin d → Λ) (i : ℕ)
    (a : Λ → A⟦X⟧) (x : Λ) (hx : PowerSeries.constantCoeff (a x) = 0) :
    PowerSeries.constantCoeff (p2G_shift w v nb i a x) = 0 := by
  rw [p2G_shift]
  split_ifs
  · rw [map_mul, hx, mul_zero]
  · exact hx

/-- More precisely, every shifted activity is a multiple of the original one, so that it is
divisible by every power of `t` that divides the original one. -/
theorem p2G_shift_dvd (w : Sym2 Λ → A⟦X⟧) (v : Λ) {d : ℕ} (nb : Fin d → Λ) (i : ℕ)
    (a : Λ → A⟦X⟧) (x : Λ) : a x ∣ p2G_shift w v nb i a x := by
  rw [p2G_shift]
  split_ifs
  · exact Dvd.intro_left _ rfl
  · exact dvd_rfl

/-! ### The occupation ratio -/

/-- **(eq:vertex-split), second line**: for any ordering of the `d` neighbours of `v`,
`𝓡_v = λ_v P_{G-v}(λ^{(d+1)}) / P_{G-v}(λ^{(1)})`. -/
theorem p2G_ratio_split (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → A⟦X⟧)
    (W : Finset Λ) (a : Λ → A⟦X⟧) (v : Λ) (hv : v ∈ W) {d : ℕ} (nb : Fin d → Λ)
    (hnb : p2G_Enum G W v nb) :
    p2G_ratio G w W a v = a v * p2G_P G w (W.erase v) (p2G_shift w v nb d a) *
      PowerSeries.invOfUnit (p2G_P G w (W.erase v) (p2G_shift w v nb 0 a)) 1 := by
  rw [p2G_ratio, p2G_shift_zero, p2G_occ_eq G w W a v hv,
    p2G_P_congr G w (p2G_shift_full G w hnb a)]

/-- The ratio in terms of the simultaneous shift of all neighbours. -/
theorem p2G_ratio_eq_full (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → A⟦X⟧)
    (W : Finset Λ) (a : Λ → A⟦X⟧) (v : Λ) (hv : v ∈ W) :
    p2G_ratio G w W a v = a v * p2G_P G w (W.erase v) (p2G_full G w v a) *
      PowerSeries.invOfUnit (p2G_P G w (W.erase v) a) 1 := by
  rw [p2G_ratio, p2G_occ_eq G w W a v hv]

/-- **"The ratio `𝓡_v` has positive order in `t`"** (§3 l.522). -/
theorem p2G_ratio_constantCoeff (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → A⟦X⟧)
    (W : Finset Λ) (a : Λ → A⟦X⟧) (ha : ∀ x ∈ W, PowerSeries.constantCoeff (a x) = 0) (v : Λ)
    (hv : v ∈ W) : PowerSeries.constantCoeff (p2G_ratio G w W a v) = 0 := by
  rw [p2G_ratio, map_mul, p2G_occ_map, p2G_occ_zero G _ W _ v (ha v hv), zero_mul]

/-- `1 + 𝓡_v` is a unit. -/
theorem p2G_one_add_ratio_mul_inv (G : SimpleGraph Λ) [DecidableRel G.Adj]
    (w : Sym2 Λ → A⟦X⟧) (W : Finset Λ) (a : Λ → A⟦X⟧)
    (ha : ∀ x ∈ W, PowerSeries.constantCoeff (a x) = 0) (v : Λ) (hv : v ∈ W) :
    (1 + p2G_ratio G w W a v) * PowerSeries.invOfUnit (1 + p2G_ratio G w W a v) 1 = 1 :=
  sawT_one_add_mul_inv _ (p2G_ratio_constantCoeff G w W a ha v hv)

/-- The contribution with `v` occupied is `P_{G-v}(λ) 𝓡_v`. -/
theorem p2G_occ_eq_mul_ratio (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → A⟦X⟧)
    (W : Finset Λ) (a : Λ → A⟦X⟧) (ha : ∀ x ∈ W, PowerSeries.constantCoeff (a x) = 0) (v : Λ) :
    p2G_occ G w W a v = p2G_P G w (W.erase v) a * p2G_ratio G w W a v := by
  rw [p2G_ratio, mul_left_comm,
    p2G_P_mul_inv G w (W.erase v) a fun x hx ↦ ha x (Finset.mem_of_mem_erase hx), mul_one]

/-- `P_G(λ) = P_{G-v}(λ) (1 + 𝓡_v)`. -/
theorem p2G_P_eq_mul_ratio (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → A⟦X⟧)
    (W : Finset Λ) (a : Λ → A⟦X⟧) (ha : ∀ x ∈ W, PowerSeries.constantCoeff (a x) = 0) (v : Λ) :
    p2G_P G w W a = p2G_P G w (W.erase v) a * (1 + p2G_ratio G w W a v) := by
  rw [mul_add, mul_one, ← p2G_occ_eq_mul_ratio G w W a ha v, ← p2G_P_split G w W a v]

/-! ### The one-neighbour step and the recursion -/

/-- **One activity multiplied by `q`**: `P(λ with λ_x replaced by q λ_x)/P(λ) =
(1 + q 𝓡_x)/(1 + 𝓡_x)`. -/
theorem p2G_P_update_quot (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → A⟦X⟧)
    (W : Finset Λ) (a : Λ → A⟦X⟧) (ha : ∀ x ∈ W, PowerSeries.constantCoeff (a x) = 0) (x : Λ)
    (hx : x ∈ W) (q : A⟦X⟧) :
    p2G_P G w W (Function.update a x (q * a x)) * PowerSeries.invOfUnit (p2G_P G w W a) 1 =
      p2G_factor q (p2G_ratio G w W a x) := by
  have hP := p2G_P_mul_inv G w (W.erase x) a fun y hy ↦ ha y (Finset.mem_of_mem_erase hy)
  have hR := p2G_one_add_ratio_mul_inv G w W a ha x hx
  have h3 : PowerSeries.invOfUnit (p2G_P G w W a) 1 =
      PowerSeries.invOfUnit (p2G_P G w (W.erase x) a) 1 *
        PowerSeries.invOfUnit (1 + p2G_ratio G w W a x) 1 := by
    refine sawT_inv_unique _ _ (p2G_P_constantCoeff G w W a ha) ?_
    rw [p2G_P_eq_mul_ratio G w W a ha x, mul_mul_mul_comm, hP, hR, mul_one]
  have h4 : p2G_P G w W (Function.update a x (q * a x)) =
      p2G_P G w (W.erase x) a * (1 + q * p2G_ratio G w W a x) := by
    rw [p2G_P_update G w W a x hx q, p2G_occ_eq_mul_ratio G w W a ha x]
    ring
  rw [h3, h4, mul_mul_mul_comm, hP, one_mul, p2G_factor]

/-- **The one-neighbour step** (§3 l.523-531): with `𝓡_{w_i}^{(i)}` the occupation ratio at
`w_i` on `G - v` with the activities `λ^{(i)}`,
`P_{G-v}(λ^{(i+1)})/P_{G-v}(λ^{(i)}) = (1 + q 𝓡_{w_i}^{(i)})/(1 + 𝓡_{w_i}^{(i)})`,
`q` the weight of the edge `{v, w_i}`. -/
theorem p2G_neighbour_step (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → A⟦X⟧)
    (W : Finset Λ) (a : Λ → A⟦X⟧) (ha : ∀ x ∈ W, PowerSeries.constantCoeff (a x) = 0) (v : Λ)
    {d : ℕ} (nb : Fin d → Λ) (hnb : p2G_Enum G W v nb) (i : Fin d) :
    p2G_P G w (W.erase v) (p2G_shift w v nb (i + 1) a) *
        PowerSeries.invOfUnit (p2G_P G w (W.erase v) (p2G_shift w v nb i a)) 1 =
      (1 + w s(v, nb i) * p2G_ratio G w (W.erase v) (p2G_shift w v nb i a) (nb i)) *
        PowerSeries.invOfUnit
          (1 + p2G_ratio G w (W.erase v) (p2G_shift w v nb i a) (nb i)) 1 := by
  have h := (hnb.2 (nb i)).1 ⟨i, rfl⟩
  rw [p2G_shift_succ w v nb hnb.1 a i,
    p2G_P_update_quot G w (W.erase v) (p2G_shift w v nb i a)
      (fun x hx ↦ p2G_shift_constantCoeff w v nb i a x (ha x (Finset.mem_of_mem_erase hx)))
      (nb i) (Finset.mem_erase.2 ⟨h.2.ne', h.1⟩) (w s(v, nb i)), p2G_factor]

/-- The telescoping product: for any ordering of the neighbours of `v`, the product of the
factors is `P_{G-v}(λ^{(d+1)})/P_{G-v}(λ)`. The right side does not depend on the ordering. -/
theorem p2G_prod_factor (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → A⟦X⟧)
    (W : Finset Λ) (a : Λ → A⟦X⟧) (ha : ∀ x ∈ W, PowerSeries.constantCoeff (a x) = 0) (v : Λ)
    {d : ℕ} (nb : Fin d → Λ) (hnb : p2G_Enum G W v nb) :
    ∏ i : Fin d, p2G_factor (w s(v, nb i))
        (p2G_ratio G w (W.erase v) (p2G_shift w v nb i a) (nb i)) =
      p2G_P G w (W.erase v) (p2G_full G w v a) *
        PowerSeries.invOfUnit (p2G_P G w (W.erase v) a) 1 := by
  set f : ℕ → A⟦X⟧ := fun i ↦ p2G_P G w (W.erase v) (p2G_shift w v nb i a) with hf
  have hinv : ∀ i, f i * PowerSeries.invOfUnit (f i) 1 = 1 := fun i ↦
    p2G_P_mul_inv G w (W.erase v) _ fun x hx ↦
      p2G_shift_constantCoeff w v nb i a x (ha x (Finset.mem_of_mem_erase hx))
  have hstep : ∀ i : Fin d, p2G_factor (w s(v, nb i))
      (p2G_ratio G w (W.erase v) (p2G_shift w v nb i a) (nb i)) =
        f (i + 1) * PowerSeries.invOfUnit (f i) 1 := fun i ↦
    (p2G_neighbour_step G w W a ha v nb hnb i).symm
  have htel : ∀ n : ℕ, ∏ i ∈ Finset.range n, f (i + 1) * PowerSeries.invOfUnit (f i) 1 =
      f n * PowerSeries.invOfUnit (f 0) 1 := by
    intro n
    induction n with
    | zero => rw [Finset.prod_range_zero, hinv 0]
    | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      calc f n * PowerSeries.invOfUnit (f 0) 1 * (f (n + 1) * PowerSeries.invOfUnit (f n) 1)
          = f n * PowerSeries.invOfUnit (f n) 1 * (f (n + 1) * PowerSeries.invOfUnit (f 0) 1) := by
            ring
        _ = _ := by rw [hinv n, one_mul]
  rw [Finset.prod_congr rfl fun i _ ↦ hstep i,
    Fin.prod_univ_eq_prod_range (fun i ↦ f (i + 1) * PowerSeries.invOfUnit (f i) 1) d, htel d]
  simp only [hf]
  rw [p2G_shift_zero, p2G_P_congr G w (p2G_shift_full G w hnb a)]

/-- **The recursion for the occupation ratio (eq:vertex-ratio)** on a general finite graph, with
an arbitrary weight on each edge and for an arbitrary ordering `w_1, …, w_d` of the neighbours of
`v`:
`𝓡_v = λ_v ∏_{i=1}^{d} (1 + q_{v w_i} 𝓡_{w_i}^{(i)})/(1 + 𝓡_{w_i}^{(i)})`,
`𝓡_{w_i}^{(i)}` the occupation ratio at `w_i` on `G - v` with the activities `λ^{(i)}`. An
identity of `A⟦X⟧` for all activities of positive order. -/
theorem p2G_ratio_rec (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → A⟦X⟧)
    (W : Finset Λ) (a : Λ → A⟦X⟧) (ha : ∀ x ∈ W, PowerSeries.constantCoeff (a x) = 0) (v : Λ)
    (hv : v ∈ W) {d : ℕ} (nb : Fin d → Λ) (hnb : p2G_Enum G W v nb) :
    p2G_ratio G w W a v =
      a v * ∏ i : Fin d,
        (1 + w s(v, nb i) * p2G_ratio G w (W.erase v) (p2G_shift w v nb i a) (nb i)) *
          PowerSeries.invOfUnit
            (1 + p2G_ratio G w (W.erase v) (p2G_shift w v nb i a) (nb i)) 1 := by
  have h := p2G_prod_factor G w W a ha v nb hnb
  simp only [p2G_factor] at h
  rw [h, p2G_ratio_eq_full G w W a v hv, mul_assoc]

/-- (eq:vertex-ratio) in the paper's notation: a graph `G` on a finite vertex set, the pair weight
`q` the same on every edge, and `nb` any ordering of the `d_v = G.degree v` neighbours of `v`. -/
theorem p2G_ratio_rec_univ [Fintype Λ] (G : SimpleGraph Λ) [DecidableRel G.Adj] (q : A)
    (a : Λ → A⟦X⟧) (ha : ∀ x, PowerSeries.constantCoeff (a x) = 0) (v : Λ)
    (nb : Fin (G.degree v) ≃ G.neighborFinset v) :
    p2G_ratio G (fun _ ↦ PowerSeries.C q) Finset.univ a v =
      a v * ∏ i : Fin (G.degree v), p2G_factor (PowerSeries.C q)
        (p2G_ratio G (fun _ ↦ PowerSeries.C q) (Finset.univ.erase v)
          (p2G_shift (fun _ ↦ PowerSeries.C q) v (fun j ↦ (nb j : Λ)) i a) (nb i : Λ)) := by
  refine p2G_ratio_rec G _ Finset.univ a (fun x _ ↦ ha x) v (Finset.mem_univ v)
    (fun j ↦ (nb j : Λ)) ⟨Subtype.val_injective.comp nb.injective, fun x ↦ ?_⟩
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨Finset.mem_univ _, (SimpleGraph.mem_neighborFinset G v _).1 (nb i).2⟩
  · rintro ⟨-, hx⟩
    exact ⟨nb.symm ⟨x, (SimpleGraph.mem_neighborFinset G v x).2 hx⟩,
      congrArg Subtype.val (Equiv.apply_symm_apply nb _)⟩

/-- **"The formula terminates on an isolated vertex with `𝓡_v = λ_v`"** (§3 l.541-542). -/
theorem p2G_ratio_isolated (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → A⟦X⟧)
    (W : Finset Λ) (a : Λ → A⟦X⟧) (ha : ∀ x ∈ W, PowerSeries.constantCoeff (a x) = 0) (v : Λ)
    (hv : v ∈ W) (hiso : ∀ x ∈ W, ¬G.Adj v x) : p2G_ratio G w W a v = a v := by
  have hnb : p2G_Enum G W v (Fin.elim0 : Fin 0 → Λ) :=
    ⟨fun i ↦ i.elim0, fun x ↦ ⟨fun ⟨i, _⟩ ↦ i.elim0, fun h ↦ absurd h.2 (hiso x h.1)⟩⟩
  rw [p2G_ratio_rec G w W a ha v hv _ hnb, Finset.univ_eq_empty, Finset.prod_empty, mul_one]

omit [DecidableEq Λ] in
/-- Every finite graph has an ordering of the neighbours of `v`, so the recursion applies at every
vertex; its length is the number of neighbours of `v` in `W`. -/
theorem p2G_exists_enum (G : SimpleGraph Λ) [DecidableRel G.Adj] (W : Finset Λ) (v : Λ) :
    ∃ nb : Fin (W.filter (G.Adj v)).card → Λ, p2G_Enum G W v nb := by
  refine ⟨fun i ↦ ((W.filter (G.Adj v)).equivFin.symm i : Λ),
    Subtype.val_injective.comp (Equiv.injective _), fun x ↦ ?_⟩
  rw [← Finset.mem_filter]
  constructor
  · rintro ⟨i, rfl⟩
    exact Subtype.prop _
  · intro hx
    exact ⟨(W.filter (G.Adj v)).equivFin ⟨x, hx⟩,
      congrArg Subtype.val (Equiv.symm_apply_apply _ _)⟩

/-- The length of an ordering of the neighbours of `v` is the number of neighbours of `v`. -/
theorem p2G_enum_card (G : SimpleGraph Λ) [DecidableRel G.Adj] {W : Finset Λ} {v : Λ} {d : ℕ}
    {nb : Fin d → Λ} (hnb : p2G_Enum G W v nb) : d = (W.filter (G.Adj v)).card := by
  have h : W.filter (G.Adj v) = Finset.univ.image nb := by
    ext x
    rw [Finset.mem_filter, Finset.mem_image, ← hnb.2 x]
    simp
  rw [h, Finset.card_image_of_injective _ hnb.1, Finset.card_univ, Fintype.card_fin]

/-! ### The occupation probability -/

/-- The contribution with `v` occupied over `P_G(λ)` is `𝓡_v/(1 + 𝓡_v)`. -/
theorem p2G_occ_quot (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → A⟦X⟧)
    (W : Finset Λ) (a : Λ → A⟦X⟧) (ha : ∀ x ∈ W, PowerSeries.constantCoeff (a x) = 0) (v : Λ)
    (hv : v ∈ W) :
    p2G_occ G w W a v * PowerSeries.invOfUnit (p2G_P G w W a) 1 =
      p2G_ratio G w W a v * PowerSeries.invOfUnit (1 + p2G_ratio G w W a v) 1 := by
  have hP := p2G_P_mul_inv G w (W.erase v) a fun y hy ↦ ha y (Finset.mem_of_mem_erase hy)
  have hR := p2G_one_add_ratio_mul_inv G w W a ha v hv
  have h3 : PowerSeries.invOfUnit (p2G_P G w W a) 1 =
      PowerSeries.invOfUnit (p2G_P G w (W.erase v) a) 1 *
        PowerSeries.invOfUnit (1 + p2G_ratio G w W a v) 1 := by
    refine sawT_inv_unique _ _ (p2G_P_constantCoeff G w W a ha) ?_
    rw [p2G_P_eq_mul_ratio G w W a ha v, mul_mul_mul_comm, hP, hR, mul_one]
  rw [h3, p2G_occ_eq_mul_ratio G w W a ha v, mul_mul_mul_comm, hP, one_mul]

/-- **`θ_v Q_G / Q_G = 𝓡_v/(1 + 𝓡_v)`** (§3 l.545-546), for edge weights `w e ∈ A` and activities
`λ_i = c_i t_i`: the numerator is the image of `θ_v P_G`, `θ_v = t_v ∂/∂t_v`, under the
substitution of arbitrary series `τ_i` of positive order for the fugacities `t_i`. -/
theorem p2G_theta_quot (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → A) (c : Λ → A)
    (W : Finset Λ) (τ : Λ → A⟦X⟧) (hτ : ∀ i, PowerSeries.constantCoeff (τ i) = 0) (v : Λ)
    (hv : v ∈ W) (Q : MvPolynomial Λ A)
    (hQ : Q = p2G_P G (fun e ↦ MvPolynomial.C (w e)) W
      (fun i ↦ MvPolynomial.X i * MvPolynomial.C (c i))) :
    MvPolynomial.eval₂ PowerSeries.C τ (MvPolynomial.X v * MvPolynomial.pderiv v Q) *
        PowerSeries.invOfUnit (MvPolynomial.eval₂ PowerSeries.C τ Q) 1 =
      p2G_ratio G (fun e ↦ PowerSeries.C (w e)) W (fun i ↦ τ i * PowerSeries.C (c i)) v *
        PowerSeries.invOfUnit (1 + p2G_ratio G (fun e ↦ PowerSeries.C (w e)) W
          (fun i ↦ τ i * PowerSeries.C (c i)) v) 1 := by
  subst hQ
  rw [p2G_theta, ← MvPolynomial.coe_eval₂Hom, p2G_occ_map, p2G_P_map]
  simp only [map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C]
  refine p2G_occ_quot G _ W _ (fun x _ ↦ ?_) v hv
  rw [map_mul, hτ x, zero_mul]

/-- **`θ_v Q_G / Q_G = 𝓡_v/(1 + 𝓡_v)`** (§3 l.545-546) for the polynomial
`Q_G(𝐭, y) = p2B_QD G W ∈ ℤ[y][t_i]` of (eq:vertex-fugacity) over `E = ℚ(y)`: the fugacities are
arbitrary series `τ_i ∈ E⟦t⟧` of positive order (the paper: `t_i = t`, and `t_i = t q^{p_i}` for
the shifted activities), `λ_i = τ_i y³`, `q = y⁻¹`. -/
theorem p2G_theta_quot_QD (G : SimpleGraph Λ) [DecidableRel G.Adj] (W : Finset Λ)
    (hW : ∀ S ⊆ W, p2B_edgesIn G S ≤ 3 * S.card) (τ : Λ → (RatFunc ℚ)⟦X⟧)
    (hτ : ∀ i, PowerSeries.constantCoeff (τ i) = 0) (v : Λ) (hv : v ∈ W) :
    MvPolynomial.eval₂ (PowerSeries.C.comp p2B_iota) τ
        (MvPolynomial.X v * MvPolynomial.pderiv v (p2B_QD G W)) *
        PowerSeries.invOfUnit
          (MvPolynomial.eval₂ (PowerSeries.C.comp p2B_iota) τ (p2B_QD G W)) 1 =
      p2G_ratio G (fun _ ↦ p2G_q) W (fun i ↦ τ i * PowerSeries.C (RatFunc.X ^ 3)) v *
        PowerSeries.invOfUnit (1 + p2G_ratio G (fun _ ↦ p2G_q) W
          (fun i ↦ τ i * PowerSeries.C (RatFunc.X ^ 3)) v) 1 := by
  have hX : p2B_iota X = RatFunc.X := by simp [p2B_iota]
  have hz : (PowerSeries.C.comp p2B_iota) X * p2G_q = 1 := by
    rw [RingHom.comp_apply, hX, p2G_q, ← map_mul, mul_inv_cancel₀ RatFunc.X_ne_zero, map_one]
  rw [p2G_theta_QD_eval G W hW _ p2G_q hz τ v, p2G_lattice_gas_QD G W hW _ p2G_q hz τ,
    RingHom.comp_apply, hX, ← map_pow]
  refine p2G_occ_quot G _ W _ (fun x _ ↦ ?_) v hv
  rw [map_mul, hτ x, zero_mul]

end Ising3D
