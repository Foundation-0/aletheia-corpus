import Ising.Shared.Criticality.InfraredBounds.Definitions
import Ising.Shared.Criticality.InfraredBounds.Kernel

/-!
# Infrared bound, stage IR-B: reflection positivity for edge fields on a mirror graph

A **mirror graph** (as in `ReflectionGraph.lean`) consists of a half `L`, its mirror image under
an involution `θ`, the bonds `EL` inside `L`, their mirror images, and the crossing bonds
`s(x, θ x)` for `x ∈ C ⊆ L`.

* `infraZ_sq_le_mirror`: reflection positivity in Cauchy–Schwarz form,
  `Z(f)² ≤ Z(f⁺) Z(f⁻)`, for every edge field `f`; the reflected fields `f⁺`, `f⁻`
  (`infraMirrorPlus`, `infraMirrorMinus`) vanish on the crossing bonds.
* `infraCount_mirror_add_le`: if `f` does not vanish on some crossing bond, then
  `N(f⁺) + N(f⁻) + 2 ≤ 2 N(f)` for the numbers of bonds with nonzero field.
* `infraMirrorPlus_norm_le`, `infraMirrorMinus_norm_le`: the reflected fields have sup norm at
  most that of `f`.
* `infraZ_continuous`: `Z(f)` is continuous in `f`.
-/

namespace Ising3D

noncomputable section

variable {V : Type*} [DecidableEq V]

/-! ### The reflected fields -/

/-- The field `f⁺` on a pair of the half `L`. -/
theorem infraMirrorPlus_left (θ : V → V) {L : Finset V} (f : V → V → ℝ) {x y : V}
    (hx : x ∈ L) (hy : y ∈ L) : infraMirrorPlus θ L f x y = f x y := by
  simp [infraMirrorPlus, hx, hy]

/-- The field `f⁺` on a pair of the mirror image of the half `L`. -/
theorem infraMirrorPlus_right {θ : V → V} (hθ : Function.Involutive θ) {L : Finset V}
    (hL : ∀ x ∈ L, θ x ∉ L) (f : V → V → ℝ) {x y : V} (hx : x ∈ L) (hy : y ∈ L) :
    infraMirrorPlus θ L f (θ x) (θ y) = f x y := by
  simp [infraMirrorPlus, hL x hx, hθ x, hθ y, hx, hy]

/-- The field `f⁺` vanishes on a crossing pair. -/
theorem infraMirrorPlus_cross {θ : V → V} (hθ : Function.Involutive θ) {L : Finset V}
    (hL : ∀ x ∈ L, θ x ∉ L) (f : V → V → ℝ) {x : V} (hx : x ∈ L) :
    infraMirrorPlus θ L f x (θ x) = 0 ∧ infraMirrorPlus θ L f (θ x) x = 0 := by
  constructor <;> simp [infraMirrorPlus, hL x hx, hθ x]

/-- The field `f⁻` on a pair of the half `L`. -/
theorem infraMirrorMinus_left (θ : V → V) {L : Finset V} (f : V → V → ℝ) {x y : V}
    (hx : x ∈ L) (hy : y ∈ L) : infraMirrorMinus θ L f x y = f (θ x) (θ y) := by
  simp [infraMirrorMinus, hx, hy]

/-- The field `f⁻` on a pair of the mirror image of the half `L`. -/
theorem infraMirrorMinus_right {θ : V → V} (hθ : Function.Involutive θ) {L : Finset V}
    (hL : ∀ x ∈ L, θ x ∉ L) (f : V → V → ℝ) {x y : V} (hx : x ∈ L) (hy : y ∈ L) :
    infraMirrorMinus θ L f (θ x) (θ y) = f (θ x) (θ y) := by
  simp [infraMirrorMinus, hL x hx, hθ x, hθ y, hx, hy]

/-- The field `f⁻` vanishes on a crossing pair. -/
theorem infraMirrorMinus_cross {θ : V → V} (hθ : Function.Involutive θ) {L : Finset V}
    (hL : ∀ x ∈ L, θ x ∉ L) (f : V → V → ℝ) {x : V} (hx : x ∈ L) :
    infraMirrorMinus θ L f x (θ x) = 0 ∧ infraMirrorMinus θ L f (θ x) x = 0 := by
  constructor <;> simp [infraMirrorMinus, hL x hx, hθ x]

/-! ### Reflection positivity -/

/-- Configurations on `L ∪ θ L` as pairs `(A, B)` of subsets of `L`: `S = A ∪ θ B`. -/
theorem infra_sum_powerset_mirror (θ : V → V) (hθ : Function.Involutive θ) (L : Finset V)
    (hL : ∀ x ∈ L, θ x ∉ L) (F : Finset V → ℝ) :
    ∑ S ∈ (L ∪ L.image θ).powerset, F S =
      ∑ A ∈ L.powerset, ∑ B ∈ L.powerset, F (A ∪ B.image θ) := by
  rw [sum_powerset_mirror θ hθ L hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [Finset.mem_powerset] at hA
  refine Finset.sum_nbij' (fun D ↦ symmDiff A D) (fun B ↦ symmDiff A B) ?_ ?_ ?_ ?_ ?_
  · intro D hD
    simp only [Finset.mem_powerset] at hD ⊢
    exact Finset.symmDiff_subset_union.trans (Finset.union_subset hA hD)
  · intro B hB
    simp only [Finset.mem_powerset] at hB ⊢
    exact Finset.symmDiff_subset_union.trans (Finset.union_subset hA hB)
  · intro D _
    exact symmDiff_symmDiff_cancel_left A D
  · intro B _
    exact symmDiff_symmDiff_cancel_left A B
  · intro D _
    rfl

/-- The energy of the configuration `A ∪ θ B` on the mirror graph: the bonds of `L` see `A`,
their mirror images see `B` (with the reflected field), and the crossing bond at `x ∈ C`
contributes `(a_x(A) - b_x(B))²` with `a_x = σ_x + f'(x, θ x)/2`, `b_x = σ_x + f'(θ x, x)/2`. -/
theorem infra_sum_infraTerm_mirror {θ : V → V} (hθ : Function.Involutive θ) {L : Finset V}
    (hL : ∀ x ∈ L, θ x ∉ L) {EL : Finset (Sym2 V)} (hEL : ∀ e ∈ EL, ∀ v ∈ e, v ∈ L)
    {C : Finset V} (hC : C ⊆ L) (f : V → V → ℝ) {A B : Finset V} (hA : A ⊆ L) (hB : B ⊆ L) :
    ∑ e ∈ EL ∪ EL.image (Sym2.map θ) ∪ C.image (fun x ↦ s(x, θ x)),
        infraTerm f (A ∪ B.image θ) e =
      ∑ e ∈ EL, infraTerm f A e + ∑ e ∈ EL, infraTerm (fun x y ↦ f (θ x) (θ y)) B e +
        ∑ x ∈ C, ((spin A x + (f x (θ x) - f (θ x) x) / 4) -
          (spin B x + (f (θ x) x - f x (θ x)) / 4)) ^ 2 := by
  have hl : ∀ x ∈ L, spin (A ∪ B.image θ) x = spin A x := fun x hx ↦ by
    simp only [spin, mem_union_image_iff_left hL hB hx]
  have hr : ∀ x ∈ L, spin (A ∪ B.image θ) (θ x) = spin B x := fun x hx ↦ by
    simp only [spin, mem_union_image_iff_right hθ hL hA hx]
  rw [sum_mirror_edges hθ hL hEL hC]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      induction e using Sym2.ind with
      | _ x y =>
        simp only [infraTerm, Sym2.lift_mk]
        rw [hl x (hEL _ he x (Sym2.mem_mk_left x y)), hl y (hEL _ he y (Sym2.mem_mk_right x y))]
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      induction e using Sym2.ind with
      | _ x y =>
        simp only [infraTerm, Sym2.lift_mk, Sym2.map_mk]
        rw [hr x (hEL _ he x (Sym2.mem_mk_left x y)), hr y (hEL _ he y (Sym2.mem_mk_right x y))]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp only [infraTerm, Sym2.lift_mk]
    rw [hl x (hC hx), hr x (hC hx)]
    ring

/-- **Reflection positivity in Cauchy–Schwarz form for edge fields** (IR-B). On a mirror graph
with constant coupling `β ≥ 0`, `Z(f)² ≤ Z(f⁺) Z(f⁻)` for every edge field `f`, where the
reflected fields `f⁺ = infraMirrorPlus θ L f` and `f⁻ = infraMirrorMinus θ L f` vanish on the
crossing bonds.

Proof: writing `S = A ∪ θ B`, the Boltzmann weight factorises as
`P(A) Q(B) exp (β Σ_{x ∈ C} a_x(A) b_x(B))` (the field of a crossing bond is split evenly
between its two ends); then `infra_exp_kernel_cs`. -/
theorem infraZ_sq_le_mirror (θ : V → V) (hθ : Function.Involutive θ) (L : Finset V)
    (hL : ∀ x ∈ L, θ x ∉ L) (EL : Finset (Sym2 V)) (hEL : ∀ e ∈ EL, ∀ v ∈ e, v ∈ L)
    (C : Finset V) (hC : C ⊆ L) {β : ℝ} (hβ : 0 ≤ β) (f : V → V → ℝ) :
    infraZ (L ∪ L.image θ) (EL ∪ EL.image (Sym2.map θ) ∪ C.image fun x ↦ s(x, θ x)) β f ^ 2 ≤
      infraZ (L ∪ L.image θ) (EL ∪ EL.image (Sym2.map θ) ∪ C.image fun x ↦ s(x, θ x)) β
          (infraMirrorPlus θ L f) *
        infraZ (L ∪ L.image θ) (EL ∪ EL.image (Sym2.map θ) ∪ C.image fun x ↦ s(x, θ x)) β
          (infraMirrorMinus θ L f) := by
  -- left / right data
  set U : (V → V → ℝ) → Finset V → ℝ := fun g A ↦ ∑ e ∈ EL, infraTerm g A e with hU
  set fθ : V → V → ℝ := fun x y ↦ f (θ x) (θ y) with hfθ
  set a : Finset V → V → ℝ := fun A x ↦ spin A x + (f x (θ x) - f (θ x) x) / 4 with ha
  set b : Finset V → V → ℝ := fun B x ↦ spin B x + (f (θ x) x - f x (θ x)) / 4 with hb
  set P : Finset V → ℝ := fun A ↦ Real.exp (-(β / 2) * (U f A + ∑ x ∈ C, a A x ^ 2)) with hP
  set Q : Finset V → ℝ := fun B ↦ Real.exp (-(β / 2) * (U fθ B + ∑ x ∈ C, b B x ^ 2)) with hQ
  -- the generic factorisation of a mirror sum
  have hfac : ∀ (u u' : Finset V → ℝ) (α α' : Finset V → V → ℝ) (A B : Finset V),
      Real.exp (-(β / 2) * (u A + u' B + ∑ x ∈ C, (α A x - α' B x) ^ 2)) =
        Real.exp (-(β / 2) * (u A + ∑ x ∈ C, α A x ^ 2)) *
          Real.exp (-(β / 2) * (u' B + ∑ x ∈ C, α' B x ^ 2)) *
          Real.exp (β * ∑ x ∈ C, α A x * α' B x) := by
    intro u u' α α' A B
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have : ∑ x ∈ C, (α A x - α' B x) ^ 2 =
        ∑ x ∈ C, α A x ^ 2 + ∑ x ∈ C, α' B x ^ 2 - 2 * ∑ x ∈ C, α A x * α' B x := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [this]
    ring
  -- every partition function as a double sum over `(A, B)`
  have hZ : ∀ g : V → V → ℝ, infraZ (L ∪ L.image θ)
      (EL ∪ EL.image (Sym2.map θ) ∪ C.image fun x ↦ s(x, θ x)) β g =
      ∑ A ∈ L.powerset, ∑ B ∈ L.powerset, Real.exp (-(β / 2) * (U g A +
        U (fun x y ↦ g (θ x) (θ y)) B +
          ∑ x ∈ C, ((spin A x + (g x (θ x) - g (θ x) x) / 4) -
            (spin B x + (g (θ x) x - g x (θ x)) / 4)) ^ 2)) := by
    intro g
    rw [infraZ, infra_sum_powerset_mirror θ hθ L hL]
    refine Finset.sum_congr rfl fun A hA ↦ Finset.sum_congr rfl fun B hB ↦ ?_
    rw [infra_sum_infraTerm_mirror hθ hL hEL hC g (Finset.mem_powerset.1 hA)
      (Finset.mem_powerset.1 hB)]
  -- `U` only sees the field on pairs of `L`
  have hUcongr : ∀ g g' : V → V → ℝ, (∀ x ∈ L, ∀ y ∈ L, g x y = g' x y) →
      ∀ A, U g A = U g' A := by
    intro g g' hgg' A
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ x y =>
      have hx := hEL _ he x (Sym2.mem_mk_left x y)
      have hy := hEL _ he y (Sym2.mem_mk_right x y)
      simp only [infraTerm, Sym2.lift_mk, hgg' x hx y hy, hgg' y hy x hx]
  -- the three partition functions as kernel sums
  have e0 : infraZ (L ∪ L.image θ)
      (EL ∪ EL.image (Sym2.map θ) ∪ C.image fun x ↦ s(x, θ x)) β f =
      ∑ A ∈ L.powerset, ∑ B ∈ L.powerset,
        P A * Q B * Real.exp (β * ∑ x ∈ C, a A x * b B x) := by
    rw [hZ]
    exact Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ hfac _ _ a b A B
  have e1 : infraZ (L ∪ L.image θ)
      (EL ∪ EL.image (Sym2.map θ) ∪ C.image fun x ↦ s(x, θ x)) β (infraMirrorPlus θ L f) =
      ∑ A ∈ L.powerset, ∑ B ∈ L.powerset,
        P A * P B * Real.exp (β * ∑ x ∈ C, a A x * a B x) := by
    rw [hZ]
    refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
    rw [← hfac (U f) (U f) a a A B]
    congr 2
    rw [hUcongr _ f (fun x hx y hy ↦ infraMirrorPlus_left θ f hx hy) A,
      hUcongr _ f (fun x hx y hy ↦ infraMirrorPlus_right hθ hL f hx hy) B]
    congr 1
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [(infraMirrorPlus_cross hθ hL f (hC hx)).1, (infraMirrorPlus_cross hθ hL f (hC hx)).2]
    simp only [ha]
    ring
  have e2 : infraZ (L ∪ L.image θ)
      (EL ∪ EL.image (Sym2.map θ) ∪ C.image fun x ↦ s(x, θ x)) β (infraMirrorMinus θ L f) =
      ∑ A ∈ L.powerset, ∑ B ∈ L.powerset,
        Q A * Q B * Real.exp (β * ∑ x ∈ C, b A x * b B x) := by
    rw [hZ]
    refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
    rw [← hfac (U fθ) (U fθ) b b A B]
    have hc : ∑ x ∈ C, ((spin A x +
          (infraMirrorMinus θ L f x (θ x) - infraMirrorMinus θ L f (θ x) x) / 4) -
        (spin B x +
          (infraMirrorMinus θ L f (θ x) x - infraMirrorMinus θ L f x (θ x)) / 4)) ^ 2 =
        ∑ x ∈ C, (b A x - b B x) ^ 2 := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [(infraMirrorMinus_cross hθ hL f (hC hx)).1, (infraMirrorMinus_cross hθ hL f (hC hx)).2]
      simp only [hb]
      ring
    rw [hc, hUcongr _ fθ (fun x hx y hy ↦ infraMirrorMinus_left θ f hx hy) A,
      hUcongr _ fθ (fun x hx y hy ↦ infraMirrorMinus_right hθ hL f hx hy) B]
  rw [e0, e1, e2]
  exact infra_exp_kernel_cs L.powerset C a b hβ P Q

/-! ### Counting the bonds with nonzero field -/

omit [DecidableEq V] in
/-- The number of bonds with nonzero field as a real sum of indicators. -/
theorem infraCount_eq_sum (E : Finset (Sym2 V)) (f : V → V → ℝ) :
    (infraCount E f : ℝ) = ∑ e ∈ E, if infraQuad f e ≠ 0 then (1 : ℝ) else 0 := by
  rw [infraCount, Finset.card_filter]
  push_cast
  rfl

/-- **Reflection decreases the number of nonzero bonds.** On a mirror graph, if the edge field
`f` does not vanish on the crossing bond `s(x, θ x)` for some `x ∈ C`, then
`N(f⁺) + N(f⁻) + 2 ≤ 2 N(f)`: the reflected fields vanish on the crossing bonds, `f⁺` carries
twice the nonzero bonds of `f` inside `L` and `f⁻` twice those inside `θ L`. -/
theorem infraCount_mirror_add_le {θ : V → V} (hθ : Function.Involutive θ) {L : Finset V}
    (hL : ∀ x ∈ L, θ x ∉ L) {EL : Finset (Sym2 V)} (hEL : ∀ e ∈ EL, ∀ v ∈ e, v ∈ L)
    {C : Finset V} (hC : C ⊆ L) (f : V → V → ℝ) {x : V} (hx : x ∈ C)
    (hfx : infraQuad f s(x, θ x) ≠ 0) :
    infraCount (EL ∪ EL.image (Sym2.map θ) ∪ C.image fun x ↦ s(x, θ x))
        (infraMirrorPlus θ L f) +
      infraCount (EL ∪ EL.image (Sym2.map θ) ∪ C.image fun x ↦ s(x, θ x))
        (infraMirrorMinus θ L f) + 2 ≤
      2 * infraCount (EL ∪ EL.image (Sym2.map θ) ∪ C.image fun x ↦ s(x, θ x)) f := by
  -- the three parts of the count of a field `g`
  have hsplit : ∀ g : V → V → ℝ,
      (infraCount (EL ∪ EL.image (Sym2.map θ) ∪ C.image fun x ↦ s(x, θ x)) g : ℝ) =
        (∑ e ∈ EL, if infraQuad g e ≠ 0 then (1 : ℝ) else 0) +
          (∑ e ∈ EL, if infraQuad g (Sym2.map θ e) ≠ 0 then (1 : ℝ) else 0) +
          ∑ y ∈ C, if infraQuad g s(y, θ y) ≠ 0 then (1 : ℝ) else 0 := fun g ↦ by
    rw [infraCount_eq_sum,
      sum_mirror_edges hθ hL hEL hC (fun e ↦ if infraQuad g e ≠ 0 then (1 : ℝ) else 0)]
  -- the quadratic parts of the reflected fields
  have hp1 : ∀ e ∈ EL, infraQuad (infraMirrorPlus θ L f) e = infraQuad f e := by
    intro e he
    induction e using Sym2.ind with
    | _ y z =>
      have hy := hEL _ he y (Sym2.mem_mk_left y z)
      have hz := hEL _ he z (Sym2.mem_mk_right y z)
      rw [infraQuad_mk, infraQuad_mk, infraMirrorPlus_left θ f hy hz,
        infraMirrorPlus_left θ f hz hy]
  have hp2 : ∀ e ∈ EL, infraQuad (infraMirrorPlus θ L f) (Sym2.map θ e) = infraQuad f e := by
    intro e he
    induction e using Sym2.ind with
    | _ y z =>
      have hy := hEL _ he y (Sym2.mem_mk_left y z)
      have hz := hEL _ he z (Sym2.mem_mk_right y z)
      rw [Sym2.map_mk, infraQuad_mk, infraQuad_mk, infraMirrorPlus_right hθ hL f hy hz,
        infraMirrorPlus_right hθ hL f hz hy]
  have hp3 : ∀ y ∈ C, infraQuad (infraMirrorPlus θ L f) s(y, θ y) = 0 := by
    intro y hy
    rw [infraQuad_mk, (infraMirrorPlus_cross hθ hL f (hC hy)).1,
      (infraMirrorPlus_cross hθ hL f (hC hy)).2]
    norm_num
  have hm1 : ∀ e ∈ EL,
      infraQuad (infraMirrorMinus θ L f) e = infraQuad f (Sym2.map θ e) := by
    intro e he
    induction e using Sym2.ind with
    | _ y z =>
      have hy := hEL _ he y (Sym2.mem_mk_left y z)
      have hz := hEL _ he z (Sym2.mem_mk_right y z)
      rw [Sym2.map_mk, infraQuad_mk, infraQuad_mk, infraMirrorMinus_left θ f hy hz,
        infraMirrorMinus_left θ f hz hy]
  have hm2 : ∀ e ∈ EL, infraQuad (infraMirrorMinus θ L f) (Sym2.map θ e) =
      infraQuad f (Sym2.map θ e) := by
    intro e he
    induction e using Sym2.ind with
    | _ y z =>
      have hy := hEL _ he y (Sym2.mem_mk_left y z)
      have hz := hEL _ he z (Sym2.mem_mk_right y z)
      rw [Sym2.map_mk, infraQuad_mk, infraQuad_mk, infraMirrorMinus_right hθ hL f hy hz,
        infraMirrorMinus_right hθ hL f hz hy]
  have hm3 : ∀ y ∈ C, infraQuad (infraMirrorMinus θ L f) s(y, θ y) = 0 := by
    intro y hy
    rw [infraQuad_mk, (infraMirrorMinus_cross hθ hL f (hC hy)).1,
      (infraMirrorMinus_cross hθ hL f (hC hy)).2]
    norm_num
  -- the crossing bonds of `f` contribute at least one
  have hcross : (1 : ℝ) ≤ ∑ y ∈ C, if infraQuad f s(y, θ y) ≠ 0 then (1 : ℝ) else 0 := by
    have h := Finset.single_le_sum
      (f := fun y ↦ if infraQuad f s(y, θ y) ≠ 0 then (1 : ℝ) else 0)
      (fun y _ ↦ by positivity) hx
    simpa only [hfx, ne_eq, not_false_eq_true, ↓reduceIte] using h
  have a1 : (∑ e ∈ EL, if infraQuad (infraMirrorPlus θ L f) e ≠ 0 then (1 : ℝ) else 0) =
      ∑ e ∈ EL, if infraQuad f e ≠ 0 then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun e he ↦ by rw [hp1 e he]
  have a2 : (∑ e ∈ EL,
      if infraQuad (infraMirrorPlus θ L f) (Sym2.map θ e) ≠ 0 then (1 : ℝ) else 0) =
      ∑ e ∈ EL, if infraQuad f e ≠ 0 then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun e he ↦ by rw [hp2 e he]
  have a3 : (∑ y ∈ C,
      if infraQuad (infraMirrorPlus θ L f) s(y, θ y) ≠ 0 then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun y hy ↦ by rw [hp3 y hy]; simp
  have b1 : (∑ e ∈ EL, if infraQuad (infraMirrorMinus θ L f) e ≠ 0 then (1 : ℝ) else 0) =
      ∑ e ∈ EL, if infraQuad f (Sym2.map θ e) ≠ 0 then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun e he ↦ by rw [hm1 e he]
  have b2 : (∑ e ∈ EL,
      if infraQuad (infraMirrorMinus θ L f) (Sym2.map θ e) ≠ 0 then (1 : ℝ) else 0) =
      ∑ e ∈ EL, if infraQuad f (Sym2.map θ e) ≠ 0 then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun e he ↦ by rw [hm2 e he]
  have b3 : (∑ y ∈ C,
      if infraQuad (infraMirrorMinus θ L f) s(y, θ y) ≠ 0 then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun y hy ↦ by rw [hm3 y hy]; simp
  have hplus := hsplit (infraMirrorPlus θ L f)
  have hminus := hsplit (infraMirrorMinus θ L f)
  have hf := hsplit f
  rw [a1, a2, a3] at hplus
  rw [b1, b2, b3] at hminus
  have key : ((infraCount (EL ∪ EL.image (Sym2.map θ) ∪ C.image fun x ↦ s(x, θ x))
        (infraMirrorPlus θ L f) +
      infraCount (EL ∪ EL.image (Sym2.map θ) ∪ C.image fun x ↦ s(x, θ x))
        (infraMirrorMinus θ L f) + 2 : ℕ) : ℝ) ≤
      ((2 * infraCount (EL ∪ EL.image (Sym2.map θ) ∪ C.image fun x ↦ s(x, θ x)) f : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast key

/-! ### Sup norm and continuity -/

section Fintype

variable [Fintype V]

/-- The reflected field `f⁺` has sup norm at most that of `f`. -/
theorem infraMirrorPlus_norm_le (θ : V → V) (L : Finset V) (f : V → V → ℝ) :
    ‖infraMirrorPlus θ L f‖ ≤ ‖f‖ := by
  refine pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.2 fun x ↦ ?_
  refine pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.2 fun y ↦ ?_
  unfold infraMirrorPlus
  split_ifs
  · exact (norm_le_pi_norm (f x) y).trans (norm_le_pi_norm f x)
  · exact (norm_le_pi_norm (f (θ x)) (θ y)).trans (norm_le_pi_norm f (θ x))
  · simp

/-- The reflected field `f⁻` has sup norm at most that of `f`. -/
theorem infraMirrorMinus_norm_le (θ : V → V) (L : Finset V) (f : V → V → ℝ) :
    ‖infraMirrorMinus θ L f‖ ≤ ‖f‖ := by
  refine pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.2 fun x ↦ ?_
  refine pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.2 fun y ↦ ?_
  unfold infraMirrorMinus
  split_ifs
  · exact (norm_le_pi_norm (f (θ x)) (θ y)).trans (norm_le_pi_norm f (θ x))
  · exact (norm_le_pi_norm (f x) y).trans (norm_le_pi_norm f x)
  · simp

omit [Fintype V] in
/-- The bond energy is continuous in the edge field. -/
theorem infraTerm_continuous (S : Finset V) (e : Sym2 V) :
    Continuous fun f : V → V → ℝ ↦ infraTerm f S e := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [infraTerm, Sym2.lift_mk]
    fun_prop

omit [Fintype V] in
/-- The partition function is continuous in the edge field. -/
theorem infraZ_continuous (Vs : Finset V) (E : Finset (Sym2 V)) (β : ℝ) :
    Continuous fun f : V → V → ℝ ↦ infraZ Vs E β f := by
  unfold infraZ
  refine continuous_finsetSum _ fun S _ ↦ ?_
  exact Real.continuous_exp.comp (continuous_const.mul
    (continuous_finsetSum _ fun e _ ↦ infraTerm_continuous S e))

end Fintype

end

end Ising3D
