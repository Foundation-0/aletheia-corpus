import Ising.PaperII.Virial.Shells.Bulk

set_option autoImplicit false

/-!
# The virial shell identity and the central-inversion join, part 9 of 9: `VirJJoin`

Statements designed on 17 December 2026 for the order-34 pipeline of the hand-off repository
(lemmas L1 and L6 of the research note `report/supporting/numerics_2026_12_17`); the plan is in the
evidence folder `paper2_2026_12_17/design_virial`. Conventions (from the first part):
see `VirSFix`.
-/

open Polynomial

namespace Ising3D

noncomputable section

/-! ## §6 The central-inversion join (L6) -/

section join

variable {W : Type*} [DecidableEq W]

/-- The number of edges between `S` and `T` (ordered pairs `(s, t)`, `s ∈ S`, `t ∈ T`). -/
def virJ_cross (G : SimpleGraph W) [DecidableRel G.Adj] (S T : Finset W) : ℕ :=
  ((S ×ˢ T).filter fun p ↦ G.Adj p.1 p.2).card

/-- The partial partition function of the part `X` with the occupied boundary `σ`:
`A_X(σ) = Σ_{S ⊆ X} q^{e(S) + e(S, σ)} ∏_{i ∈ S} z_i`. -/
def virJ_half {A : Type*} [CommRing A] (G : SimpleGraph W) [DecidableRel G.Adj] (q : A)
    (X σ : Finset W) (z : W → A) : A :=
  ∑ S ∈ X.powerset, q ^ (p2B_edgesIn G S + virJ_cross G S σ) * ∏ i ∈ S, z i

omit [DecidableEq W] in
/-- The cross count as a sum over the first part. -/
private theorem virJ_aux_cross_eq_sum (G : SimpleGraph W) [DecidableRel G.Adj]
    (S T : Finset W) :
    virJ_cross G S T = ∑ s ∈ S, (T.filter fun t ↦ G.Adj s t).card := by
  rw [virJ_cross, Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun s _ ↦ (Finset.card_filter _ _).symm

omit [DecidableEq W] in
/-- The cross count is symmetric. -/
private theorem virJ_aux_cross_comm (G : SimpleGraph W) [DecidableRel G.Adj]
    (S T : Finset W) : virJ_cross G S T = virJ_cross G T S := by
  rw [virJ_aux_cross_eq_sum, virJ_aux_cross_eq_sum]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ by
    simp only [G.adj_comm]

/-- The cross count is additive in the first part. -/
private theorem virJ_aux_cross_union (G : SimpleGraph W) [DecidableRel G.Adj]
    (S₁ S₂ T : Finset W) (hd : Disjoint S₁ S₂) :
    virJ_cross G (S₁ ∪ S₂) T = virJ_cross G S₁ T + virJ_cross G S₂ T := by
  simp only [virJ_aux_cross_eq_sum]
  exact Finset.sum_union hd

omit [DecidableEq W] in
/-- The cross count vanishes between separated parts. -/
private theorem virJ_aux_cross_eq_zero (G : SimpleGraph W) [DecidableRel G.Adj]
    (S T : Finset W) (h : ∀ x ∈ S, ∀ y ∈ T, ¬G.Adj x y) : virJ_cross G S T = 0 := by
  rw [virJ_cross, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  rw [Finset.mem_product] at hp
  exact h _ hp.1 _ hp.2

/-- `e(S ⊔ T) = e(S) + e(T) + e(S, T)`. -/
private theorem virJ_aux_edgesIn_union (G : SimpleGraph W) [DecidableRel G.Adj]
    (S T : Finset W) (hd : Disjoint S T) :
    p2B_edgesIn G (S ∪ T) = p2B_edgesIn G S + p2B_edgesIn G T + virJ_cross G S T := by
  induction S using Finset.induction_on with
  | empty => simp [virJ_cross, p2B_edgesIn]
  | insert v S hv ih =>
    have hvT : v ∉ T := Finset.disjoint_left.1 hd (Finset.mem_insert_self v S)
    have hST : Disjoint S T := hd.mono_left (Finset.subset_insert v S)
    have hvST : v ∉ S ∪ T := by simp [hv, hvT]
    rw [Finset.insert_union, p2V_edgesIn_insert G v _ hvST, p2V_edgesIn_insert G v _ hv,
      ih hST, Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter hST), virJ_aux_cross_eq_sum,
      virJ_aux_cross_eq_sum, Finset.sum_insert hv]
    ring

/-- A sum over the subsets of a disjoint union, as an iterated sum. -/
private theorem virJ_aux_sum_powerset_union {M : Type*} [AddCommMonoid M]
    (X Y : Finset W) (hd : Disjoint X Y) (f : Finset W → M) :
    ∑ H ∈ (X ∪ Y).powerset, f H = ∑ S ∈ X.powerset, ∑ T ∈ Y.powerset, f (S ∪ T) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p ↦ p.1 ∪ p.2) (fun H ↦ (H ∩ X, H ∩ Y)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp ⊢
    exact Finset.union_subset_union hp.1 hp.2
  · intro H _
    simp only [Finset.mem_product, Finset.mem_powerset]
    exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp
    have e₁ : (p.1 ∪ p.2) ∩ X = p.1 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp.1,
        Finset.disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hp.2), Finset.union_empty]
    have e₂ : (p.1 ∪ p.2) ∩ Y = p.2 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp.2,
        Finset.disjoint_iff_inter_eq_empty.mp (hd.mono_left hp.1), Finset.empty_union]
    simp [e₁, e₂]
  · intro H hH
    simp only [Finset.mem_powerset] at hH
    simp only
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hH]
  · intro p _
    rfl

/-- **L6.1, the separator identity** (any graph, any activities, any commutative ring): if
`Λ = Lo ⊔ P ⊔ Up` and no edge joins `Lo` and `Up`, then
`Q_Λ(z) = Σ_{σ ⊆ P} q^{e(σ)} z^σ A_Lo(σ) A_Up(σ)`. -/
theorem virJ_separator {A : Type*} [CommRing A] (G : SimpleGraph W) [DecidableRel G.Adj]
    (q : A) (Lo P Up : Finset W) (z : W → A) (h₁ : Disjoint Lo P) (h₂ : Disjoint Lo Up)
    (h₃ : Disjoint P Up) (hsep : ∀ x ∈ Lo, ∀ y ∈ Up, ¬G.Adj x y) :
    virS_Q (virS_wt G q) (Lo ∪ P ∪ Up) z =
      ∑ σ ∈ P.powerset, q ^ p2B_edgesIn G σ * (∏ i ∈ σ, z i) *
        virJ_half G q Lo σ z * virJ_half G q Up σ z := by
  have hLPU : Disjoint (Lo ∪ P) Up := Finset.disjoint_union_left.2 ⟨h₂, h₃⟩
  simp only [virS_Q, virS_wt, Algebra.algebraMap_self, RingHom.id_apply]
  rw [virJ_aux_sum_powerset_union _ _ hLPU]
  simp_rw [virJ_aux_sum_powerset_union _ _ h₁]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  simp only [virJ_half, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun SU hSU ↦ ?_
  refine Finset.sum_congr rfl fun SL hSL ↦ ?_
  rw [Finset.mem_powerset] at hσ hSL hSU
  have dLσ : Disjoint SL σ := (h₁.mono_left hSL).mono_right hσ
  have dLU : Disjoint SL SU := (h₂.mono_left hSL).mono_right hSU
  have dσU : Disjoint σ SU := (h₃.mono_left hσ).mono_right hSU
  have dU : Disjoint (SL ∪ σ) SU := Finset.disjoint_union_left.2 ⟨dLU, dσU⟩
  have hc0 : virJ_cross G SL SU = 0 :=
    virJ_aux_cross_eq_zero G SL SU fun x hx y hy ↦ hsep x (hSL hx) y (hSU hy)
  rw [virJ_aux_edgesIn_union G _ _ dU, virJ_aux_edgesIn_union G _ _ dLσ,
    virJ_aux_cross_union G _ _ _ dLσ, hc0, virJ_aux_cross_comm G σ SU,
    Finset.prod_union dU, Finset.prod_union dLσ]
  simp only [pow_add]
  ring

/-- The central inversion `x ↦ (a - 1, b - 1, c - 1) - x` of the box `a × b × c`. -/
def virJ_R (a b c : ℕ) (x : Site) : Site :=
  ![(a : ℤ) - 1 - x 0, (b : ℤ) - 1 - x 1, (c : ℤ) - 1 - x 2]

/-- The middle plane `P = {x : 2 (x_1 + x_2 + x_3) = d}`, `d = a + b + c - 3`. -/
def virJ_P (a b c : ℕ) : Finset Site :=
  (box ![a, b, c]).filter fun x ↦ 2 * (x 0 + x 1 + x 2) = (a : ℤ) + b + c - 3

/-- The lower half `{2 s(x) < d}`. -/
def virJ_Lo (a b c : ℕ) : Finset Site :=
  (box ![a, b, c]).filter fun x ↦ 2 * (x 0 + x 1 + x 2) < (a : ℤ) + b + c - 3

/-- The upper half `{2 s(x) > d}`. -/
def virJ_Up (a b c : ℕ) : Finset Site :=
  (box ![a, b, c]).filter fun x ↦ (a : ℤ) + b + c - 3 < 2 * (x 0 + x 1 + x 2)

/-- Membership in the box `a × b × c`, coordinatewise. -/
private theorem virJ_aux_mem_box (a b c : ℕ) (x : Site) :
    x ∈ box ![a, b, c] ↔
      (0 ≤ x 0 ∧ x 0 < a) ∧ (0 ≤ x 1 ∧ x 1 < b) ∧ (0 ≤ x 2 ∧ x 2 < c) := by
  simp [box, Fintype.mem_piFinset, Fin.forall_fin_succ]

/-- The inversion is an involution. -/
private theorem virJ_aux_R_R (a b c : ℕ) (x : Site) : virJ_R a b c (virJ_R a b c x) = x := by
  funext i
  fin_cases i <;> simp [virJ_R]

/-- The inversion maps the box onto itself. -/
private theorem virJ_aux_R_mem_box (a b c : ℕ) (x : Site) :
    virJ_R a b c x ∈ box ![a, b, c] ↔ x ∈ box ![a, b, c] := by
  simp only [virJ_aux_mem_box]
  simp only [virJ_R, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  omega

/-- The inversion reverses the coordinate sum about `d / 2`. -/
private theorem virJ_aux_R_sum (a b c : ℕ) (x : Site) :
    virJ_R a b c x 0 + virJ_R a b c x 1 + virJ_R a b c x 2 =
      ((a : ℤ) + b + c - 3) - (x 0 + x 1 + x 2) := by
  simp only [virJ_R, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- A translate under the inversion: `R y = R x + e ↔ x = y + e`. -/
private theorem virJ_aux_R_eq_add (a b c : ℕ) (x y e : Site) :
    virJ_R a b c y = virJ_R a b c x + e ↔ x = y + e := by
  constructor <;> intro h <;>
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    funext i
    fin_cases i <;> simp [virJ_R] at h0 h1 h2 ⊢ <;> omega

/-- The inversion preserves adjacency in `ℤ³`. -/
private theorem virJ_aux_R_adj (a b c : ℕ) (x y : Site) :
    (p2J_lat 3).Adj (virJ_R a b c x) (virJ_R a b c y) ↔ (p2J_lat 3).Adj x y := by
  change (∃ i, _ ∨ _) ↔ ∃ i, _ ∨ _
  simp only [virJ_aux_R_eq_add]
  exact exists_congr fun i ↦ or_comm

/-- A bond of `ℤ³` changes the coordinate sum by `± 1`. -/
private theorem virJ_aux_adj_sum (x y : Site) (h : (p2J_lat 3).Adj x y) :
    y 0 + y 1 + y 2 = x 0 + x 1 + x 2 + 1 ∨ x 0 + x 1 + x 2 = y 0 + y 1 + y 2 + 1 := by
  obtain ⟨i, h | h⟩ := h <;> subst h <;> fin_cases i <;> simp <;> omega

/-- An involution that maps `S` into `T` and `T` into `S` maps `S` onto `T`. -/
private theorem virJ_aux_image_invol {f : W → W} (hf : Function.Involutive f)
    (S T : Finset W) (hST : ∀ x ∈ S, f x ∈ T) (hTS : ∀ y ∈ T, f y ∈ S) : S.image f = T := by
  ext y
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hST x hx
  · intro hy
    exact ⟨f y, hTS y hy, hf y⟩

/-- **L6.2, the geometry.** For `d` even: the box is `Lo ⊔ P ⊔ Up`; the inversion maps the box
to itself, fixes `P` and exchanges `Lo` and `Up`, preserves adjacency; no bond lies inside `P`;
no bond joins `Lo` and `Up` (a bond changes `s(x)` by `±1`). -/
theorem virJ_geom (a b c : ℕ) (hd : Even ((a : ℤ) + b + c - 3)) :
    box ![a, b, c] = virJ_Lo a b c ∪ virJ_P a b c ∪ virJ_Up a b c ∧
      Disjoint (virJ_Lo a b c) (virJ_P a b c) ∧ Disjoint (virJ_Lo a b c) (virJ_Up a b c) ∧
      Disjoint (virJ_P a b c) (virJ_Up a b c) ∧
      (∀ x, virJ_R a b c (virJ_R a b c x) = x) ∧
      (virJ_P a b c).image (virJ_R a b c) = virJ_P a b c ∧
      (virJ_Lo a b c).image (virJ_R a b c) = virJ_Up a b c ∧
      (∀ x y, (p2J_lat 3).Adj (virJ_R a b c x) (virJ_R a b c y) ↔ (p2J_lat 3).Adj x y) ∧
      (∀ x ∈ virJ_P a b c, ∀ y ∈ virJ_P a b c, ¬(p2J_lat 3).Adj x y) ∧
      (∀ x ∈ virJ_Lo a b c, ∀ y ∈ virJ_Up a b c, ¬(p2J_lat 3).Adj x y) := by
  obtain ⟨k, hk⟩ := hd
  have hinv : Function.Involutive (virJ_R a b c) := virJ_aux_R_R a b c
  simp only [virJ_Lo, virJ_P, virJ_Up]
  refine ⟨?_, ?_, ?_, ?_, hinv, ?_, ?_, virJ_aux_R_adj a b c, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      rcases lt_trichotomy (2 * (x 0 + x 1 + x 2)) ((a : ℤ) + b + c - 3) with h | h | h
      exacts [Or.inl (Or.inl ⟨hx, h⟩), Or.inl (Or.inr ⟨hx, h⟩), Or.inr ⟨hx, h⟩]
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  all_goals first
    | exact Finset.disjoint_left.2 fun x h₁ h₂ ↦ by
        simp only [Finset.mem_filter] at h₁ h₂
        omega
    | refine virJ_aux_image_invol hinv _ _ (fun x hx ↦ ?_) (fun x hx ↦ ?_) <;>
      · simp only [Finset.mem_filter] at hx ⊢
        rw [virJ_aux_R_mem_box, virJ_aux_R_sum]
        exact ⟨hx.1, by omega⟩
    | intro x hx y hy hxy
      simp only [Finset.mem_filter] at hx hy
      rcases virJ_aux_adj_sum x y hxy with h | h <;> omega

/-- Reindexing a sum over subsets by the image under an involution. -/
private theorem virJ_aux_sum_powerset_image {M : Type*} [AddCommMonoid M] {f : W → W}
    (hf : Function.Involutive f) (Λ : Finset W) (F : Finset W → M) :
    ∑ S ∈ Λ.powerset, F (S.image f) = ∑ S ∈ (Λ.image f).powerset, F S := by
  have hff : ∀ S : Finset W, (S.image f).image f = S := fun S ↦ by
    rw [Finset.image_image, hf.comp_self, Finset.image_id]
  refine Finset.sum_nbij' (fun S ↦ S.image f) (fun S ↦ S.image f) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_powerset] at hS ⊢
    exact Finset.image_subset_image hS
  · intro S hS
    simp only [Finset.mem_powerset] at hS ⊢
    simpa [hff] using Finset.image_subset_image (f := f) hS
  · exact fun S _ ↦ hff S
  · exact fun S _ ↦ hff S
  · exact fun S _ ↦ rfl

/-- The cross count is invariant under an injective map preserving adjacency. -/
private theorem virJ_aux_cross_image (G : SimpleGraph W) [DecidableRel G.Adj] {f : W → W}
    (hf : Function.Injective f) (hadj : ∀ x y, G.Adj (f x) (f y) ↔ G.Adj x y)
    (S T : Finset W) : virJ_cross G (S.image f) (T.image f) = virJ_cross G S T := by
  rw [virJ_aux_cross_eq_sum, virJ_aux_cross_eq_sum, Finset.sum_image fun x _ y _ h ↦ hf h]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.filter_image, Finset.card_image_of_injective _ hf]
  simp only [hadj]

/-- **L6.3, the join at fixed activities.** For `d` even and activities invariant under the
inversion, `Q_box(z) = Σ_{σ ⊆ P} z^σ A(σ) A(Rσ)` with `A = A_Lo` (one half sweep). -/
theorem virJ_join {A : Type*} [CommRing A] (a b c : ℕ) (hd : Even ((a : ℤ) + b + c - 3))
    (q : A) (z : Site → A) (hz : ∀ x ∈ box ![a, b, c], z (virJ_R a b c x) = z x) :
    virS_Q (virS_wt (p2J_lat 3) q) (box ![a, b, c]) z =
      ∑ σ ∈ (virJ_P a b c).powerset, (∏ i ∈ σ, z i) *
        virJ_half (p2J_lat 3) q (virJ_Lo a b c) σ z *
        virJ_half (p2J_lat 3) q (virJ_Lo a b c) (σ.image (virJ_R a b c)) z := by
  obtain ⟨hU, h₁, h₂, h₃, hinv, -, hLo, hadj, hPP, hsep⟩ := virJ_geom a b c hd
  have hinv' : Function.Involutive (virJ_R a b c) := hinv
  rw [hU, virJ_separator _ q _ _ _ z h₁ h₂ h₃ hsep]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [Finset.mem_powerset] at hσ
  have he : p2B_edgesIn (p2J_lat 3) σ = 0 := by
    rw [p2B_edgesIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [Finset.mk_mem_sym2_iff] at he
      exact hPP u (hσ he.1) v (hσ he.2)
  rw [he, pow_zero, one_mul, ← hLo, virJ_half, virJ_half, ← virJ_aux_sum_powerset_image hinv']
  congr 1
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [Finset.mem_powerset] at hT
  rw [p2J_edgesIn_image (p2J_lat 3) (p2J_lat 3) _ T hinv'.injective.injOn
      (fun u _ v _ ↦ hadj u v),
    ← virJ_aux_cross_image (p2J_lat 3) hinv'.injective hadj T (σ.image (virJ_R a b c)),
    Finset.image_image, hinv'.comp_self, Finset.image_id,
    Finset.prod_image hinv'.injective.injOn]
  congr 1
  exact Finset.prod_congr rfl fun i hi ↦ hz i (Finset.mem_filter.1 (hT hi)).1

/-- **L6-weak (first milestone): the join at a constant activity** `z_i = t` (fixed fugacity;
`R`-invariance is automatic). -/
theorem virJ_join_const {A : Type*} [CommRing A] (a b c : ℕ) (hd : Even ((a : ℤ) + b + c - 3))
    (q t : A) :
    virS_Q (virS_wt (p2J_lat 3) q) (box ![a, b, c]) (fun _ ↦ t) =
      ∑ σ ∈ (virJ_P a b c).powerset, t ^ σ.card *
        virJ_half (p2J_lat 3) q (virJ_Lo a b c) σ (fun _ ↦ t) *
        virJ_half (p2J_lat 3) q (virJ_Lo a b c) (σ.image (virJ_R a b c)) (fun _ ↦ t) := by
  rw [virJ_join a b c hd q (fun _ ↦ t) fun _ _ ↦ rfl]
  simp only [Finset.prod_const]

/-- The lattice-gas weight is invariant under the inversion. -/
private theorem virJ_aux_wt_image {R : Type*} [CommRing R] (a b c : ℕ) (q : R)
    (S : Finset Site) :
    virS_wt (p2J_lat 3) q (S.image (virJ_R a b c)) = virS_wt (p2J_lat 3) q S := by
  rw [virS_wt, virS_wt, p2J_edgesIn_image (p2J_lat 3) (p2J_lat 3) _ S
    (Function.Involutive.injective (virJ_aux_R_R a b c)).injOn
    fun u _ v _ ↦ virJ_aux_R_adj a b c u v]

/-- The inversion maps the box onto itself (as a `Finset` image). -/
private theorem virJ_aux_box_image (a b c : ℕ) :
    (box ![a, b, c]).image (virJ_R a b c) = box ![a, b, c] :=
  virJ_aux_image_invol (virJ_aux_R_R a b c) _ _
    (fun x hx ↦ (virJ_aux_R_mem_box a b c x).2 hx) fun x hx ↦ (virJ_aux_R_mem_box a b c x).2 hx

/-- `Q_box` is invariant under the inversion of the activities. -/
private theorem virJ_aux_Q_reflect {R : Type*} [CommRing R] (a b c : ℕ) (q : R)
    (z : Site → PowerSeries R) :
    virS_Q (virS_wt (p2J_lat 3) q) (box ![a, b, c]) (fun j ↦ z (virJ_R a b c j)) =
      virS_Q (virS_wt (p2J_lat 3) q) (box ![a, b, c]) z := by
  have hinv : Function.Involutive (virJ_R a b c) := virJ_aux_R_R a b c
  unfold virS_Q
  conv_rhs => rw [← virJ_aux_box_image a b c, ← virJ_aux_sum_powerset_image hinv]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [virJ_aux_wt_image, Finset.prod_image hinv.injective.injOn]

/-- `R_i` of the box transforms covariantly under the inversion of the activities. -/
private theorem virJ_aux_Qd_reflect {R : Type*} [CommRing R] (a b c : ℕ) (q : R)
    (z : Site → PowerSeries R) (i : Site) :
    virS_Qd (virS_wt (p2J_lat 3) q) (box ![a, b, c]) (fun j ↦ z (virJ_R a b c j)) i =
      virS_Qd (virS_wt (p2J_lat 3) q) (box ![a, b, c]) z (virJ_R a b c i) := by
  have hinv : Function.Involutive (virJ_R a b c) := virJ_aux_R_R a b c
  unfold virS_Qd
  conv_rhs => rw [← virJ_aux_box_image a b c, ← Finset.image_erase hinv.injective,
    ← virJ_aux_sum_powerset_image hinv]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [← Finset.image_insert, virJ_aux_wt_image, Finset.prod_image hinv.injective.injOn]

/-- **L6.4.** The fixed-density activities of a box are invariant under the central inversion
(`virS_F_image`-style transport of the solution and `virS_act_eq`). -/
theorem virJ_act_reflect {R : Type*} [CommRing R] (a b c : ℕ) (q : R) (x : Site) :
    virS_act (virS_wt (p2J_lat 3) q) (fun _ ↦ 1) (box ![a, b, c]) (virJ_R a b c x) =
      virS_act (virS_wt (p2J_lat 3) q) (fun _ ↦ 1) (box ![a, b, c]) x := by
  set u := virS_act (virS_wt (p2J_lat 3) q) (fun _ ↦ 1) (box ![a, b, c]) with hu_def
  have hspec := virS_act_spec (virS_wt (p2J_lat 3) q) (virS_wt_empty _ q) (virS_wt_single _ q)
    (fun _ ↦ 1) (box ![a, b, c])
  rw [← hu_def] at hspec
  have hu : virS_IsAct (virS_wt (p2J_lat 3) q) (fun _ ↦ 1) (box ![a, b, c])
      (fun j ↦ u (virJ_R a b c j)) := by
    refine ⟨fun i ↦ hspec.1 _, fun i hi ↦ hspec.2.1 _ fun h ↦ hi ?_, fun i hi ↦ ?_⟩
    · exact (virJ_aux_R_mem_box a b c i).1 h
    · have h := hspec.2.2 _ ((virJ_aux_R_mem_box a b c i).2 hi)
      have hz : virS_z (fun _ ↦ (1 : R)) (fun j ↦ u (virJ_R a b c j)) =
          fun j ↦ virS_z (fun _ ↦ (1 : R)) u (virJ_R a b c j) := rfl
      rw [hz, virJ_aux_Q_reflect, virJ_aux_Qd_reflect]
      exact h
  have h := virS_act_eq (virS_wt (p2J_lat 3) q) (virS_wt_empty _ q) (virS_wt_single _ q)
    (fun _ ↦ 1) (box ![a, b, c]) _ hu
  rw [← hu_def] at h
  exact (congrFun h x).symm

/-- **L6.5, the join for the virial kernel.** At the fixed-density activities
`z = ρ u(ρ)` of the box, as an identity of power series in `ρ`. -/
theorem virJ_join_virial {R : Type*} [CommRing R] (a b c : ℕ)
    (hd : Even ((a : ℤ) + b + c - 3)) (q : R) :
    virS_Q (virS_wt (p2J_lat 3) q) (box ![a, b, c])
        (virS_z (fun _ ↦ 1) (virS_act (virS_wt (p2J_lat 3) q) (fun _ ↦ 1) (box ![a, b, c]))) =
      ∑ σ ∈ (virJ_P a b c).powerset,
        (∏ i ∈ σ, virS_z (fun _ ↦ 1)
          (virS_act (virS_wt (p2J_lat 3) q) (fun _ ↦ 1) (box ![a, b, c])) i) *
        virJ_half (p2J_lat 3) (PowerSeries.C q) (virJ_Lo a b c) σ
          (virS_z (fun _ ↦ 1) (virS_act (virS_wt (p2J_lat 3) q) (fun _ ↦ 1) (box ![a, b, c]))) *
        virJ_half (p2J_lat 3) (PowerSeries.C q) (virJ_Lo a b c) (σ.image (virJ_R a b c))
          (virS_z (fun _ ↦ 1)
            (virS_act (virS_wt (p2J_lat 3) q) (fun _ ↦ 1) (box ![a, b, c]))) := by
  rw [← virJ_join a b c hd (PowerSeries.C q) _ fun x _ ↦ by
    simp only [virS_z, virJ_act_reflect]]
  unfold virS_Q
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp only [virS_wt, map_pow, Algebra.algebraMap_self, RingHom.id_apply,
    PowerSeries.algebraMap_apply]

end join

end

end Ising3D
