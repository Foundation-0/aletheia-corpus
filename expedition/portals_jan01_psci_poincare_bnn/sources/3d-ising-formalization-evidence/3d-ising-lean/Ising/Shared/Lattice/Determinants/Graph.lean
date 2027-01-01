import Ising.Shared.Lattice.Determinants.Expand
import Ising.Shared.Lattice.Determinants.Definitions

/-!
# Half-edges of a finite graph and the half-edge matrix `K = J₀ + z (1 + U Uᵗ)`

For a graph `(V, E)` with `E : Finset (Sym2 V)`, the half-edges are modelled as *darts*: ordered
pairs `(a, b)` with `s(a, b) ∈ E`, the dart `(a, b)` being the half of the edge `s(a, b)`
attached to the vertex `a` (`evenDetDart`). The flip `J₀ : (a, b) ↦ (b, a)` exchanges the two
halves of an edge (`evenDetFlip`); without loops it is a fixed-point-free involution. The
dart/vertex incidence matrix is `U` (`evenDetInc`, with a set `T` of darts to which it may be
restricted).

Main statements, over a commutative ring `A`:

* `evenDetInc_transpose_mul_flip_mul`: `Uᵗ J₀ U` is the adjacency matrix;
* `evenDetInc_transpose_mul`: `U_Tᵗ U_T` is the diagonal matrix of the numbers of darts of `T`
  at each vertex (for `T` everything: the degree matrix, `evenDetInc_transpose_mul_univ`);
* `evenDet_sum_stable`: the flip-stable sets of darts are exactly the sets of all darts lying
  over a set `S ⊆ E` of edges (`evenDetLift E S`), which has `2 |S|` elements
  (`evenDetLift_card`);
* in characteristic two, for a loopless graph,
  `det (J₀ + z • (1 + U Uᵗ)) = ∑_{S ⊆ E} z ^ (2 |S|) ∏_a (1 + deg_S a)`
  (`evenDet_det_flip_add_smul`) and `det (J₀ + z • 1) = (1 + z²) ^ |E|`
  (`evenDet_det_flip_add_smul_one`).
-/

open Finset

namespace Ising3D

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Type*} [CommRing A]

/-- The darts (half-edges) of the graph `(V, E)`: the ordered pairs `(a, b)` with
`s(a, b) ∈ E`. The dart `(a, b)` is the half of the edge `s(a, b)` attached to `a`. -/
abbrev evenDetDart (E : Finset (Sym2 V)) : Type _ := {p : V × V // s(p.1, p.2) ∈ E}

/-- The flip `(a, b) ↦ (b, a)` of darts, exchanging the two halves of an edge. -/
def evenDetFlip (E : Finset (Sym2 V)) (h : evenDetDart E) : evenDetDart E :=
  ⟨(h.1.2, h.1.1), by rw [Sym2.eq_swap]; exact h.2⟩

omit [Fintype V] [DecidableEq V] in
/-- The flip of darts is an involution. -/
theorem evenDetFlip_invol (E : Finset (Sym2 V)) : Function.Involutive (evenDetFlip E) :=
  fun _ ↦ rfl

omit [Fintype V] [DecidableEq V] in
/-- In a graph without loops the flip of darts has no fixed point. -/
theorem evenDetFlip_ne (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (h : evenDetDart E) :
    evenDetFlip E h ≠ h := by
  intro hc
  have h1 : h.1.2 = h.1.1 := congrArg (fun d : evenDetDart E ↦ d.1.1) hc
  exact hE _ h.2 (Sym2.mk_isDiag_iff.mpr h1.symm)

/-- The set of all darts lying over a set `S` of edges. -/
def evenDetLift (E S : Finset (Sym2 V)) : Finset (evenDetDart E) :=
  univ.filter fun h ↦ s(h.1.1, h.1.2) ∈ S

/-- The dart/vertex incidence matrix restricted to a set `T` of darts: the entry at
`(h, v)` is `1` if `h ∈ T` is attached to the vertex `v`, and `0` otherwise. -/
def evenDetInc (A : Type*) [CommRing A] (E : Finset (Sym2 V)) (T : Finset (evenDetDart E)) :
    Matrix (evenDetDart E) V A :=
  Matrix.of fun h v ↦ if h ∈ T ∧ h.1.1 = v then 1 else 0

/-- Entries of `U_T U_Tᵗ`: the entry at `(i, j)` is `1` if `i, j ∈ T` are attached to the same
vertex, and `0` otherwise. -/
theorem evenDetInc_mul_transpose_apply (E : Finset (Sym2 V)) (T : Finset (evenDetDart E))
    (i j : evenDetDart E) :
    (evenDetInc A E T * (evenDetInc A E T).transpose) i j =
      if i ∈ T ∧ j ∈ T then (if i.1.1 = j.1.1 then 1 else 0) else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, evenDetInc, Matrix.of_apply]
  rw [Finset.sum_eq_single i.1.1]
  · by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp [hi, hj, eq_comm]
  · intro v _ hv
    have h' : ¬ i.1.1 = v := fun hc ↦ hv hc.symm
    simp [h']
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `U_T U_Tᵗ` is the restriction of `U Uᵗ` to `T × T`. -/
theorem evenDetInc_mul_transpose_restrict (E : Finset (Sym2 V)) (T : Finset (evenDetDart E)) :
    (Matrix.of fun i j ↦ if i ∈ T ∧ j ∈ T then
        (evenDetInc A E univ * (evenDetInc A E univ).transpose) i j else 0) =
      evenDetInc A E T * (evenDetInc A E T).transpose := by
  ext i j
  simp [evenDetInc_mul_transpose_apply]

/-- `U_Tᵗ U_T` is the diagonal matrix whose entry at the vertex `a` is the number of darts of
`T` attached to `a`. -/
theorem evenDetInc_transpose_mul (E : Finset (Sym2 V)) (T : Finset (evenDetDart E)) :
    (evenDetInc A E T).transpose * evenDetInc A E T =
      Matrix.diagonal fun a ↦ ((T.filter (fun h ↦ h.1.1 = a)).card : A) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, evenDetInc, Matrix.of_apply]
  by_cases hab : a = b
  · subst hab
    rw [Matrix.diagonal_apply_eq, Finset.card_filter, Nat.cast_sum,
      ← Finset.sum_subset (Finset.subset_univ T)]
    · refine Finset.sum_congr rfl fun h hh ↦ ?_
      by_cases h1 : h.1.1 = a <;> simp [hh, h1]
    · intro h _ hh
      simp [hh]
  · rw [Matrix.diagonal_apply_ne _ hab]
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    by_cases h1 : h.1.1 = a
    · have h2 : ¬ h.1.1 = b := fun hc ↦ hab (h1.symm.trans hc)
      simp [h2]
    · simp [h1]

/-- `Uᵗ J₀ U` is the adjacency matrix of the graph. -/
theorem evenDetInc_transpose_mul_flip_mul (E : Finset (Sym2 V)) :
    (evenDetInc A E univ).transpose *
        (evenDetPermMat A (evenDetFlip E) * evenDetInc A E univ) = evenDetAdj A E := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, evenDetPermMat_mul_apply _ (evenDetFlip_invol E)]
  simp only [evenDetInc, Matrix.of_apply, evenDetAdj, Finset.mem_univ, true_and]
  by_cases hab : s(a, b) ∈ E
  · rw [Finset.sum_eq_single (⟨(a, b), hab⟩ : evenDetDart E)]
    · simp [evenDetFlip, hab]
    · intro h _ hh
      by_cases h1 : h.1.1 = a
      · have h2 : ¬ (evenDetFlip E h).1.1 = b := by
          intro hc
          exact hh (Subtype.ext (Prod.ext h1 hc))
        simp [h2]
      · simp [h1]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    by_cases h1 : h.1.1 = a
    · have h2 : ¬ (evenDetFlip E h).1.1 = b := by
        intro hc
        have h3 : h.1.2 = b := hc
        exact hab (h1 ▸ h3 ▸ h.2)
      simp [h2]
    · simp [h1]

omit [Fintype V] in
/-- The number of darts lying over `S ⊆ E` and attached to the vertex `a` is the degree of `a`
in `S`. -/
theorem evenDetLift_card_at [Fintype V] (E S : Finset (Sym2 V)) (hS : S ⊆ E) (a : V) :
    ((evenDetLift E S).filter (fun h ↦ h.1.1 = a)).card = (S.filter (fun e ↦ a ∈ e)).card := by
  refine Finset.card_bij (fun h _ ↦ s(h.1.1, h.1.2)) ?_ ?_ ?_
  · intro h hh
    simp only [evenDetLift, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    exact ⟨hh.1, Sym2.mem_iff.mpr (Or.inl hh.2.symm)⟩
  · intro h1 hh1 h2 hh2 heq
    simp only [evenDetLift, Finset.mem_filter, Finset.mem_univ, true_and] at hh1 hh2
    have h3 : h1.1.1 = h2.1.1 := hh1.2.trans hh2.2.symm
    rw [h3] at heq
    exact Subtype.ext (Prod.ext h3 (Sym2.congr_right.mp heq))
  · intro e he
    simp only [Finset.mem_filter] at he
    have hspec := Sym2.other_spec he.2
    have hmem : s(a, Sym2.Mem.other he.2) ∈ E := by rw [hspec]; exact hS he.1
    refine ⟨⟨(a, Sym2.Mem.other he.2), hmem⟩, ?_, hspec⟩
    simp only [evenDetLift, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    rw [hspec]
    exact he.1

/-- All darts lie over the full edge set. -/
theorem evenDetLift_self (E : Finset (Sym2 V)) : evenDetLift E E = univ := by
  ext h
  simp [evenDetLift, h.2]

/-- `Uᵗ U` is the degree matrix of the graph. -/
theorem evenDetInc_transpose_mul_univ (E : Finset (Sym2 V)) :
    (evenDetInc A E univ).transpose * evenDetInc A E univ = evenDetDeg A E := by
  rw [evenDetInc_transpose_mul, evenDetDeg]
  congr 1
  funext a
  rw [← evenDetLift_self, evenDetLift_card_at E E (Finset.Subset.refl E) a]

/-- In a graph without loops there are exactly two darts over each edge: the set of darts lying
over `S ⊆ E` has `2 |S|` elements. -/
theorem evenDetLift_card (E S : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (hS : S ⊆ E) :
    (evenDetLift E S).card = 2 * S.card := by
  have hmaps : ((evenDetLift E S : Finset (evenDetDart E)) : Set (evenDetDart E)).MapsTo
      (fun h : evenDetDart E ↦ s(h.1.1, h.1.2)) (S : Set (Sym2 V)) := by
    intro h hh
    simpa [evenDetLift] using hh
  rw [Finset.card_eq_sum_card_fiberwise hmaps, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := fun h ↦ hE _ (hS he) (Sym2.mk_isDiag_iff.mpr h)
    have h1 : s(a, b) ∈ E := hS he
    have h2 : s(b, a) ∈ E := by rw [Sym2.eq_swap]; exact h1
    have hset : (evenDetLift E S).filter (fun h : evenDetDart E ↦ s(h.1.1, h.1.2) = s(a, b)) =
        {(⟨(a, b), h1⟩ : evenDetDart E), ⟨(b, a), h2⟩} := by
      ext h
      simp only [evenDetLift, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff, Sym2.eq_iff]
      constructor
      · rintro ⟨_, h3⟩
        exact h3
      · intro h3
        refine ⟨?_, h3⟩
        have h4 : s(h.1.1, h.1.2) = s(a, b) := Sym2.eq_iff.mpr h3
        rw [h4]
        exact he
    rw [hset, Finset.card_pair]
    intro hc
    exact hab (congrArg (fun d : evenDetDart E ↦ d.1.1) hc)

/-- In a graph without loops the number of darts is twice the number of edges. -/
theorem evenDetDart_card (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    Fintype.card (evenDetDart E) = 2 * E.card := by
  rw [← Finset.card_univ, ← evenDetLift_self, evenDetLift_card E E hE (Finset.Subset.refl E)]

/-- The set of darts lying over a set of edges is stable under the flip. -/
theorem evenDetLift_stable (E S : Finset (Sym2 V)) :
    ∀ h ∈ evenDetLift E S, evenDetFlip E h ∈ evenDetLift E S := by
  intro h hh
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, evenDetLift] at hh ⊢
  have h1 : s((evenDetFlip E h).1.1, (evenDetFlip E h).1.2) = s(h.1.1, h.1.2) := Sym2.eq_swap
  rw [h1]
  exact hh

/-- The flip-stable sets of darts are exactly the lifts `evenDetLift E S` of the sets `S ⊆ E`
of edges, so a sum over the flip-stable sets of darts is a sum over the subsets of `E`. -/
theorem evenDet_sum_stable {M : Type*} [AddCommMonoid M] (E : Finset (Sym2 V))
    (f : Finset (evenDetDart E) → M) :
    ∑ T ∈ univ.filter (fun T : Finset (evenDetDart E) ↦ ∀ h ∈ T, evenDetFlip E h ∈ T), f T =
      ∑ S ∈ E.powerset, f (evenDetLift E S) := by
  symm
  refine Finset.sum_bij (fun S _ ↦ evenDetLift E S) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro S _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact evenDetLift_stable E S
  · intro S₁ hS₁ S₂ hS₂ heq
    have key : ∀ S₁ S₂ : Finset (Sym2 V), S₁ ⊆ E → evenDetLift E S₁ = evenDetLift E S₂ →
        S₁ ⊆ S₂ := by
      intro S₁ S₂ hS₁ heq e he
      induction e using Sym2.ind with
      | _ a b =>
        have h1 : (⟨(a, b), hS₁ he⟩ : evenDetDart E) ∈ evenDetLift E S₁ := by
          simpa [evenDetLift] using he
        rw [heq] at h1
        simpa [evenDetLift] using h1
    exact Finset.Subset.antisymm (key S₁ S₂ (Finset.mem_powerset.mp hS₁) heq)
      (key S₂ S₁ (Finset.mem_powerset.mp hS₂) heq.symm)
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    refine ⟨T.image (fun h ↦ s(h.1.1, h.1.2)), ?_, ?_⟩
    · rw [Finset.mem_powerset]
      intro e he
      obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp he
      exact h.2
    · ext h
      simp only [evenDetLift, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨h', hh', heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h3 : h' = h := Subtype.ext (Prod.ext h1 h2)
          exact h3 ▸ hh'
        · have h3 : evenDetFlip E h' = h := Subtype.ext (Prod.ext h2 h1)
          exact h3 ▸ hT h' hh'
      · intro hh
        exact ⟨h, hh, rfl⟩

/-- **Determinant of the half-edge matrix.** In characteristic two, for a graph without loops,
`det (J₀ + z • (1 + U Uᵗ)) = ∑_{S ⊆ E} z ^ (2 |S|) * ∏_a (1 + deg_S a)`, where `deg_S a` is the
number of edges of `S` containing the vertex `a`. -/
theorem evenDet_det_flip_add_smul [CharP A 2] (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (z : A) :
    (evenDetPermMat A (evenDetFlip E) +
        z • (1 + evenDetInc A E univ * (evenDetInc A E univ).transpose)).det =
      ∑ S ∈ E.powerset,
        z ^ (2 * S.card) * ∏ a : V, (1 + ((S.filter (fun e ↦ a ∈ e)).card : A)) := by
  have hC : (1 + evenDetInc A E univ * (evenDetInc A E univ).transpose).IsSymm :=
    Matrix.isSymm_one.add (Matrix.isSymm_mul_transpose_self _)
  have hCq : ∀ h : evenDetDart E,
      (1 + evenDetInc A E univ * (evenDetInc A E univ).transpose :
        Matrix (evenDetDart E) (evenDetDart E) A) (evenDetFlip E h) h = 0 := by
    intro h
    have h1 : evenDetFlip E h ≠ h := evenDetFlip_ne E hE h
    have h2 : ¬ (evenDetFlip E h).1.1 = h.1.1 :=
      fun hc ↦ hE _ h.2 (Sym2.mk_isDiag_iff.mpr hc.symm)
    rw [Matrix.add_apply, Matrix.one_apply_ne h1, evenDetInc_mul_transpose_apply]
    simp [h2]
  rw [evenDet_det_permMat_add_smul _ (evenDetFlip_invol E) _ hC hCq,
    evenDet_sum_stable E (fun T ↦ z ^ T.card * (evenDetMix (evenDetFlip E)
      (1 + evenDetInc A E univ * (evenDetInc A E univ).transpose) T).det)]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hS' := Finset.mem_powerset.mp hS
  rw [evenDetLift_card E S hE hS',
    evenDetMix_one_add_det _ (evenDetFlip_invol E) _ _ (evenDetLift_stable E S),
    evenDetInc_mul_transpose_restrict, Matrix.det_one_add_mul_comm, evenDetInc_transpose_mul,
    ← Matrix.diagonal_one, Matrix.diagonal_add, Matrix.det_diagonal]
  congr 1
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [evenDetLift_card_at E S hS' a]

/-- In characteristic two, for a graph without loops, `det (J₀ + z • 1) = (1 + z²) ^ |E|`:
the matrix `J₀ + z • 1` is a direct sum of `|E|` blocks `!![z, 1; 1, z]`. -/
theorem evenDet_det_flip_add_smul_one [CharP A 2] (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (z : A) :
    (evenDetPermMat A (evenDetFlip E) +
        z • (1 : Matrix (evenDetDart E) (evenDetDart E) A)).det = (1 + z ^ 2) ^ E.card := by
  have hCq : ∀ h : evenDetDart E,
      (1 : Matrix (evenDetDart E) (evenDetDart E) A) (evenDetFlip E h) h = 0 :=
    fun h ↦ Matrix.one_apply_ne (evenDetFlip_ne E hE h)
  rw [evenDet_det_permMat_add_smul _ (evenDetFlip_invol E) _ Matrix.isSymm_one hCq,
    evenDet_sum_stable E (fun T ↦ z ^ T.card * (evenDetMix (evenDetFlip E) 1 T).det)]
  have h1 : ∀ S ∈ E.powerset,
      z ^ (evenDetLift E S).card * (evenDetMix (evenDetFlip E) 1 (evenDetLift E S)).det =
        (z ^ 2) ^ S.card * 1 ^ (E.card - S.card) := by
    intro S hS
    have hS' := Finset.mem_powerset.mp hS
    have h2 := evenDetMix_one_add_det (A := A) _ (evenDetFlip_invol E) 0 _
      (evenDetLift_stable E S)
    have h3 : (Matrix.of fun i j : evenDetDart E ↦
        if i ∈ evenDetLift E S ∧ j ∈ evenDetLift E S then
          (0 : Matrix (evenDetDart E) (evenDetDart E) A) i j else 0) = 0 := by
      ext i j
      simp
    rw [h3, add_zero, Matrix.det_one] at h2
    rw [evenDetLift_card E S hE hS', h2, pow_mul, one_pow]
  rw [Finset.sum_congr rfl h1, Finset.sum_pow_mul_eq_add_pow, add_comm]

end Ising3D
