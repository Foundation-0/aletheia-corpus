module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.StarMove.Crossing
public import AbcConjecture.Foundations.DiagonalArgument.Splitting.StarMove.UpperBoundCost

@[expose] public section

namespace AbcFoundations.Diagonal.Splitting.Star
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {D Sy X Λ W : Type} [Fintype D] [Fintype Sy] [Fintype X] {z : ℕ} [Fact (2 ≤ z)]

abbrev StarMoveEdgeKind (D Sy : Type) := D × StarLabel D Sy × StarLabel D Sy

section cells
variable (cl : StarMoveEdgeKind D Sy → Bool → Fin z → Λ) (g : Gd D Sy)
def c4 : Fin 4 → Fin z → Λ := ![cl (e0 g) false, cl (e1 g) false, cl (e0 g) true, cl (e1 g) true]
def c5 (s : ℕ × ℕ) (v : Fin 4) (p : ℕ) : Λ := c4 cl g v (.ofNat z (p + (![s.1, s.2, s.1, s.2] v - bc s * 4)))
def bundleCorner (b : Bool) (p : Fin 5) (s : Bool) : Fin 4 :=
  cond s (![crossingCorner (!b) false false, crossingCorner (!b) true false, 2, 2, 3] p) (![0, 2, 0, 0, 1] p)
abbrev Ce (D Sy Λ : Type) (z : ℕ) := Λ ⊕ (Gd D Sy × Fin 4) × Bool × Fin z
def ce (b : Bool) (s : ℕ × ℕ) (p : Fin 5) (t : Bool) (j : Fin z) : Ce D Sy Λ z :=
  let v := bundleCorner b p t
  let u := cond t (.inl (c5 cl g s v j)) (.inr ((g, v), false, j))
  ![u, u, .inr ((g, v), true, j), .inl (c4 cl g v j), .inl (c4 cl g v j)] p
end cells

variable (π : D → Equiv.Perm X) (cl : StarMoveEdgeKind D Sy → Bool → Fin z → Λ) (n : StarMoveEdgeKind D Sy → X → ℕ)
def squareCorner (g : Gd D Sy) (v : Fin 4) (o : X) : X × StarLabel D Sy := (gp π g v o, gl g v)
lemma squareCorner_inj (g : Gd D Sy) (v) : (squareCorner π g v).Injective := fun _ _ h => (gp π g v).injective (congrArg Prod.fst h)
def lens (o : X) (g : Gd D Sy) : ℕ × ℕ := (n (e0 g) o, n (e1 g) o)
def rest (a : X × StarLabel D Sy → Λ → W) : Prop :=
  (∀ (k : StarMoveIndex D Sy) o (j : Fin z), j < n k o →
    a (o, k.1.2.1) (cl k false j) = a (π k.1.1 o, k.1.2.2) (cl k true j)) ∧
  ∀ g o, (∀ j : Fin z, j < n (e0 g) o - bc (lens n o g) * 4 →
      a (squareCorner π g 0 o) (c4 cl g 0 j) = a (squareCorner π g 2 o) (c4 cl g 2 j)) ∧
    ∀ j : Fin z, j < n (e1 g) o - bc (lens n o g) * 4 →
      a (squareCorner π g 1 o) (c4 cl g 1 j) = a (squareCorner π g 3 o) (c4 cl g 3 j)
def words (a : X × StarLabel D Sy → Λ → W) (g : Gd D Sy) (o : X) (j : ℕ) : Fin 4 → Fin 4 → W :=
  blockWords (c5 cl g (lens n o g)) j fun v => a (squareCorner π g v o)

variable {π cl n}
lemma cut_at {a m : ℕ} (h : m ≤ a) (h' : a ≤ z) (P : Fin z → Prop) : (∀ j : Fin z, j < a → P j) ↔
    (∀ j : Fin z, j < a - m → P j) ∧ ∀ p < m, P (.ofNat z (p + (a - m))) := by
  refine ⟨fun H => ⟨fun j hj => H j (by omega), fun p hp => H _ ((Nat.mod_le ..).trans_lt (by omega))⟩,
    fun H j hj => if e : j < a - m then H.1 j e else ?_⟩
  simpa [Nat.sub_add_cancel (not_lt.1 e)] using H.2 (j - (a - m)) (by omega)
lemma forall_blocks {c : ℕ} (hc : c ≤ z) (P : ℕ → Prop) :
    (∀ p < c * 4, P p) ↔ ∀ j : Fin z, j < c → ∀ r : Fin 4, P (r + 4 * j) :=
  ⟨fun H j hj r => H _ (by have := r.2; omega), fun H p hp => by
    simpa [Nat.mod_add_div] using H ⟨p / 4, by omega⟩ (by dsimp only; omega) ⟨p % 4, by omega⟩⟩
lemma bc_lens_mul_four_le (o : X) (g : Gd D Sy) : bc (lens n o g) * 4 ≤ n (e0 g) o ∧ bc (lens n o g) * 4 ≤ n (e1 g) o :=
  le_min_iff.1 (blockCount_mul_four_le_min (lens n o g))

lemma links_iff (hn : ∀ k o, n k o ≤ z) (a : X × StarLabel D Sy → Λ → W) :
    (∀ k o (j : Fin z), j < n k o → a (pe π k.1 false o, cond false k.2.2 k.2.1) (cl k false j) =
      a (pe π k.1 true o, cond true k.2.2 k.2.1) (cl k true j)) ↔
    rest π cl n a ∧ ∀ u : (Gd D Sy × X) × Fin z, u.2 < bc (lens n u.1.2 u.1.1) →
      words π cl n a u.1.1 u.1.2 u.2 0 = words π cl n a u.1.1 u.1.2 u.2 2 ∧
      words π cl n a u.1.1 u.1.2 u.2 1 = words π cl n a u.1.1 u.1.2 u.2 3 := by
  rw [kinds_bij.surjective.forall, Sum.forall, Sum.forall, rest, and_assoc]
  refine and_congr Iff.rfl ?_
  simp only [Prod.forall (α := Gd D Sy × X), Prod.forall (β := X), ← forall_and]
  refine forall_congr' fun g => forall_congr' fun o => ?_
  rw [forall_and, forall_and, forall_and]
  have k := bc_lens_mul_four_le (n := n) o g
  have k' : bc (lens n o g) ≤ z := by have := hn (e0 g) o; omega
  refine (and_congr (cut_at k.1 (hn ..) _) (cut_at k.2 (hn ..) _)).trans (and_and_and_comm.trans ?_)
  rw [forall_blocks k', forall_blocks k']
  simp only [funext_iff, imp_and, forall_and]
  rfl

abbrev CellAfterNodeMove (D Sy Λ : Type) (z : ℕ) := (StarLabel D Sy × StarLabel D Sy) × Ce D Sy Λ z
variable (cl) in
def bdN (m : StarMoveIndex D Sy → ℕ) (b b' : Bool) (k : StarMoveIndex D Sy) (p : Fin 5) : Bd z (CellAfterNodeMove D Sy Λ z) :=
  (if p = 0 then m (starMoveMap b b' k) else 0, (false, true), fun t j =>
    (cond t (swapStarLabel b' k.1.2.2, k.1.2.2) (swapStarLabel b k.1.2.1, k.1.2.1), .inl (cl (starMoveMap b b' k) t j)))
variable (cl) in
def bdG (μ : Gd D Sy → SquareLoadData) (b : Bool) (g : Gd D Sy) (p : Fin 5) : Bd z (CellAfterNodeMove D Sy Λ z) :=
  (ld b (μ (src b p g)) p, sd b p, fun t j =>
    ((gl (src b p g) (bundleCorner b p t), swapStarLabel b (gl (src b p g) (bundleCorner b p t))), ce cl (src b p g) b (μ (src b p g)).1 p t j))
variable (π cl n) in
def bd (μ : X → Gd D Sy → SquareLoadData) (op : X → Bool) (q : StarMoveIndex D Sy ⊕ Gd D Sy) (p : Fin 5) (o : X) : Bd z (CellAfterNodeMove D Sy Λ z) :=
  q.elim (fun k => bdN cl (n · o) (op o) (op (π k.1.1 o)) k p) fun g => bdG cl (μ o) (op o) g p
variable (π) in
def dest (b : Bool) (x : X × StarLabel D Sy) : X × StarLabel D Sy × StarLabel D Sy := (tg π (swapStarLabel b x.2) x.1, x.2, swapStarLabel b x.2)
variable (π cl n) in
def crossed (μ : X → Gd D Sy → SquareLoadData) (op : X → Bool) (a : X × StarLabel D Sy → Ce D Sy Λ z → W) : Prop :=
  rest π cl n (fun x l => a x (.inl l)) ∧ ∀ g o, crossLinks (!op o) (bc (μ o g).1) ((μ o g).2 !op o) (c5 cl g (μ o g).1)
    fun v l => a (squareCorner π g v o) (l.map id ((g, v), ·))

variable {μ : X → Gd D Sy → SquareLoadData} {op : X → Bool}
lemma bundles_iff (hμ : ∀ o g, (μ o g).1 = lens n o g) (a : X → CellAfterNodeMove D Sy Λ z → W) :
    (∀ q o p (j : Fin z), j < (bd π cl n μ op q p o).1 →
      a (vs π q (bd π cl n μ op q p o).2.1.1 o) ((bd π cl n μ op q p o).2.2 false j) =
        a (vs π q (bd π cl n μ op q p o).2.1.2 o) ((bd π cl n μ op q p o).2.2 true j)) ↔
    crossed π cl n μ op fun x l => a (dest π (op x.1) x).1 ((dest π (op x.1) x).2, l) := by
  rw [crossed, rest, and_assoc]
  refine Sum.forall.trans (and_congr ?_ ?_)
  · rw [forall_comm, iff_comm, forall_comm]
    refine forall_congr' fun o => ?_
    rw [(starMoveMap_involutive (op o) fun k => op (π k o)).surjective.forall]
    refine forall_congr' fun k => ?_
    simp [Fin.forall_fin_succ, starMoveMap, vs, bd, bdN, dest]
  · rw [← forall_and, forall_comm, iff_comm]
    refine (forall_congr' fun g => forall_and.symm).trans (forall_comm.trans (forall_congr' fun o => ?_))
    rw [iff_comm, forall_comm, forall_congr' fun p => (src_inv (op o) p).surjective.forall, forall_comm]
    refine forall_congr' fun g => ?_
    simp only [bd, bdG, Sum.elim_inr, src_inv _ _ g, hμ, crossLinks]
    cases h : op o <;>
      simp [h, hμ, Fin.forall_fin_succ, src, sd, bundleCorner, gl, gp, vs, tg, e0, e1, ce, crossingCorner, ld, dest, squareCorner, lens] <;>
      simp [swapStarLabel] <;> tauto

lemma sum_kinds {M : Type} [AddCommMonoid M] (f : StarMoveEdgeKind D Sy → M) :
    ∑ k, f k = ∑ k : StarMoveIndex D Sy, f k + (∑ g, f (e0 g) + ∑ g, f (e1 g)) := by
  rw [← kinds_bij.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]; rfl

lemma bd_le {K : ℕ} (hμ : ∀ o g, (μ o g).1 = lens n o g) (hr : ∀ o g row, (μ o g).2 row ≤ 8 * bc (μ o g).1)
    (hn : ∀ k o, n k o ≤ K) (q p o) : (bd π cl n μ op q p o).1 ≤ 2 * K := by
  rcases q with k | g
  · have := hn (starMoveMap (op o) (op (π k.1.1 o)) k) o
    simp only [bd, bdN, Sum.elim_inl]; split_ifs <;> omega
  · simp only [bd, bdG, Sum.elim_inr]
    generalize src _ _ _ = g
    have a := bc_lens_mul_four_le (n := n) o g; have b := hr o g !op o; have := hn (e0 g) o; have := hn (e1 g) o
    fin_cases p <;> simp [ld, hμ, lens] at a b ⊢ <;> omega

lemma bd_sum (hμ : ∀ o g, (μ o g).1 = lens n o g) (hr : ∀ o g row, (μ o g).2 row ≤ 8 * bc (μ o g).1) :
    ∑ q, ∑ o, ∑ p, (bd π cl n μ op q p o).1 ≤ 3 * ∑ k, ∑ o, n k o := by
  rw [sum_comm, sum_comm (f := n), mul_sum]
  refine sum_le_sum fun o _ => ?_
  rw [Fintype.sum_sum_type, sum_kinds, mul_add]
  refine add_le_add ?_ ?_
  · rw [← (starMoveMap_involutive (op o) fun k => op (π k o)).bijective.sum_comp fun k : StarMoveIndex D Sy => n k o]
    simp [bd, bdN]; omega
  · simp only [bd, bdG, Sum.elim_inr]
    rw [sum_comm, sum_congr rfl fun p _ => (src_inv (op o) p).bijective.sum_comp fun g =>
      ld (op o) (μ o g) p, sum_comm, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun g _ => ?_
    have a := bc_lens_mul_four_le (n := n) o g; have b := hr o g !op o
    simp [ld, hμ, lens, Fin.sum_univ_five] at a b ⊢; omega

abbrev mult (q : StarMoveIndex D Sy ⊕ Gd D Sy) : ℕ := q.elim (fun _ => 640) fun _ => 1279

lemma cost_sum_sq_bundle_width_eq (o : X) : ∑ q, (∑ p, ((bd π cl n μ op q p o).w : ℝ)) ^ 2 / mult q =
    (∑ k : StarMoveIndex D Sy, (n k o : ℝ) ^ 2) / 640 + cost (μ o) (op o) / 1279 := by
  rw [Fintype.sum_sum_type]
  congr 1
  · conv_rhs => rw [← (starMoveMap_involutive (op o) fun k => op (π k o)).bijective.sum_comp, sum_div]
    simp [Bd.w, bd, bdN]
  · rw [cost, sum_div]; rfl

end
end AbcFoundations.Diagonal.Splitting.Star
