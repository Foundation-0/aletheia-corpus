import Boundary.Coding
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

variable {Q P : Z}
local notation "C" => Cantor

theorem double_diag (m : ModelsZF D) (hx : X ∈ D) (v : FineMeasure D X V)
    {p : Z → Z → Z → Prop}
    (hp : Rel D (fun w : Option (Option Unit) → Z =>
      p (w (some (some ()))) (w (some none)) (w none)))
    (h : ∀ x ∈ X, ∀ y ∈ X, AE V (p x y)) :
    AE V fun s => ∀ x ∈ s, ∀ y ∈ s, p x y s := by
  apply diag m hx v
  · unfold Pred₂
    apply Rel.ball m (Tm.var none)
    exact hp.lift (Option.elim · (some none) (Option.elim · none (fun _ => some (some ()))))
  intro x a
  apply diag m hx v _ (h x a)
  unfold Pred₂
  apply (Tm.const (m.trans _ hx a)).subst
    (P := fun w : Option Unit → Z => fun x => p x (w (some ())) (w none))
  exact hp.lift (Option.elim · (some none) (Option.elim · (some (some ())) (fun _ => none)))

theorem fine_closed (cat : CategoryUnion) (pet : CategoryDifference)
    (m : ModelsZF D) (ad : AD D) (o : Wellorderable D I)
    (u : IsMeasure D I U) (v : FineMeasure D (C D) V)
    (h : ProductTest D I (CountableIn D (C D)) U V) : ClosedUnder D I U (C D) := by
  obtain ⟨Q,P,c⟩ := h
  intro F hf fn
  have hx := cantor_mem m
  have w := m.omega_mem
  have z := natZ_mem m 0
  have hp := c.col.1
  have hq := c.row.1
  have d : AE V fun s => ∀ n ∈ omegaZ, ∀ x ∈ s, ∀ y ∈ s,
      ev F (tailXor D n x y) ∈ ev P s := by
    apply AE.count m v.measure (omega_small m (X := omegaZ) (fun _ k => k))
    · unfold tailXor plus diffBit
      uniform
    intro n hn
    have a := m.trans _ w hn
    apply double_diag m hx v
    · unfold tailXor plus diffBit
      uniform
    intro x b y e
    have j := tail_real m hn (m.trans _ hx b) (m.trans _ hx e)
    have k := value fn j
    exact ((c.symm m u v.measure).limit m v.measure u (u.onAlgebra k)).mpr k
  let E (i s : Z) := ∀ n ∈ omegaZ, ∀ x ∈ s, ∀ y ∈ s,
      i ∈ ev F (tailXor D n x y)
  have p : Pred₂ D E := by unfold Pred₂ E tailXor plus diffBit; uniform
  have pos : AE U fun i => AE (ev Q i) (E i) := by
    apply Iff.mpr (c.flip m u v.measure p)
    apply d.mono v.measure
    intro s hs k
    have a := (countable_parts hs).1
    have q := c.col.atIndex hs
    apply AE.count m q (omega_small m (X := omegaZ) (fun _ t => t))
    · unfold tailXor plus diffBit
      uniform
    intro n hn
    have b := m.trans _ w hn
    apply AE.count m q hs
    · unfold tailXor plus diffBit
      uniform
    intro x l
    have e := m.trans _ a l
    apply AE.count m q hs
    · unfold tailXor plus diffBit
      uniform
    exact fun y r => AE.of_mem (k _ hn _ l _ r)
  refine closed_from_cover cat pet m ad o u hf (f := seen (C D) Q)
    (by unfold seen; model) (fun _ _ => sep_subset) (fun _ a => seen_fine m hx u v c a) pos ?_
  intro i hi row n hn x a y b
  have q := c.row.atIndex hi
  obtain ⟨s,_,r,t,l⟩ := (row.and q ((AE.and (mem_sep.mp a).2 q (mem_sep.mp b).2))).get q
  exact r n hn x t y l

theorem fine_criterion (cat : CategoryUnion) (pet : CategoryDifference)
    (m : ModelsZF D) (ad : AD D) (o : Wellorderable D I)
    (u : IsMeasure D I U) (v : FineMeasure D (C D) V) :
    Criterion D I U (C D) (CountableIn D (C D)) V :=
  criterion m u v.measure (cantor_mem m) (countable_image m) (fine_closed cat pet m ad o u v)

theorem quasi_criterion (cat : CategoryUnion) (pet : CategoryDifference)
    (m : ModelsZF D) (ad : AD D) (dc : Forcing.DC D) (ta : Weak.Universal D)
    (o : Wellorderable D I) (u : IsMeasure D I U) :
    Criterion D I U (C D) (CountableIn D (C D)) (quasi D (C D)) :=
  fine_criterion cat pet m ad o u (quasi_ultra m dc ta (cantor_mem m))


end
end UniversalDet.Boundary

