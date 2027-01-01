import Expanded.Strict.Result
import Expanded.Strict.Matrix
import Expanded.Strict.Swap

/-! Independent signatures. The comparisons, block sizes, matrix
projections, grid inverse, and order of the name and generic quantifiers
are checked directly against the individual proofs. -/
namespace UniversalDet.Expanded
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary MitchellChoice
variable {D W M B I K U V A C X Y F d f i j L N H g h s z y ρ : Z} {κ δ : Ord}

section
variable {P Q : Z}

example (m : ModelsZF D) (o : I.IsOrdinal) (u : IsMeasure D I U) (v : IsMeasure D I V)
    (c : Coupling D I I U V Q P) (a : AE U fun i => AE (ev Q i) fun j => j ∈ i) :
    ∃ G ∈ D, IsFunc I (measures D I) G ∧
      ∀ X ∈ powers D I, X ∈ V ↔ test I (measures D I) G X ∈ U :=
  Strict.below m o u v c a

example (m : ModelsZF D) (o : I.IsOrdinal) (u : IsMeasure D I U) (v : IsMeasure D I V)
    (c : Coupling D I I U V Q P)
    (a : ¬ AE U fun i => AE (ev Q i) fun j => j ∈ i)
    (b : ¬ AE U fun i => AE (ev Q i) fun j => i ∈ j) : U = V :=
  Strict.diagonal m o u v c a b

example (m : ModelsZF D) (o : I.IsOrdinal) (u : IsMeasure D I U) (v : IsMeasure D I V)
    (ne : U ≠ V) (c : ∃ Q P, Coupling D I I U V Q P) :
    Ketonen D I U V ∨ Ketonen D I V U :=
  Strict.ketonen m o u v ne c

example (m : ModelsZF D) (o : I.IsOrdinal) (u : OrdNormal D I U) (v : OrdNormal D I V)
    (ne : U ≠ V)
    (c : ∃ (T : Type 1) (R : T → T → Prop) (r : Boundary.Raw D I U) (s : Boundary.Raw D I V)
      (a : Boundary.Upper R r) (b : Boundary.Upper R s),
      ∀ x, ∀ hx : x ∈ D, a.arrow (Boundary.Unary.ground hx) = b.arrow (Boundary.Unary.ground hx)) :
    (∃ L G, TA.Rep D I L G ∧ ∀ T f, TA.Rep D I T f →
      (TA.Belongs V f G ↔ ∃ X ∈ U, TA.CutClass V f X)) ∨
    (∃ L G, TA.Rep D I L G ∧ ∀ T f, TA.Rep D I T f →
      (TA.Belongs U f G ↔ ∃ X ∈ V, TA.CutClass U f X)) :=
  Strict.direction m o u v ne c

example (m : ModelsZF D) (o : I.IsOrdinal) (u : OrdNormal D I U) (v : OrdNormal D I V)
    (ne : U ≠ V) (c : Boundary.Square D I I U V) :
    (Mitchell D I U V ∧ ¬ Mitchell D I V U) ∨ (Mitchell D I V U ∧ ¬ Mitchell D I U V) :=
  Strict.exclusive m o u v ne c
end

section
variable {R : Z}

example (m : ModelsZF W) (h : I ∈ W) (k : X ∈ W) (s : X ⊆ I)
    (a : f ∈ W) (p : IsFunc I X f) (q : Bounds.Injects I X f) :
    ∃ b ∈ W, Onto I X b ∧ Bounds.Injects I X b :=
  Blocks.absorb m h k s a p q

example (m : ModelsZF W) (h : κ.toZFSet ∈ W) (k : Ordinal.omega0 ≤ κ) :
    let J := κ.toZFSet
    ∃ L R, L ∈ W ∧ R ∈ W ∧ L ∪ R = J ∧ L ∩ R = ∅ ∧
      (∃ f ∈ W, Onto J L f ∧ Bounds.Injects J L f) ∧
      (∃ b ∈ W, Onto J R b ∧ Bounds.Injects J R b) :=
  Blocks.partition m h k

example (m : ModelsZF W) (s : Blocks.Split W I L R) (p : Patterns W I A B)
    (a : f ∈ W) (b : Onto I R f) (c : Bounds.Injects I R f) :
    ∀ X ∈ powers W L, ∃ t ∈ W, IsFunc (powers W I) B t ∧ Bounds.Injects (powers W I) B t ∧
      ∀ Y U, pair Y U ∈ t → (∀ i ∈ L, i ∈ X ↔ ∃ E ∈ U, pair i E ∈ A) ∧
        ∀ i ∈ I, i ∈ Y ↔ ∃ E ∈ U, pair (ev f i) E ∈ A :=
  Blocks.vary m s p a b c

example (m : ModelsZF W) (h : κ.toZFSet ∈ W) (k : Ordinal.omega0 ≤ κ) :
    let J := κ.toZFSet
    ∃ L R, Blocks.Split W J L R ∧ ∀ A B, Patterns W J A B →
      ∀ X ∈ powers W L, ∃ b ∈ W, IsFunc (powers W J) B b ∧ Bounds.Injects (powers W J) B b ∧
        ∀ Y U, pair Y U ∈ b → ∀ i ∈ L, i ∈ X ↔ ∃ E ∈ U, pair i E ∈ A :=
  Blocks.simultaneous m h k
end

open Forcing Iteration Search.Code.Collapse Tri
section
open MitchellChoice.Cut

example (r : Columns.Ready M κ δ)
    (e : nodes (extension M H) κ.toZFSet = nodes M κ.toZFSet)
    (u : TreeGen (extension M H) κ.toZFSet g) {p : Z} :
    p ∈ recover (Q M κ δ) H (Cut.graph M κ δ) g ↔
      p ∈ Q M κ δ ∧ ∃ q ∈ H, ∃ a b, pair a b ∈ g ∧ p ⊆ q ∪ block a b :=
  Matrix.exact_form r e u

example (r : Columns.Ready M κ δ)
    (a : Generic M (R M κ δ) (reverse (R M κ δ)) H)
    (e : nodes (extension M H) κ.toZFSet = nodes M κ.toZFSet)
    (u : TreeGen (extension M H) κ.toZFSet g) :
    Generic M (Q M κ δ) (reverse (Q M κ δ)) (recover (Q M κ δ) H (Cut.graph M κ δ) g) :=
  Matrix.generic r a e u

example (r : Columns.Ready M κ δ)
    (a : Generic M (R M κ δ) (reverse (R M κ δ)) H)
    (e : nodes (extension M H) κ.toZFSet = nodes M κ.toZFSet)
    (u : Generic (extension M H) (nodes (extension M H) κ.toZFSet)
      (Tri.order (extension M H) κ.toZFSet) g) :
    ∃ J, Generic M (Q M κ δ) (reverse (Q M κ δ)) J ∧ J ∩ R M κ δ = H ∧
      branch M J κ δ = g ∧ extension M J = extension (extension M H) g :=
  Matrix.reassemble r a e u
end

open Indexing Swap

example (m : ModelsZF B) (h : κ.toZFSet ∈ B) (k : Ordinal.omega0 ≤ κ) :
    let J := κ.toZFSet
    ∃ F ∈ B, ∃ d ∈ B, (IsFunc J (prod J J) F ∧ ∀ x ∈ prod J J, ∃ i ∈ J, pair i x ∈ F) ∧
      Bounds.Injects J (prod J J) F ∧
      (IsFunc (prod J J) J d ∧ ∀ i ∈ J, ∃ x ∈ prod J J, pair x i ∈ d) ∧
      Bounds.Injects (prod J J) J d ∧ ∀ x i, pair x i ∈ d ↔ pair i x ∈ F :=
  Indexing.bijection m h k

example (c : Coordinates I F d) (o : I.IsOrdinal) (a : i ∈ I) (b : j ∈ I)
    (p : pair i A ∈ lines W I F X) : j ∈ A ↔ ev d (pair i j) ∈ X :=
  c.tests o a b p

example (c : Coordinates I F d) (w : ModelsZF W) (k : I ∈ W) (a : d ∈ W)
    (b : i ∈ I) (v : h ∈ I) :
    let E := I.sep fun j => ev d (pair i j) ∈ h
    E ∈ W ∧ ∃ f ∈ W, IsFunc E h f ∧ Bounds.Injects E h f :=
  c.small w k a b v

example (c : Coordinates κ.toZFSet F d) (w : ModelsZF W) (k : κ.toZFSet ∈ W)
    (r : RegularBound W κ) (hf : F ∈ W) (v : h ∈ κ.toZFSet) :
    ∃ a ∈ κ.toZFSet, ∀ j ∈ κ.toZFSet, a ∈ j →
      ∀ i ∈ κ.toZFSet, h ⊆ ev d (pair i j) :=
  c.tail w k r hf v

example (m : ModelsZF M) (o : K.IsOrdinal) (k : K ∈ M) (p : ∅ ∈ K) (n : z ∈ M) :
    let P := nodes M K
    let R := Tri.order M K
    let v := fun i => bindVar (check (pair ∅ ∅) i) (fun _ : Unit => z)
    let φ : Form (Option Unit) := .mem none (some ())
    ∃ L N, (L ∈ M ∧ L ⊆ prod K P ∧
        (∀ i p q, pair i p ∈ L → relates R q p → pair i q ∈ L) ∧
        ∀ i ∈ K, ∀ q ∈ P, pair i q ∈ L ↔ forces M P R q φ (v i)) ∧
      (N ∈ M ∧ N ⊆ prod K P ∧ (∀ i p q, pair i p ∈ N → relates R q p → pair i q ∈ N) ∧
        ∀ i ∈ K, ∀ q ∈ P, pair i q ∈ N ↔ forces M P R q (.neg φ) (v i)) ∧
      ∀ g, Generic M P R g → ∀ i ∈ K, (i ∈ Tri.read K g L ↔ i ∈ val g z) ∧
        (i ∈ Tri.read K g N ↔ i ∉ val g z) :=
  Swap.tables m o k p n

example (a : Tables M K z L N) (m : ModelsZF M) (o : K.IsOrdinal) (k : K ∈ M) :
    ∀ i p, pair i p ∈ L → pair i p ∉ N :=
  a.disjoint m o k

example (a : Tables M K z L N) (m : ModelsZF M) (k : K ∈ M) :
    ∃ U ∈ M, ∀ i ∈ K, ∀ p ∈ nodes M K, pair i p ∈ U ↔ pair i p ∉ L ∧ pair i p ∉ N :=
  a.undecided m k

example (m : ModelsZF M) (o : K.IsOrdinal) (k : K ∈ M) (a : s ∈ M)
    (b : D ∈ M) (fn : IsFunc K K D) (u : Tables M K z L N) (v : Tables M K y A C)
    (p : pair (pair I X) (pair I Y) ∈ mapTree M K s D L N A C) (r : i ∈ I) (q : pair i j ∈ D) :
    i ∈ Y ↔ (i ∈ X ↔ ¬(i ∉ s ∧
      ((pair j (pair i (X ∩ i)) ∈ L ∧ pair j (pair i (Y ∩ i)) ∈ C) ∨
       (pair j (pair i (X ∩ i)) ∈ N ∧ pair j (pair i (Y ∩ i)) ∈ A)))) :=
  Swap.next_bit m o k a b fn u v p r q

example (m : ModelsZF M) (o : K.IsOrdinal) (k : K ∈ M) (a : ∀ i ∈ I, ∃ j ∈ I, i ∈ j)
    (p : pair (pair I X) (pair I Y) ∈ mapTree M K s D L N A C) :
    ∀ j, j ∈ Y ↔ ∃ i ∈ I, ∃ V, pair (pair i (X ∩ i)) (pair i V) ∈
      mapTree M K s D L N A C ∧ j ∈ V :=
  Swap.at_limit m o k a p

example (m : ModelsZF M) (a : s ∈ M) (b : D ∈ M) (l : L ∈ M)
    (n : N ∈ M) (u : A ∈ M) (v : C ∈ M) (p : pair X Y ∈ mapTree M K s D L N A C) :
    pair Y X ∈ mapTree M K s D A C L N :=
  Swap.backwards m a b l n u v p

example (m : ModelsZF M) (o : K.IsOrdinal) (k : K ∈ M) (p : ∅ ∈ K)
    (lim : ∀ i ∈ K, ∃ j ∈ K, i ∈ j) (hf : F ∈ M) (c : Coordinates K F d)
    (a : z ∈ M) (b : y ∈ M) (s₀ : pair s X ∈ nodes M K) :
    let P := nodes M K
    let R := Tri.order M K
    ∃ ρ, (ρ ∈ M ∧ Permutes P R {pair s X} ρ ∧
      (∀ i x j y, pair (pair i x) (pair j y) ∈ ρ → i = j) ∧
      (∀ j Y, j ⊆ s → pair j Y ∈ P → pair (pair j Y) (pair j Y) ∈ ρ)) ∧
      ∀ g, Generic M P R g → pair s X ∈ g →
        let u := P.sep fun q => ∃ t ∈ g, pair t q ∈ ρ
        Generic M P R u ∧ pair s X ∈ u ∧ extension M u = extension M g ∧
          ∀ i ∈ K, ∃ b ∈ K, ∀ j ∈ K, b ⊆ ev d (pair i j) →
            (ev d (pair i j) ∈ word K u ↔
              (ev d (pair i j) ∈ word K g ↔ (i ∈ val g z ↔ i ∈ val u y))) :=
  Swap.branchswap m o k p lim hf c a b s₀

example (m : ModelsZF B) (c : CardinalIn B κ) (k : Ordinal.omega0 ≤ κ) :
    ∃ F ∈ B, ∃ d ∈ B, Coordinates κ.toZFSet F d ∧
      ∀ M, B ⊆ M → ModelsZF M → ∀ z ∈ M, ∀ y ∈ M, ∀ s X, pair s X ∈ nodes M κ.toZFSet →
        ∃ ρ, TreeAuto M κ.toZFSet s X ρ ∧ ∀ g, TreeGen M κ.toZFSet g → pair s X ∈ g →
          let h := Iteration.push (nodes M κ.toZFSet) ρ g
          TreeGen M κ.toZFSet h ∧ pair s X ∈ h ∧ extension M h = extension M g ∧
            Law κ.toZFSet d z y g h :=
  Swap.ground_grid m c k

example (a : Swaps M K s X d z y ρ) (m : ModelsZF M) (o : K.IsOrdinal) (k : K ∈ M)
    (hd : d ∈ M) (c : Coordinates K F d) (b : z ∈ M) (u : y ∈ M)
    (q : TreeGen M K g) (p : pair s X ∈ g) (w : ModelsZF W) (mw : extension M g ⊆ W) :
    ∀ i ∈ K,
      let t := Iteration.push (nodes M K) ρ g
      let E := K.sep fun j => ¬(ev d (pair i j) ∈ word K t ↔
        (ev d (pair i j) ∈ word K g ↔ (i ∈ val g z ↔ i ∈ val t y)))
      E ∈ W ∧ ∃ b ∈ K, ∃ f ∈ W, IsFunc E b f ∧ Bounds.Injects E b f :=
  a.in_exterior m o k hd c b u q p w mw

example (a : Law κ.toZFSet d z y g h) (w : ModelsZF W) (k : κ.toZFSet ∈ W)
    (r : RegularBound W κ) (hf : F ∈ W) (c : Coordinates κ.toZFSet F d)
    (e : Tails κ.toZFSet U) :
    let J := κ.toZFSet
    ∀ i ∈ J, ∃ S ∈ U, ∀ j ∈ S, ∀ X, pair i X ∈ lines W J F (word J g) →
      ∀ Y, pair i Y ∈ lines W J F (word J h) →
        (j ∈ X ↔ (j ∈ Y ↔ (i ∈ val h y ↔ i ∈ val g z))) :=
  a.signed w k r hf c e

example (a : Law κ.toZFSet d z y g h) (w : ModelsZF W) (k : κ.toZFSet ∈ W)
    (r : RegularBound W κ) (hf : F ∈ W) (c : Coordinates κ.toZFSet F d)
    (b : word κ.toZFSet g ∈ W) (t : word κ.toZFSet h ∈ W) (u : FiniteUltra W κ.toZFSet U)
    (tail : Tails κ.toZFSet U)
    (v : Verdict κ.toZFSet (lines W κ.toZFSet F (word κ.toZFSet h)) U (val h y)) :
    ∀ i ∈ κ.toZFSet, i ∈ val g z ↔ ∃ E ∈ U, pair i E ∈ lines W κ.toZFSet F (word κ.toZFSet g) :=
  a.verdict w k r hf c b t u tail v

end
end UniversalDet.Expanded
