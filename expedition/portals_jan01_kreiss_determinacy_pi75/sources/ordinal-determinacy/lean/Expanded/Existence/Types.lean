import Expanded.Existence.Algebra
import Expanded.Existence.Collapse

/-! Independent interface checks for the derived measures, §20.5
and §21.1. The reduction uses full internal powersets. The final
comparison quantifies over actual clubs and internal graphs in W. -/
namespace UniversalDet.Expanded.Existence.Types
noncomputable section
open ZFSet TA Measure Integration
variable {Ω : Cardinal.{0}} {κ : Ord} {W D K I U V A B x y T R S F C : Z}

example (m : ModelsZF W) (e : ExtendibleIn W κ) :
    ∃ U, OrdNormal W κ.toZFSet U :=
  Existence.normal m e

example (m : ModelsZF W) (e : UnboundedExtendibles W) :
    ∀ α : Ord, α.toZFSet ∈ W → ∃ κ > α, ExtendibleIn W κ ∧
      ∃ U, OrdNormal W κ.toZFSet U :=
  Existence.unbounded m e

section
open MitchellChoice.Descent

example (m : ModelsZF W) (hi : I ∈ W) (v : IsMeasure W I V)
    (hf : F ∈ space W I) (h : Works I (powers W I) U V F) :
    ∃ R, RankTest.Reduction W I U V R :=
  RankTest.of_table m hi v hf h

example (m : ModelsZF W) (hi : I ∈ W) (v : IsMeasure W I V)
    (h : RankTest.Reduction W I U V R) :
    ∃ F ∈ space W I, Works I (powers W I) U V F :=
  RankTest.to_table m hi v h

example (m : ModelsZF W) (h : I ∈ W) (o : I.IsOrdinal)
    (u : IsMeasure W I U) (v : OrdNormal W I V) :
    (∃ L G, TA.Rep W I L G ∧ ∀ B f, TA.Rep W I B f →
      (TA.Belongs V f G ↔ ∃ X ∈ U, TA.CutClass V f X)) ↔
    ∃ R ∈ W, IsFunc (powers W I) (powers W I) R ∧
      (∀ A B, pair A B ∈ R → (A ∈ U ↔ B ∈ V)) ∧
      ∀ A B X Y, pair A B ∈ R → pair X Y ∈ R →
        ∀ i ∈ I, A ∩ i = X ∩ i → (i ∈ B ↔ i ∈ Y) :=
  RankTest.criterion m h o u v

example (m : ModelsZF W) (h : I ∈ W) (o : I.IsOrdinal)
    (r : RankTest.Reduction W I U V R) (s : RankTest.Reduction W I V T S) :
    RankTest.Reduction W I U T
      (Iteration.compose (powers W I) (powers W I) (powers W I) R S) :=
  RankTest.Reduction.comp m h o r s

example (m : ModelsZF W) (h : I ∈ W) (o : I.IsOrdinal)
    (u : IsMeasure W I U) (v : OrdNormal W I V) (t : OrdNormal W I T)
    (p : Mitchell W I U V) (q : Mitchell W I V T) : Mitchell W I U T :=
  RankTest.transitive m h o u v t p q
end

section
open UniversalDet.Expanded.Collapse Boundary
variable {f g L : Z}

example (v : OrdNormal W I V) (a b : Unary W) :
    pt v a = pt v b ↔ AE V (fun i => a i = b i) :=
  point_eq v a b

example (v : OrdNormal W I V) (a b : Unary W) :
    below v (pt v a) (pt v b) ↔ AE V (fun i => a i ∈ b i) :=
  point_mem v a b

example (w : ModelsZFC W) (v : OrdNormal W I V) (a b : Unary W)
    (h : ∀ p, below v p (pt v a) → below v p (pt v b)) :
    AE V (fun i => ∀ z ∈ a i, z ∈ b i) :=
  inclusion w v a b h

example (w : ModelsZFC W) (v : OrdNormal W I V) {p q : Point v}
    (h : ∀ r, below v r p ↔ below v r q) : p = q :=
  Collapse.extensional w v h

example (m : ModelsZF W) (v : OrdNormal W I V) (a : Unary W)
    (h : AE V (fun i => a i ∈ i)) : ∃ x ∈ I, AE V (fun i => a i = x) :=
  pressing m v a h

example (v : OrdNormal W I V) {p : Point v} (h : Value v p x) (k : Value v p y) :
    x = y := Collapse.unique v h k

example (w : ModelsZFC W) (v : OrdNormal W I V) {p q : Point v}
    (h : Value v p x) (k : Value v q x) : p = q := Collapse.injective w v h k

example (m : ModelsZF W) (v : OrdNormal W I V) :
    Function.Surjective (Collapse.read m v) :=
  reads m v

example (m : ModelsZF W) (v : OrdNormal W I V) (p : Point v) :
    Acc (below v) p ↔ ∃ x, Value v p x :=
  Collapse.accessible m v p

example (v : OrdNormal W I V) (p : Part v) : Value v p.val (collapse v p) :=
  value_of v p

example (v : OrdNormal W I V) (p : Part v) (h : x ∈ collapse v p) :
    ∃ q : Part v, below v q.val p.val ∧ collapse v q = x :=
  Collapse.transitive v p h

example (v : OrdNormal W I V) (p q : Part v) (h : below v p.val q.val) :
    collapse v p ∈ collapse v q :=
  preserves v p q h

example (v : OrdNormal W I V) :
    WellFounded (fun p q : Part v => below v p.val q.val) :=
  founded v

example (w : ModelsZFC W) (v : OrdNormal W I V) :
    Function.Injective (collapse v) ∧
    ∀ p q : Part v, below v p.val q.val ↔ collapse v p ∈ collapse v q :=
  isomorphism w v

example (m : ModelsZF W) (v : OrdNormal W I V) (h : A ∈ powers W I) (p : Point v) :
    below v p (cut m v h) ↔
      ∃ x, ∃ hx : x ∈ A, p = constant v (m.trans _ (mem_powers.mp h).1 hx) :=
  predecessors m v h p

example (m : ModelsZF W) (o : I.IsOrdinal) (v : OrdNormal W I V) (h : x ∈ I) :
    Value v (constant v (m.trans _ (Boundary.dom v.toIsMeasure) h)) x :=
  constant_value m o v h

example (m : ModelsZF W) (o : I.IsOrdinal) (v : OrdNormal W I V) (h : A ∈ powers W I) :
    Value v (cut m v h) A :=
  cut_value m o v h

example (m : ModelsZF W) (o : I.IsOrdinal) (v : OrdNormal W I V) :
    Value v (identity v) I :=
  identity_value m o v

example (m : ModelsZF W) (v : OrdNormal W I V) (p : Point v) :
    ∃ K f, ∃ r : TA.Rep W I K f, p = point m v r :=
  represented m v p

example (m : ModelsZF W) (v : OrdNormal W I V) (r : TA.Rep W I K f) (s : TA.Rep W I L g) :
    TA.Belongs V f g ↔ below v (point m v r) (point m v s) :=
  belongs m v r s

example (m : ModelsZF W) (v : OrdNormal W I V) (r : TA.Rep W I K f) (h : A ∈ powers W I) :
    TA.CutClass V f A ↔ point m v r = cut m v h :=
  cut_class m v r h

example (m : ModelsZF W) (o : I.IsOrdinal) (u : IsMeasure W I U) (v : OrdNormal W I V)
    (h : Mitchell W I U V) : ∃ p, Value v p U :=
  witness m o u v h

example (w : ModelsZFC W) (o : I.IsOrdinal) (u : IsMeasure W I U) (v : OrdNormal W I V) :
    Mitchell W I U V ↔ ∃ p : Part v, collapse v p = U :=
  Collapse.mitchell_iff w o u v

example (w : ModelsZFC W) (o : I.IsOrdinal) (u : IsMeasure W I U) (v : OrdNormal W I V) :
    (∃ p : Part v, collapse v p = U) ↔ ∃ R, RankTest.Reduction W I U V R :=
  rank_test w o u v
end

open Search.Code Search.Code.Small Forcing Companion Successor

example (r : Joint Ω D K W) (h : A ∈ D) :
    sequences W A = sequences D A :=
  Canonical.streams r h

example (r : Joint Ω D K W) :
    ∀ X ∈ D, CountableIn W X = CountableIn D X ∧
      ∀ S ∈ powers D (CountableIn D X),
        IsPayoff D (CountableIn D X) (unionGame D X S) ∧
        IsPayoff W (CountableIn W X) (unionGame W X S) ∧
        unionGame W X S = unionGame D X S ∧
        (Weak.Can D (CountableIn D X) (unionGame D X S) .first ↔ S ∈ quasi D X) ∧
        (Weak.Can D (CountableIn D X) (unionGame D X S) .second ↔
          CountableIn D X \ S ∈ quasi D X) ∧
        (S ∈ quasi D X ↔ ∃ T, ClosedUnbounded W X T ∧ T ⊆ S) ∧
        (CountableIn D X \ S ∈ quasi D X ↔
          ∃ T, ClosedUnbounded W X T ∧ T ⊆ CountableIn W X \ S) ∧
        (Companion.Wins W (CountableIn W X) (unionGame W X S) .first ↔ OnClub W X S) ∧
        (Companion.Wins W (CountableIn W X) (unionGame W X S) .second ↔
          OnClub W X (CountableIn W X \ S)) :=
  Canonical.shared r

example (r : Joint Ω D K W) (h : I ∈ D) (o : I.IsOrdinal)
    (a : TA.Exterior.Agreement D W I C) :
    ∀ U, U ∈ W ∧ Ultra W I C U →
      Canonical.graph W I C U = minimumGraph D I U ∧
      Canonical.graph W I C U ∈ D ∧ Canonical.graph W I C U ∈ W ∧
      IsFunc (CountableIn W C) I (Canonical.graph W I C U) ∧
      ∀ s ∈ CountableIn W C,
        I.sep (TA.Hits U s) ∈ D ∧ I.sep (TA.Hits U s) ∈ W ∧ I.sep (TA.Hits U s) ∈ U ∧
        (Boundary.ev (Canonical.graph W I C U) s ∈ I ∧
          (∀ X ∈ s, X ∈ U → Boundary.ev (Canonical.graph W I C U) s ∈ X) ∧
          ∀ i ∈ Boundary.ev (Canonical.graph W I C U) s, ¬ (∀ X ∈ s, X ∈ U → i ∈ X)) :=
  Canonical.minima r h o a

example (r : Joint Ω D K W) (h : I ∈ D) (o : I.IsOrdinal)
    (a : TA.Exterior.Agreement D W I C) :
    ∀ U V, U ∈ W ∧ Ultra W I C U → V ∈ W ∧ Ultra W I C V →
      comparisonSet D I U V ∈ powers D (CountableIn D C) ∧
      comparisonSet D I U V = (CountableIn W C).sep
        (fun s => Canonical.minimum W I C U s ∈ Canonical.minimum W I C V s) ∧
      (Ketonen D I U V ↔ comparisonSet D I U V ∈ quasi D C) ∧
      (Ketonen D I U V ↔ ∃ T, ClosedUnbounded W C T ∧
        ∀ s ∈ T, Canonical.minimum W I C U s ∈ Canonical.minimum W I C V s) :=
  Canonical.tests r h o a

example (r : Joint Ω D K W) (δ : Ord) (h : δ.toZFSet ∈ W) :
    let I := δ.toZFSet
    let C := Foundations.Berkeley.sets W I
    C = powers D I ∧ C ∈ D ∧ C ∈ W ∧ CountableIn W C = CountableIn D C ∧
    (∀ U, (U ∈ W ∧ Ultra W I C U) ↔ IsMeasure D I U) ∧
    measures D I ∈ D ∧ measures D I ∈ W ∧
    (∀ U, U ∈ measures D I ↔ U ∈ W ∧ Ultra W I C U) ∧
    Canonical.Minima D W I C ∧ Canonical.Tests D W I C ∧
    WellOrdered (fun U => U ∈ W ∧ Ultra W I C U) (fun U V =>
      ∃ T, ClosedUnbounded W C T ∧ ∀ s ∈ T,
        Canonical.minimum W I C U s ∈ Canonical.minimum W I C V s) ∧
    ∃ R ∈ D, R ∈ W ∧ R ⊆ prod (measures D I) (measures D I) ∧
      (∀ U V, pair V U ∈ R ↔ IsMeasure D I U ∧ IsMeasure D I V ∧ Ketonen D I U V) ∧
      ∀ U V, pair V U ∈ R ↔ (U ∈ W ∧ Ultra W I C U) ∧ (V ∈ W ∧ Ultra W I C V) ∧
        ∃ T, ClosedUnbounded W C T ∧ ∀ s ∈ T,
          Canonical.minimum W I C U s ∈ Canonical.minimum W I C V s :=
  Canonical.wellorder r δ h

example (r : Joint Ω D K W) :
    Canonical.Shared D W ∧ ∀ δ : Ord, δ.toZFSet ∈ W →
      Canonical.Order D W δ.toZFSet (Foundations.Berkeley.sets W δ.toZFSet) :=
  Canonical.on_pair r

example (u : IsMeasure W I U) (v : IsMeasure W I V)
    (ne : U ≠ V) (e : U ∩ powers D I = V ∩ powers D I) :
    ∃ A ∈ powers W I, A ∈ U ∧ A ∉ V ∧ A ∉ D :=
  Canonical.separate u v ne e

example (r : Joint Ω D K W) (u : IsMeasure W κ.toZFSet U)
    (v : IsMeasure W κ.toZFSet V) (ne : U ≠ V)
    (e : U ∩ powers D κ.toZFSet = V ∩ powers D κ.toZFSet) :
    let I := κ.toZFSet
    Foundations.Berkeley.sets W I = powers D I ∧ powers D I ⊆ powers W I ∧
    powers D I ≠ powers W I ∧ ∃ A ∈ powers W I, A ∉ D :=
  Canonical.smaller r u v ne e

example (r : Joint Ω D K W) (s : MitchellChoice.Results D W) :
    (∀ κ : Ord, CardinalIn W κ → Ordinal.omega0 < κ →
      ∀ U, OrdNormal W κ.toZFSet U → Canonical.Smaller D W κ.toZFSet) ∧
    ∀ α : Ord, α.toZFSet ∈ W →
      ∃ κ > α, ExtendibleIn W κ ∧ Canonical.Smaller D W κ.toZFSet :=
  Canonical.gap r s

example (r : Joint Ω D K W) (b : Limit.Basis D) :
    Canonical.Scope D W ∧ Canonical.Gap D W :=
  Canonical.with_gap r b

end
end UniversalDet.Expanded.Existence.Types
