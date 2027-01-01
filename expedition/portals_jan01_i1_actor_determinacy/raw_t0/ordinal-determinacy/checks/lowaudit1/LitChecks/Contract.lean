import Literature.LowBase

namespace UniversalDet.LitChecks
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D W K I J U V X x F : Z}
variable (m : ModelsZF D) (ad : AD D) (k : OmegaOne D K)
variable (w : ModelsZFC W) (lr : IsLR W D)

example : ∀ D, ModelsZF D → AD D → ∀ K, OmegaOne D K → ∀ x ∈ Cantor D,
    ∃ B ∈ D, Club K B ∧ ∀ a ∈ B, (∀ b ∈ a, ∃ c ∈ a, b ∈ c) ∧
      ∃ y ∈ Cantor D, Computes y x ∧
        ∀ b ∈ K, (b ∈ a ↔ ∃ z ∈ degree D y, Codes D z b) :=
  Literature.sacks

example : ∀ D, ModelsZF D → AD D → ∀ K, OmegaOne D K →
    IsMeasure D K (clubFilter D K) ∧ RegressiveNormal D K (clubFilter D K) :=
  Literature.solovay

section
include m ad k
example (a : x ∈ degrees D) :
    (⋃₀ (im x (readOrd D K))) ∈ K ∧ ¬ (∃ z ∈ x, Codes D z (⋃₀ (im x (readOrd D K)))) ∧
    ∀ i ∈ ⋃₀ (im x (readOrd D K)), ∃ z ∈ x, Codes D z i :=
  Literature.least_uncoded m ad k a

example (a : x ∈ Cantor D) :
    ∃ B ∈ D, Club K B ∧ ∀ i ∈ B, ∃ d ∈ degrees D, x ∈ d ∧ ck D K d = i :=
  Literature.cone_club m ad k a

example : Boundary.push D K (martin D) (fun d => ⋃₀ (im d (readOrd D K))) =
    (powers D K).sep (fun A => ∃ B ∈ D, Club K B ∧ B ⊆ A) :=
  Literature.ck_projection m ad k

example : IsMeasure D K (clubFilter D K) ∧ ¬ Principal D K (clubFilter D K) ∧
    IsMeasure D (degrees D) (martin D) ∧
    Boundary.Projects D K (degrees D) (clubFilter D K) (martin D) (ck D K) ∧
    ¬ (∃ (N : Type 1) (R : N → N → Prop) (r : Raw D K (clubFilter D K))
      (s : Raw D (degrees D) (martin D)) (a : Upper R r) (b : Upper R s),
      ∀ x (h : x ∈ D), a.arrow (Unary.ground h) = b.arrow (Unary.ground h)) ∧
    ¬ ProductTest D K (degrees D) (clubFilter D K) (martin D) := by
  obtain ⟨_,_,u,f,v,p,e,a,_⟩ := Literature.clubexample m ad k
  exact ⟨u,f,v,p,e,a⟩

example : ∃ hp : Fn D (ck D K),
    (∀ a b : Unary D, (Same (clubFilter D K) a b ↔ Same (martin D) (pre a hp) (pre b hp)) ∧
      (Boundary.Belongs (clubFilter D K) a b ↔ Boundary.Belongs (martin D) (pre a hp) (pre b hp))) ∧
    (∀ x (h : x ∈ D), Same (martin D) (pre (Unary.ground h) hp) (Unary.ground h)) ∧
    ¬ InternalFactor K (degrees D) (clubFilter D K) (martin D) hp := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,f⟩ := Literature.clubexample m ad k
  exact f

example :
    let S := K ∪ degrees D
    let A := enlargeTo D S (clubFilter D K)
    let B := enlargeTo D S (martin D)
    ImageOf D (Cantor D) S ∧ S ∈ D ∧ IsMeasure D S A ∧ IsMeasure D S B ∧
      ¬ ProductTest D S S A B ∧ ¬ Boundary.Square D S S A B := by
  obtain ⟨a,h,_⟩ := Literature.joined_club m ad k
  exact ⟨a,h⟩
end

include m ad in
example : ClubPart D := Literature.club m ad

include m ad in
example : ¬ RealUA D ∧ ¬ ArbitraryUA D := (Literature.commonreal m ad).2

include w ad in
example (inner : ModelsZF D ∧ D ⊆ W ∧ (∀ i ∈ W, i.IsOrdinal → i ∈ D) ∧ Cantor W ⊆ D)
    (least : ∀ E, RealInner W E → D ⊆ E) :
    ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D :=
  Literature.relative_negative w ⟨inner,least⟩ ad

include w lr in
example (h : ImageOf D (Cantor D) X) : sequences W X = sequences D X :=
  Literature.Reduction.same_sequences w lr h

include m in
example (t : Theta D K) (u : IsMeasure D I U) (o : I.IsOrdinal) :
    (∃ A ∈ U, ImageOf D (Cantor D) A) ↔
    ∃ b ∈ K, ∃ A ∈ U, A ⊆ I ∧ Emb D A b :=
  Literature.Reduction.carried_iff m t o u

include m in
example (t : Theta D K) (below : ∀ b ∈ K, TA.Square.UAAt D b)
    (h : ∀ I ∈ D, I.IsOrdinal → ∀ U, IsMeasure D I U → ∃ A ∈ U, ImageOf D (Cantor D) A) :
    ∀ I ∈ D, I.IsOrdinal → ∀ U V, IsMeasure D I U → IsMeasure D I V → ProductTest D I I U V :=
  Literature.Reduction.global m t below h

include m ad in
example (h : I ∈ D) (o : I.IsOrdinal) (v : ImageOf D (Cantor D) I) :
    ImageOf D (Cantor D) (powers D I) := Literature.coding m ad h o v

include w lr ad in
example (t : Theta D K) (hi : I ∈ K) (u : IsMeasure D I U) :
    ∀ F ∈ W, (∀ i ∈ omegaZ, ev F i ∈ U) → ∃ x ∈ I, ∀ i ∈ omegaZ, x ∈ ev F i :=
  Literature.Reduction.outer w lr ad t hi u

include w lr ad in
example (t : Theta D K) (hi : I ∈ K) (n : I.Nonempty) :
    ∃ Q, TA.Scale D I Q ∧
      ∀ F ∈ W, (∀ i ∈ omegaZ, ev F i ∈ Q) → ∃ x ∈ traces D I, ∀ i ∈ omegaZ, x ∈ ev F i :=
  Literature.Reduction.scale w lr ad t hi n

include w lr ad in
example (t : Theta D K) (hi : I ∈ K) (n : I.Nonempty) :
    ∃ Q, TA.Scale D I Q ∧ ∃ G ∈ D, ∃ d ∈ D, TA.Index (measures D I) G d ∧
      ∀ {U V i j : Z}, pair U i ∈ d → pair V j ∈ d → (comparisonSet D I U V ∈ Q ↔ i ∈ j) :=
  Literature.Reduction.indices w lr ad t hi n

open Literature.Propagation
variable {N B S F₁ F₂ L P Q X₁ X₂ : Z}

include m in
example (k : K ∈ D) (o : K.IsOrdinal) (b : omegaZ ⊆ K) :
    ∃ f ∈ D, (∀ x ∈ prod K K, ev f x ∈ K) ∧
      ∀ x ∈ prod K K, ∀ y ∈ prod K K, ev f x = ev f y → x = y :=
  pairing m k o b

include m in
example (o : K.IsOrdinal) (n : IsMeasure D K N)
    (f : Family D K K F₁) (g : Family D K K F₂)
    (u : IsMeasure D (prod K K) X₁) (v : IsMeasure D (prod K K) X₂)
    (t : ∀ p, Pred D p → (AE X₁ p ↔ AE N fun i => AE (ev F₁ i) fun x => p (pair i x)))
    (r : ∀ p, Pred D p → (AE X₂ p ↔ AE N fun i => AE (ev F₂ i) fun x => p (pair i x)))
    (c : Coupling D (prod K K) (prod K K) X₁ X₂ Q P) :
    AE X₁ fun z => AE (ev Q z) fun y => Literature.left y = Literature.left z :=
  Literature.Propagation.sync m o n f g u v t r c

example (h : Window D K L N B S) (u : IsMeasure D (prod K K) U)
    (r : ∀ C ∈ U, ∃ a ∈ L, ∃ f ∈ D, pair f a ∈ B ∧ AE N fun i => pair i (ev f i) ∈ C) :
    IsMeasure D L ((powers D L).sep fun A => ∃ C ∈ U,
      ∀ a ∈ L, ∀ f ∈ D, pair f a ∈ B → (a ∈ A ↔ AE N fun i => pair i (ev f i) ∈ C)) :=
  h.down_measure u r

example (h : Window D K L N B S) (ua : TA.Square.UAAt D K)
    (u : IsMeasure D L U) (v : IsMeasure D L V)
    (f : Family D K K F₁) (g : Family D K K F₂)
    (s₁ : AE N fun i => AE (ev F₁ i) fun x => pair i x ∈ S)
    (s₂ : AE N fun i => AE (ev F₂ i) fun x => pair i x ∈ S)
    (a : ∀ A ∈ powers D L, ∀ C ∈ powers D (prod K K),
      (∀ y ∈ L, ∀ f ∈ D, pair f y ∈ B → (y ∈ A ↔ AE N fun i => pair i (ev f i) ∈ C)) →
      (A ∈ U ↔ AE N fun i => AE (ev F₁ i) fun x => pair i x ∈ C))
    (b : ∀ A ∈ powers D L, ∀ C ∈ powers D (prod K K),
      (∀ y ∈ L, ∀ f ∈ D, pair f y ∈ B → (y ∈ A ↔ AE N fun i => pair i (ev f i) ∈ C)) →
      (A ∈ V ↔ AE N fun i => AE (ev F₂ i) fun x => pair i x ∈ C)) :
    ∃ Q P, Family D L L Q ∧ Family D L L P ∧ ∀ E ∈ powers D (prod L L),
      ((AE U fun x => AE (ev Q x) fun y => pair x y ∈ E) ↔
        AE V fun y => AE (ev P y) fun x => pair x y ∈ E) := by
  obtain ⟨Q,P,c⟩ := Literature.Propagation.compare h ua u v ⟨_,f,s₁,a⟩ ⟨_,g,s₂,b⟩
  exact ⟨_,_,c.row,c.col,c.tests⟩

include w lr ad in
example (t : Theta D I) (k : K ∈ I) (n : IsMeasure D K N) :
    ∃ J ∈ D, J.IsOrdinal ∧ ∃ B ∈ D, IsFunc (names D K) J B ∧
      (∀ a ∈ J, ∃ F ∈ names D K, pair F a ∈ B) ∧
      (∀ F ∈ names D K, ∀ G ∈ names D K,
        (ev B F ∈ ev B G ↔ AE N fun i => ev F i ∈ ev G i) ∧
        (ev B F = ev B G ↔ AE N fun i => ev F i = ev G i)) := by
  obtain ⟨J,B,h⟩ := Literature.Propagation.collapse w lr ad t k n
  exact ⟨J,h.height,h.ordinal,B,h.graph,h.fn,h.onto,fun _ a _ b =>
    ⟨h.lt (entry h.fn a) (entry h.fn b),h.same (entry h.fn a) (entry h.fn b)⟩⟩

example (h : OrdinalPower D K N J B)
    (k : omegaZ ∈ K ∧ ∀ i ∈ K, ¬ Emb D K i)
    (l : omegaZ ∈ L ∧ ∀ i ∈ L, ¬ Emb D L i) (a : L ∈ J)
    (c : ∀ A ∈ powers D L, ∃ G ∈ D, IsFunc K (powers D K) G ∧
      ∀ H ∈ names D K, ev B H ∈ L → (ev B H ∈ A ↔ AE N fun i => ev H i ∈ ev G i)) :
    ∀ E ∈ powers D (prod L L), ∃ R ∈ D,
      ∀ x ∈ L, ∀ f ∈ D, pair f x ∈ B → ∀ y ∈ L, ∀ g ∈ D, pair g y ∈ B →
        (pair x y ∈ E ↔ AE N fun i => pair (pair i (ev f i)) (pair i (ev g i)) ∈ R) :=
  h.binary k l a (h.closed c)

example (h : OrdinalPower D K N J B)
    (k : Initial D K) (l : Initial D L) (a : L ∈ J) (c : Includes D K L N B)
    (ua : TA.Square.UAAt D K) (u : IsMeasure D L U) (v : IsMeasure D L V)
    (f : Family D K K F₁) (g : Family D K K F₂)
    (r : ∀ A ∈ U, ∃ G ∈ D, IsFunc K (powers D K) G ∧
      (AE N fun i => ev G i ∈ ev F₁ i) ∧
        ∀ H ∈ names D K, ev B H ∈ A ↔ AE N fun i => ev H i ∈ ev G i)
    (s : ∀ A ∈ V, ∃ G ∈ D, IsFunc K (powers D K) G ∧
      (AE N fun i => ev G i ∈ ev F₂ i) ∧
        ∀ H ∈ names D K, ev B H ∈ A ↔ AE N fun i => ev H i ∈ ev G i) :
    ProductTest D L L U V :=
  Literature.Propagation.propagate h k l a c ua u v ⟨_,f,r⟩ ⟨_,g,s⟩

include w lr ad in
example (t : Theta D I) (b : K ∈ I) (k : Initial D K) (base : TA.Square.UAAt D K)
    (strong : ∀ L ∈ I, K ∈ L → Initial D L → Strength D K L)
    (size : ∀ X ∈ D, X.IsOrdinal → ∀ U, IsMeasure D X U → ∃ A ∈ U, ImageOf D (Cantor D) A) :
    (∀ X ∈ D, X.IsOrdinal → ∀ U V, IsMeasure D X U → IsMeasure D X V → ProductTest D X X U V) ∧
      TA.UA D ∧ OrdinalUA D ∧ ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D :=
  Literature.Propagation.from_inputs w lr ad t b k base strong size

open Literature.Pullback
variable {G H A y : Z} {j : Z → Z}

include m ad in
example (p : P ∈ D) (f : IsFunc (Cantor D) I P) (o : I.IsOrdinal) :
    ∃ Z' ∈ D, IsFunc (Cantor D) (powers D (Cantor D)) Z' ∧
      ∀ A ∈ powers D (Cantor D), ∃ z ∈ Cantor D, ev Z' z ⊆ A ∧
        im A (ev P) = im (ev Z' z) (ev P) :=
  Literature.Sparse.dense m ad p f o

include m ad in
example (i : I ∈ D) (p : P ∈ D) (f : IsFunc (Cantor D) I P) (o : I.IsOrdinal)
    (k : K ∈ D) (a : K.IsOrdinal) (b : A ∈ powers D (Cantor D)) (n : A.Nonempty)
    (g : F ∈ D) (r : IsFunc A K F) :
    ∃ T ∈ D, IsFunc I K T ∧ ∃ z ∈ Cantor D, Literature.Sparse.output D P z ⊆ A ∧
      im A (ev P) = im (Literature.Sparse.output D P z) (ev P) ∧
      ∀ x ∈ Literature.Sparse.output D P z, ev F x = ev T (ev P x) :=
  Literature.Sparse.factor m ad i p f o k a b n g r

include m in
example (u : IsMeasure D I U) (p : P ∈ D) (f : IsFunc (Cantor D) I P)
    (g : MeetsGround D (fun A => A ∈ (powers D (Cantor D)).sep fun X => im X (ev P) ∈ U)
      (fun A B => A ⊆ B) G) :
    ∃ r : Fn D (ev P), (∀ a b : Unary D, (Same U a b ↔ Same G (pre a r) (pre b r)) ∧
      (Boundary.Belongs U a b ↔ Boundary.Belongs G (pre a r) (pre b r))) ∧
      (∀ y (h : y ∈ D), Same G (pre (Unary.ground h) r) (Unary.ground h)) ∧
      ∀ a : Unary D, (AE G fun x => (a x).IsOrdinal) → ∃ b : Unary D,
        (∀ i ∈ I, (b i).IsOrdinal) ∧ Same G a (pre b r) :=
  ordinal_factor m u p f g

example (h : Source D I U P G) : Ultra D (Cantor D) (powers D (Cantor D)) G :=
  h.ultra

include m in
example (l : ∀ X ∈ D, ∃ K ∈ D, K.IsOrdinal ∧ ∃ T ∈ D, ∀ x ∈ X,
    ∃ k ∈ K, ∃ z ∈ Cantor D, ev (ev T k) z = x) : Collect D U P :=
  collection_of_indexed m l

example {α : Type} (h : Source D I U P G) (c : Collect D U P) (e : Uniform D U P)
    (φ : Form α) (v : α → Unary D) :
    Truth D G φ v ↔ ∃ A ∈ G, ∀ x ∈ A, Holds D φ (fun i => v i x) :=
  los h e c φ v

example {α : Type} [Fintype α] (h : Hit D N I U P G j x) (e : Uniform D U P)
    (c : Collect D U P) (φ : Form α) (v : α → Unary D) :
    Truth D G φ v ↔ Holds N φ (fun i => ev (j (graphOn (Cantor D) (v i).val)) x) :=
  h.factor e c φ v

example (h : Hit D N I U P G j x) (e : Uniform D U P) (c : Collect D U P) :
    Hull (N.sep fun z => ∃ a : Unary D, ev (j (graphOn (Cantor D) a.val)) x = z) N :=
  h.hull e c

include w lr ad in
example (t : Theta D K) (i : I ∈ K) (h : Source D I U P G) (a : Unary D)
    (r : AE G fun x => IsMeasure D I (a x)) :
    ∃ Y ∈ D, IsFunc I (measures D I) Y ∧ AE G fun x => a x = ev Y (ev P x) := by
  obtain ⟨_,⟨y,f⟩,l⟩ := descend_measures w lr ad t i h a r
  exact ⟨_,y,f,l⟩

include w in
example (l : IsLR W N) (a : AD N) (t : Theta N K) (b : j I ∈ K)
    (h : Hit D N I U P G j x) (g : Hit D N I V Q H j y)
    (u : Uniform D U P) (c : Collect D U P) (v : Uniform D V Q) (d : Collect D V Q)
    (games : ∀ i ∈ j I, CutTree.Available N i) :
    U = V ∨ (∃ T ∈ D, IsFunc I (measures D I) T ∧ ∀ A ∈ powers D I,
      A ∈ U ↔ test I (measures D I) T A ∈ V) ∨
      (∃ T ∈ D, IsFunc I (measures D I) T ∧ ∀ A ∈ powers D I,
      A ∈ V ↔ test I (measures D I) T A ∈ U) :=
  h.compare g w l a t b u c v d games

include m in
example (o : K.IsOrdinal) (u : IsMeasure D K U) (v : IsMeasure D K V) :
    Ketonen D K V U ↔ ∃ T, (Family D K K T ∧
      ∀ A ∈ powers D K, A ∈ V ↔ AE U fun i => A ∈ ev T i) ∧ AE U fun i => i ∈ ev T i :=
  Literature.ComparisonStep.characterize m o u v

include m in
example (dc : DC D) (o : K.IsOrdinal) (u : IsMeasure D K U) (v : IsMeasure D K V) :
    ∃ F, Literature.ComparisonStep.Represents D K U V F ∧
      ∀ G, Literature.ComparisonStep.Represents D K U V G →
        ¬ AE U fun i => Before D K (quasi D (powers D K)) (ev G i) (ev F i) :=
  Literature.ComparisonStep.minimal m dc o u v

include m in
example (dc : DC D) (k : K ∈ D) (o : K.IsOrdinal) (a : Initial D K)
    (t : ∀ U V, IsMeasure D K U → IsMeasure D K V →
      U = V ∨ Ketonen D K U V ∨ Ketonen D K V U) :
    (∀ U V, IsMeasure D K U → IsMeasure D K V → ProductTest D K K U V) ∧
      TA.Square.UAAt D K :=
  Literature.ComparisonStep.of_total m dc k o a t

include w lr in
example (p : ∀ X ∈ D, ∃ I ∈ D, I.IsOrdinal ∧ ∃ F ∈ D,
    ∀ x ∈ X, ∃ i ∈ I, ∃ y ∈ Cantor D, ev (ev F i) y = x) : DC D :=
  Literature.ComparisonStep.dependent w lr p

include w m in
example (l : IsLR W N) (e : AD N) (t : Theta N K) (b : j I ∈ K)
    (a : Initial N (j I)) (i : I ∈ D) (z : I.Nonempty) (p : Literature.Pullback.Indexed N)
    (games : ∀ i ∈ j I, CutTree.Available N i)
    (g : ∀ U, IsMeasure D I U → ∃ P G x, Hit D N I U P G j x ∧ Uniform D U P) :
    (∀ U V, IsMeasure N (j I) U → IsMeasure N (j I) V → ProductTest N (j I) (j I) U V) ∧
      TA.Square.UAAt N (j I) :=
  Literature.ComparisonStep.base w l e t b a m i z p games g

include w m in
example (l : IsLR W N) (e : AD N) (t : Theta N K) (b : j I ∈ K)
    (a : Initial N (j I)) (i : I ∈ D) (z : I.Nonempty) (p : Literature.Pullback.Indexed N)
    (games : ∀ i ∈ j I, CutTree.Available N i)
    (g : ∀ U, IsMeasure D I U → ∃ P G x, Hit D N I U P G j x ∧ Uniform D U P)
    (strong : ∀ L ∈ K, j I ∈ L → Initial N L → Strength N (j I) L)
    (small : ∀ X ∈ N, X.IsOrdinal → ∀ U, IsMeasure N X U → ∃ A ∈ U, ImageOf N (Cantor N) A) :
    (∀ X ∈ N, X.IsOrdinal → ∀ U V, IsMeasure N X U → IsMeasure N X V → ProductTest N X X U V) ∧
      TA.UA N ∧ OrdinalUA N ∧ ¬ RealUA N ∧ ¬ ArbitraryUA N ∧ MartinPart N :=
  Literature.ComparisonStep.assemble w l e t b a m i z p games g strong small

open Literature.Fusion
variable {T R Y z : Z}

include ad in
example (r : Room D I U P H Y) (dc : DC D) (hh : H ∈ CountableIn D Y)
    (s : Scales D L (pos D U P) T) (t : T ∈ H) (l : L ∈ H) (o : L.IsOrdinal)
    (a : maps D I L ∈ H) (c : Cantor D ∈ H) (e : im (Cantor D) (ev P) = I) :
    ∃ x ∈ Cantor D, ∀ E ∈ H, E ∈ dense D (pos D U P) → ∃ A ∈ H, A ∈ E ∧ x ∈ A :=
  r.point ad dc hh s t l o a c e

example (r : Point D I U P H Y x) (s : Stage D X H) :
    Hull (values D X H x) X :=
  r.elementary s

example (r : Point D I U P H Y x) (l : L ∈ H) (o : L.IsOrdinal)
    (a : maps D I L ∈ H) (c : maps D (Cantor D) L ∈ H) (v : z ∈ values D X H x)
    (b : z ∈ L) : ∃ G ∈ H, IsFunc I L G ∧ pair (ev P x) z ∈ G :=
  r.control l o a c v b

include w lr in
example (p : Point D I U P H Y x) (q : Point D I V Q H Y y)
    (c : Context D I Y H) (s : Narrow.Data D I G F X H)
    (hu : U ∈ H) (hv : V ∈ H) (g : ∀ i ∈ I, CutTree.Available D i) :
    U = V ∨ Ketonen D I U V ∨ Ketonen D I V U :=
  Narrow.compare w lr.1 p q c s hu hv g

include w lr ad in
example (t : Theta D K) (b : I ∈ K) (idx : Literature.Pullback.Indexed D)
    (g : ∀ i ∈ I, CutTree.Available D i)
    (p : ∀ U, IsMeasure D I U → ∃ P ∈ D, IsFunc (Cantor D) I P ∧ im (Cantor D) (ev P) = I ∧
      Uniform D U P ∧ ∃ L ∈ D, L.IsOrdinal ∧ ∃ T ∈ D, Scales D L (pos D U P) T) :
    ∀ U V, IsMeasure D I U → IsMeasure D I V → U = V ∨ Ketonen D I U V ∨ Ketonen D I V U :=
  Narrow.total w lr ad t b idx g p

include m in
example (u : IsMeasure D I U) (l : L ∈ D)
    (r : ∀ A ∈ pos D U P, ∃ B ∈ pos D U P, B ⊆ A ∧
      ∃ f, Fn D f ∧ (∀ x ∈ B, f x ∈ sequences D L) ∧
        ∀ x ∈ Cantor D, ∀ t ∈ sequences D L,
          (∀ n ∈ omegaZ, ∃ y ∈ B, ∀ i ∈ n,
            (i ∈ x ↔ i ∈ y) ∧ ev t i = ev (f y) i) → x ∈ B) :
    Scales D L (pos D U P) (Labels.table D L (pos D U P)) :=
  Labels.scales_of m u l r

include w lr ad in
example (t : Theta D K) (b : I ∈ K) (a : Initial D I) (idx : Literature.Pullback.Indexed D)
    (g : ∀ i ∈ I, CutTree.Available D i)
    (p : P ∈ D) (onto : I ⊆ im (Cantor D) (ev P))
    (d : ∀ U, IsMeasure D I U → Uniform D U P ∧
      ∃ L ∈ D, L.IsOrdinal ∧ Labels.Family D L U P) :
    (∀ U V, IsMeasure D I U → IsMeasure D I V → ProductTest D I I U V) ∧
      TA.Square.UAAt D I :=
  Labels.base w lr ad t b a idx g p onto d

include w lr ad in
example (t : Theta D K) (b : I ∈ K) (a : Initial D I) (idx : Literature.Pullback.Indexed D)
    (g : ∀ i ∈ I, CutTree.Available D i)
    (p : P ∈ D) (onto : I ⊆ im (Cantor D) (ev P))
    (d : ∀ U, IsMeasure D I U → Uniform D U P ∧
      ∃ L ∈ D, L.IsOrdinal ∧ Labels.Family D L U P)
    (strong : ∀ L ∈ K, I ∈ L → Initial D L → Strength D I L)
    (small : ∀ X ∈ D, X.IsOrdinal → ∀ U, IsMeasure D X U → ∃ A ∈ U, ImageOf D (Cantor D) A) :
    (∀ X ∈ D, X.IsOrdinal → ∀ U V, IsMeasure D X U → IsMeasure D X V → ProductTest D X X U V) ∧
    TA.UA D ∧ OrdinalUA D ∧ ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D :=
  Labels.assemble w lr ad t b a idx g p onto d strong small

open Literature.Cuts

include m in
example (h : I ∈ CountableIn D K) : CutTree.Available D I :=
  countable m h

include m ad in
example (i : I ∈ D) (o : I.IsOrdinal) {g : Z → Z} (gf : Fn D g)
    (gt : ∀ x ∈ Cantor D, g x ∈ I)
    (inj : ∀ x ∈ Cantor D, ∀ y ∈ Cantor D, g x = g y → x = y) : False :=
  no_rank m ad i o gf gt inj

include m ad in
example (i : I ∈ D) (o : I.IsOrdinal) : ¬ CutWins D I :=
  losing m ad i o

include m in
example (i : I ∈ D) (p : P ∈ D) (e : powers D I ⊆ im (Cantor D) (ev P))
    (s : ChooseWins D I P) : CutTree.Available D I :=
  choose m i p e s

include m ad in
example (i : I ∈ D) (o : I.IsOrdinal) (p : P ∈ D)
    (e : powers D I ⊆ im (Cantor D) (ev P)) (d : Determined D I P) : CutTree.Available D I :=
  of_determined m ad i o p e d

include m ad in
example (t : Theta D K) (i : I ∈ K) (b : ¬CutTree.Available D I) :
    (∃ P, CodesCuts D I P) ∧ ∀ P, CodesCuts D I P → ¬ Determined D I P :=
  undetermined m ad t i b

include w lr ad in
example (t : Theta D K) (b : I ∈ K) (a : Initial D I) (idx : Literature.Pullback.Indexed D)
    (d : ∀ j ∈ I, j ∉ CountableIn D I → ∃ R, CodesCuts D j R ∧ Determined D j R)
    (p : P ∈ D) (onto : I ⊆ im (Cantor D) (ev P))
    (h : ∀ U, IsMeasure D I U → Uniform D U P ∧
      ∃ L ∈ D, L.IsOrdinal ∧ Labels.Family D L U P) :
    (∀ U V, IsMeasure D I U → IsMeasure D I V → ProductTest D I I U V) ∧
      TA.Square.UAAt D I :=
  Literature.Cuts.base w lr ad t b a idx d p onto h

open Literature.Heights

include m k in
example (a : I ∈ K) (z : Codes D x I) : height D K x = I :=
  exact_code m k a z

include m k in
example (a : x ∈ D) (b : y ∈ D) (lt : height D K x ∈ height D K y) :
    ∃ j, Starts D x y (pool D x y) j :=
  starts m k a b lt

include m k in
example (a : x ∈ D) (b : y ∈ D) (lt : height D K x ∈ height D K y) :
    ∃ t ∈ sequences D K, Valid D K x y t :=
  Literature.Heights.complete m k a b lt

include m k in
example (a : x ∈ D) (b : y ∈ D) (h : T ∈ D) (v : Valid D K x y T) :
    height D K x ∈ height D K y :=
  Literature.Heights.sound m k a b h v

include m in
example (a : x ∈ Cantor D) (b : y ∈ Cantor D) (h : T ∈ sequences D K)
    (l : ∀ n ∈ omegaZ, ∃ c ∈ Cantor D, ∃ d ∈ Cantor D, ∃ u ∈ sequences D K,
      pair c (pair d u) ∈ tree D K ∧ (∀ i ∈ n, i ∈ x ↔ i ∈ c) ∧
        ∀ i ∈ n, (i ∈ y ↔ i ∈ d) ∧ ev T i = ev u i) :
    pair x (pair y T) ∈ tree D K :=
  tree_limit m a b h l

include m k in
example : ∃ P ∈ D, IsFunc (Cantor D) (insert K K) P ∧ K ⊆ im (Cantor D) (ev P) ∧
    ∃ S ∈ D, S ⊆ prod (Cantor D) (prod (Cantor D) (sequences D K)) ∧
    (∀ x ∈ Cantor D, ∀ y ∈ Cantor D, ∀ s ∈ sequences D K,
      (∀ n ∈ omegaZ, ∃ a ∈ Cantor D, ∃ b ∈ Cantor D, ∃ u ∈ sequences D K,
        pair a (pair b u) ∈ S ∧ (∀ i ∈ n, i ∈ x ↔ i ∈ a) ∧
          ∀ i ∈ n, (i ∈ y ↔ i ∈ b) ∧ ev s i = ev u i) →
      pair x (pair y s) ∈ S) ∧
    (∀ x ∈ Cantor D, ∀ y ∈ Cantor D,
      ev P x ∈ ev P y ↔ ∃ t ∈ sequences D K, pair x (pair y t) ∈ S) := by
  obtain ⟨p,f,q,t,s,c,g⟩ := Literature.Heights.presentation m k
  exact ⟨_,p,f,q,_,t,s,c,g⟩

end UniversalDet.LitChecks
