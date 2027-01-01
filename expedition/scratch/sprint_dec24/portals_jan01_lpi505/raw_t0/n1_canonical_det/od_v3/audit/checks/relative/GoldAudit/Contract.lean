import Goldberg.CommonReal

namespace GoldAudit
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open VerificationMaster VerificationMaster.Goldberg SuslinSelect
variable {W D X R A S T K G F H L x y t : Z}
variable (m : ModelsZF D) (dc : DC D) (ad : AD D) (w : ModelsZFC W) (lr : IsLR W D)

include m ad in
example {E : Z → Z → Prop} (h : Pred₂ D E) :
    (∃ F ∈ D, Lip D F ∧ Delayed D F ∧ ∀ y ∈ Cantor D, E (ev F y) y) ∨
    (∃ F ∈ D, Lip D F ∧ ∀ x ∈ Cantor D, ¬ E x (ev F x)) :=
  Goldberg.dichotomy m ad h

include m in
example (a : F ∈ D) (f : ∀ i ∈ omegaZ, Lip D (ev F i) ∧
    (Delayed D (ev F i) ∨ Locked D i (ev F i))) :
    ∃ Q ∈ D, IsFunc omegaZ (Cantor D) Q ∧ ∀ i : ℕ,
      ev Q (natZ i) = ev (ev F (natZ i)) (ev Q (natZ (i+1))) :=
  cascade m a f

include m dc ad in
example (a : A ∈ D) (g : G ∈ D) : NoPath D A (gaps D A G) :=
  against_infinite m dc ad a g

include m dc ad in
example (a : A ∈ D) (g : G ∈ D) (b : Rated D A K G) :
    (im A (gameRank D A G)).IsOrdinal :=
  (game_order m dc ad a g b).ordinal

include m dc ad in
example (a : A ∈ D) (g : G ∈ D) (b : Rated D A K G) (p : x ∈ A) (q : y ∈ A) :
    gameRank D A G x ⊆ gameRank D A G y ↔
      ∃ F ∈ D, Lip D F ∧ ∀ u ∈ Cantor D, pay G y (ev F u) ∉ pay G x u :=
  game_le m dc ad a g b p q

include m dc ad in
example (d : K ∈ D) (k : K.IsOrdinal) (a : A ∈ D) (h : Assign D A K H)
    (s : Dense D S) (b : x ∈ Cantor D) (p : t ∈ D)
    (r : Accumulates A (logBook D A K S H) x t) (q : y ∈ Cantor D) :
    ∃ X Y, Flow D A H x y X Y :=
  witness m dc ad d k a h s b p r q

include m dc ad in
example (c : Closed D K T) : ∃ L U, Closed D L U ∧
    ∀ x ∈ Cantor D, ∀ y ∈ Cantor D,
      (∀ z ∈ Cantor D, ∃ t ∈ sequences D K, pair x (pair z t) ∈ T) ↔
        ∃ v ∈ sequences D L, pair x (pair y v) ∈ U :=
  universal m dc ad (P := fun x z => SuslinSelect.Projection D K T x z)
    ⟨T,c,fun _ _ _ _ => Iff.rfl⟩

include w lr ad in
example {P : Z → Z → Prop} (h : Represented D K P) :
    ∃ L, Represented D L (fun x _ => ∀ y ∈ Cantor D, P x y) :=
  universal_relative w lr ad h

open Literature
variable {I P c : Z}

include m ad in
example (p : P ∈ D) (i : I ∈ D) (o : I.IsOrdinal) (h : Represented D K (Miss D I P)) :
    ∃ c ∈ D, IsFunc (Cantor D) (Cantor D) c ∧
      ∀ x ∈ Cantor D, ¬ ∃ a ∈ I, Walk D P x (natZ 0) (ev c x) a :=
  internal_defeat m ad p i o h

include m dc ad in
example (i : I ∈ D) (p : Cuts.CodesCuts D I P) (q : Defeats D I P c) :
    ∃ R ∈ D, ∃ E ∈ D, Pullback.CutTree.game D I (Cantor D) (powers D I) omegaZ R E :=
  available_of_selector m dc ad i p q

include w lr ad in
example (i : I ∈ D) (o : I.IsOrdinal) (p : P ∈ D)
    (f : IsFunc (Cantor D) (powers D I) P) (b : powers D I ⊆ im (Cantor D) (ev P))
    (h : Represented D K (Miss D I P)) : Pullback.CutTree.Available D I :=
  available_relative w lr ad i o ⟨p,f,b⟩ h

include m dc ad in
example (i : I ∈ D) (o : I.IsOrdinal)
    (p : P ∈ D) (g : IsFunc (Cantor D) I P) (b : I ⊆ im (Cantor D) (ev P))
    (v : ∃ K, Represented D K (fun x y => ev P x ∈ ev P y))
    (r : ∃ L, Represented D L (fun x y => ev P x ∉ ev P y)) :
    Pullback.CutTree.Available D I :=
  cut_ranked m dc ad i o ⟨⟨p,g,b⟩,v,r⟩

include m dc ad in
example (i : I ∈ D) (o : I.IsOrdinal) (p : RankedCover D I P) :
    ∃ Q ∈ D, IsFunc (Cantor D) (powers D I) Q ∧ powers D I ⊆ im (Cantor D) (ev Q) ∧
      (∃ L, Represented D L (fun x y => ev P x ∈ ev Q y)) ∧
      (∃ L, Represented D L (fun x y => ev P x ∉ ev Q y)) := by
  obtain ⟨_,_,_,⟨v,g,b⟩,r⟩ := decodable m dc ad i o p
  exact ⟨_,v,g,b,r⟩

include m dc ad in
example (i : I ∈ D) (o : I.IsOrdinal) (n : I.Nonempty)
    (h : H ∈ D) (s : Hart D I H) (p : RankedCover D I P) :
    ∃ Q ∈ D, IsFunc (Cantor D) H Q ∧ H ⊆ im (Cantor D) (ev Q) ∧
      (∃ L, Represented D L (fun x y => ev Q x ∈ ev Q y)) ∧
      (∃ L, Represented D L (fun x y => ev Q x ∉ ev Q y)) := by
  obtain ⟨Q,⟨b,g,u⟩,r⟩ := successor m dc ad i o n h s p
  exact ⟨_,b,g,u,r⟩

include m dc ad in
example (n : ℕ) : Pullback.CutTree.Available D (Goldberg.aleph D n) :=
  aleph_cut m dc ad n

include w lr ad in
example (n : ℕ) :
    (∀ U V, IsMeasure D (Goldberg.aleph D (n+1)) U → IsMeasure D (Goldberg.aleph D (n+1)) V →
      ProductTest D (Goldberg.aleph D (n+1)) (Goldberg.aleph D (n+1)) U V) ∧
    TA.Square.UAAt D (Goldberg.aleph D (n+1)) :=
  aleph_base w lr ad n

include w lr ad in
example {J U V : Z} (u : IsMeasure D I U) (v : IsMeasure D J V)
    (x : ∃ X ∈ U, Emb D X (omegaLimit D)) (y : ∃ Y ∈ V, Emb D Y (omegaLimit D)) :
    ProductTest D I J U V ∧ Square D I J U V ∧ Boundary.Internal D I J U V :=
  bounded_supports w lr ad u v x y

include w lr ad in
example :
    (⋃₀ (ZFSet.range (Goldberg.aleph D))) ∈ D ∧
    (⋃₀ (ZFSet.range (Goldberg.aleph D))).IsOrdinal ∧
    (∃ H ∈ D, Hart D (⋃₀ (ZFSet.range (Goldberg.aleph D))) H ∧
      (∀ I ∈ H, TA.Square.UAAt D I) ∧
      (∀ I ∈ H, ∀ J ∈ H, ∀ U V, IsMeasure D I U → IsMeasure D J V →
        ProductTest D I J U V ∧ Square D I J U V ∧ Boundary.Internal D I J U V)) ∧
    ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D :=
  finite_segment w lr ad

include w lr ad in
example (t : Theta D T) (b : K ∈ T) (h : CommonBase.First D K) :
    omegaLimit D ⊆ K ∧ ¬ (∃ P, RankedCover D K P) :=
  first_bound w lr ad t b h

include m dc in
example (a : A ∈ D) (o : A.IsOrdinal) (h : omegaZ ⊆ A)
    (f : F ∈ D) (l : ∀ i ∈ omegaZ, ev F i ⊆ A) (q : ∀ x ∈ A, ∃ i ∈ omegaZ, x ∈ ev F i)
    (v : ∀ i ∈ omegaZ, (ev F i).IsOrdinal)
    (b : ∀ i ∈ omegaZ, ∃ P, RankedCover D (ev F i) P) :
    ∃ R, RankedCover D A R :=
  Goldberg.countable_union m dc a o h f l q v b

include w lr ad in
example : ∃ L ∈ D, L.IsOrdinal ∧ omegaZ ∈ L ∧
    (∀ i ∈ L, i.Nonempty → ∃ P, RankedCover D i P) ∧
    (¬∃ P, RankedCover D L P) ∧
    (∀ F ∈ D, (∀ i ∈ omegaZ, ev F i ∈ L) → ∃ b ∈ L, ∀ i ∈ omegaZ, ev F i ⊆ b) ∧
    (∀ T, Theta D T → ∀ K ∈ T, CommonBase.First D K → L ⊆ K) := by
  obtain ⟨L,l,b⟩ := first_unranked w lr ad
  exact ⟨L,l.1,l.2.1,l.2.2.1,l.2.2.2.1,l.2.2.2.2,
    fun _ e => l.uncountable_cofinality lr.1.1 (Sample.dependent w lr) e,b⟩

include w lr ad in
example {J : Z} (i : I.IsOrdinal) (j : J.IsOrdinal)
    (a : Emb D (I.sep (Propagation.Initial D)) omegaZ)
    (b : Emb D (J.sep (Propagation.Initial D)) omegaZ) :
    TA.Square.UAAt D I ∧ TA.Square.UAAt D J ∧ ∀ U V, IsMeasure D I U → IsMeasure D J V →
      ProductTest D I J U V ∧ Square D I J U V ∧ Boundary.Internal D I J U V :=
  countable_indices w lr ad i j a b

include w lr ad in
example : (∃ H ∈ D, H.IsOrdinal ∧ (¬ Emb D (H.sep (Propagation.Initial D)) omegaZ) ∧
    (∀ I ∈ H, Emb D (I.sep (Propagation.Initial D)) omegaZ) ∧
    (∀ I ∈ H, TA.Square.UAAt D I) ∧
    (∀ I ∈ H, ∀ J ∈ H, ∀ U V, IsMeasure D I U → IsMeasure D J V →
      ProductTest D I J U V ∧ Square D I J U V ∧ Boundary.Internal D I J U V)) ∧
    ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D := by
  obtain ⟨⟨H,h,r⟩,b⟩ := countable_segment w lr ad
  exact ⟨⟨_,h.1,h.2.1,h.2.2.1,h.2.2.2,r⟩,b⟩

include w lr ad in
example : ∃ L ∈ D, LimitBase D L ∧ (∀ I ∈ L, Pullback.CutTree.Available D I) ∧
    (∀ I ∈ L, TA.Square.UAAt D I) ∧
    (∀ I ∈ L, ∀ J ∈ L, ∀ U V, IsMeasure D I U → IsMeasure D J V →
      ProductTest D I J U V ∧ Square D I J U V ∧ Boundary.Internal D I J U V) ∧
    (∀ T, Theta D T → (OrdinalUA D ↔ ∀ X ∈ T, L ⊆ X → Propagation.Initial D X → TA.Square.UAAt D X)) ∧
    ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D :=
  residual w lr ad

include m dc ad in
example (l : L ∈ D) (o : L.IsOrdinal) (r : R ∈ D) (c : ClosedEdges D L R) :
    ∃ K ∈ D, K.IsOrdinal ∧ ∃ E ∈ D, (∀ y ∈ survives D L R, ev E y ∈ sequences D K) ∧
      ∀ x ∈ sequences D L, ∀ t ∈ D,
        (∀ n ∈ omegaZ, ∃ y ∈ survives D L R, (∀ i ∈ n, ev x i = ev y i) ∧
          (∀ i ∈ n, ev t i = ev (ev E y) i)) → x ∈ survives D L R :=
  conservation m dc ad l o r c

include w lr ad in
example (l : L ∈ D) (o : L.IsOrdinal) (r : R ∈ D)
    (c : ∀ a ∈ sequences D L, ∀ z ∈ Cantor D, ∀ b ∈ sequences D L,
      (∀ n ∈ omegaZ, ∃ u ∈ sequences D L, ∃ v ∈ Cantor D, ∃ y ∈ sequences D L,
        pair (pair u v) y ∈ R ∧ (∀ i ∈ n, ev a i = ev u i) ∧
          (∀ i ∈ n, i ∈ v ↔ i ∈ z) ∧ (∀ i ∈ n, ev b i = ev y i)) →
        pair (pair a z) b ∈ R)
    {f : Z → Z} (q : Fn D f) (b : ∀ x ∈ Cantor D, f x ∈ sequences D L)
    (p : ∀ x ∈ Cantor D, ∀ n ∈ omegaZ, ∃ l ∈ omegaZ, ∀ y ∈ Cantor D,
      (∀ j ∈ l, j ∈ x ↔ j ∈ y) → ∀ i ∈ n, ev (f x) i = ev (f y) i) :
    ∃ K T, Closed D K T ∧ ∀ x ∈ Cantor D, ∀ y ∈ Cantor D,
      (∃ A ∈ D, A ⊆ sequences D L ∧ f x ∈ A ∧
        ∀ a ∈ A, ∀ z ∈ Cantor D, ∃ u ∈ A, pair (pair a z) u ∈ R) ↔
      ∃ t ∈ sequences D K, pair x (pair y t) ∈ T := by
  obtain ⟨K,T,h,e⟩ := closed_game_relative w lr ad l o r c ⟨q,b,p⟩
  refine ⟨K,T,h,?_⟩
  intro x j y k
  refine Iff.trans ?_ (e _ j _ k)
  exact ⟨fun ⟨A,a,u,v,g⟩ => ⟨_,mem_powers.mpr ⟨a,u⟩,v,g⟩,
    fun ⟨A,a,v,g⟩ => ⟨_,(mem_powers.mp a).1,(mem_powers.mp a).2,v,g⟩⟩

variable {I J B P U V z : Z} {φ : Form (Fin 2)} {dd : Dictionary}

include dc in
example (gr : Growing D J K A) (a : U ∈ A) (b : V ∈ A) :
    ∃ I R S, Assembled D J K A I R ∧ Assembled D J K A I S ∧
      region U ⊆ I ∧ region V ⊆ I ∧
      (∀ x ∈ region U, ∀ y ∈ region U, pair x y ∈ R ↔ pair x y ∈ claims U) ∧
      (∀ x ∈ region V, ∀ y ∈ region V, pair x y ∈ S ↔ pair x y ∈ claims V) :=
  gr.twin dc a b

include m in
example (a : Assembled D J K A I R) (d : Diagrams D A)
    (j : region P ∈ D) (p : P ∈ A) (s : occurs I R P) :
    ∃ F ∈ D, Elementary (fun _ => False) (spaceOf D P) (lengthOf D I R) (ev F) ∧
      ∀ x ∈ region P, ev F (location D P x) = score D I R x :=
  (a.realizes m d).maps m j p s

example (c : CoveredOrigins φ B X z T I H) : Origin φ B X z T I H :=
  c.origin

example (v : CollectionOf φ z dd D A) (a : Assembled D J K A I R)
    (b : Assembled D J K A I S) : R = S := v.unique a b

include dc in
example (gr : Growing D J K A) (v : CollectionOf φ z dd D A)
    (c : ∀ y ∈ Cantor D, ∃ p ∈ A, ∃ x ∈ region p, dd.parameter x = y) :
    ∃ M ∈ D, ∃ T ∈ D, ∃ I ∈ D, ∃ H ∈ D, Origin φ M (Cantor D) z T I H ∧
      (∀ x ∈ M, ∃ u ∈ terrain J A, score D (terrain J A) (dataSet J A) u = x) ∧
      ((Cantor D) ∈ Foundations.Construct.stage (Cantor D) ∅ T.rank ∧
        z ∈ Foundations.Construct.stage (Cantor D) ∅ T.rank ∧
        Holds (Foundations.Construct.stage (Cantor D) ∅ T.rank) φ ![Cantor D,z]) ∧
      ∀ t ∈ T, ¬ ((Cantor D) ∈ Foundations.Construct.stage (Cantor D) ∅ t.rank ∧
        z ∈ Foundations.Construct.stage (Cantor D) ∅ t.rank ∧
        Holds (Foundations.Construct.stage (Cantor D) ∅ t.rank) φ ![Cantor D,z]) :=
  first_witness gr dc v c

include m in
example : x ∈ hereditary D ↔
    ∃ B ∈ D, B.IsTransitive ∧ ImageOf D omegaZ B ∧ x ∈ B :=
  hereditary_image m

include m dc ad in
example (i : I ∈ D) (o : I.IsOrdinal) (r : RankedCover D I P) :
    ∃ F, Accessible D (objects D I) F := present_objects m dc ad i o r

include m dc ad in
example {α : Type} {E : Z → (α → Z) → Prop} (p : Expressible E)
    (v : α → Z → Z) {G : Z → Prop} (a : Positive D G)
    (u : ∀ i, ContinuousAt D G (v i)) :
    DecideOn D G fun x => E (hereditary D) fun i => v i x :=
  hc_project m dc ad p v a u

include m dc ad in
example {E : Z → Prop} (e : Positive D E) :
    ∃ K, Bound D K ∧ ∀ L, Bound D L → K ⊆ L →
      Positive D (fun x => ∃ B ∈ powers D (prod (Cantor D) (sequences D L)),
        (∀ a ∈ B, ∀ z ∈ Cantor D, ∃ b ∈ B, ∃ q ∈ Cantor D,
          E (tape D (left a) z (left b) q) ∧ flags D q (right a) (right b)) ∧
        ∃ a ∈ B, left a = x) := by
  obtain ⟨K,k,g⟩ := mixed_game m dc ad e
  refine ⟨K,k,fun _ l h => (g _ l h).iff ?_⟩
  exact fun _ _ => ⟨fun ⟨B,⟨a,b⟩,c⟩ => ⟨B,a,b,c⟩,fun ⟨B,a,b,c⟩ => ⟨B,⟨a,b⟩,c⟩⟩

include m dc ad in
example {E : Z → (Bool × Bool → Z) → Prop} (p : Expressible E) :
    ∃ K, Bound D K ∧ ∀ L, Bound D L → K ⊆ L →
      Positive D (CanPlay D L fun x => E (hereditary D) (tapeFields D x)) :=
  hc_game m dc ad p

variable {M N O : Z} {key : TruthKey} {f : Z → Z}

example (ps : Passage M N f) (a : X ∈ M) (b : z ∈ M) (t : T ∈ M)
    (i : I ∈ M) (c : H ∈ M) (h : Origin φ N (f X) (f z) (f T) (f I) (f H)) :
    Origin φ M X z T I H := ps.origin_down a b t i c h

include m dc in
example : A ∈ hereditary D ↔ A ∈ CountableIn D (hereditary D) :=
  hc_iff m dc

include m dc in
example (h : FullBook D φ dd key z R M G) (a : A ∈ CountableIn D (Cantor D)) :
    ∃ I H, A ⊆ I ∧ Sampled D dd key z M G I H := h.sample m dc a

include m in
example (h : FullBook D φ dd key z R M G) (t : Theta D T) : M.rank.toZFSet ∈ T :=
  h.rank_small m t

include dc in
example (d : Bound D L) (r : RealCover D (hereditary D) F)
    (u : Theta D T) (s : T ⊆ L) (k : SimpleKeys D key)
    (w : Fn D dd.parameter) (e : ∀ y ∈ Cantor D, ∃ x ∈ Cantor D, dd.parameter x = y)
    (p : Positive D (localTrial D F φ dd key)) :
    (∃ x ∈ Cantor D, arg D x = z ∧ CanPlay D L (localTrial D F φ dd key) x) ↔
      ∃ R M G, FullBook D φ dd key z R M G :=
  ⟨book_of_game d dc r.1 w e k,fun ⟨_,_,_,h⟩ => h.plays d dc r u s p⟩

include m dc ad in
example (r : RealCover D (hereditary D) F) (w : Fn D dd.parameter)
    (u : ∀ y ∈ Cantor D, ∃ x ∈ Cantor D, dd.parameter x = y)
    (k : SimpleKeys D key) (p : Positive D (localTrial D F φ dd key)) :
    Positive D (fun z => ∃ R M G, FullBook D φ dd key z R M G) :=
  book_positive m dc ad r w u k p

include m dc ad in
example {E : Z → Z → Z → Prop} (a : Accessible D (hereditary D) F) (e : LocalRel D E) :
    Both D (trial D E (listing D F) (relationOf D F)) := hc_trial m dc ad a e

include m dc in
example (a : X ∈ hereditary D) (b : F ∈ hereditary D) :
    Foundations.Construct.Test (hereditary D) omegaZ X F B ↔
      Foundations.Construct.Definable X F B := hc_definition m dc a b

example (u : TestDomain U) (a : M ∈ U) :
    CheckOrigin φ U omegaZ ∅ M X z T I H ↔ Origin φ M X z T I H := check_origin_iff u a

include m in
example (o : Origin φ M X z T I H) (a : M ∈ D) (s : X.IsTransitive) (i : x ∈ M) :
    Support.Names.Named M (anchors X z T I H) x := o.all_named m a s i

include m dc ad in
example (o : Origin φ M X z T I H) (a : M ∈ D) (s : X.IsTransitive)
    (r : X ⊆ hereditary D) : ImageOf D (Cantor D) M := o.cover m dc ad a s r

include m dc ad in
example (o : Origin φ M (Cantor D) z T I H) (a : M ∈ D) (t : Theta D K) :
    M.rank.toZFSet ∈ K ∧ T ∈ K :=
  o.small m dc ad a (cantor_transitive m) (fun _ i => real_object m i) t

include m dc ad in
example (t : Theta D K) (b : z ∈ Cantor D) :
    (∃ T ∈ D, T.IsOrdinal ∧ entryAt φ (Cantor D) z (strata (Cantor D) T)) ↔
    ∃ T ∈ K, entryAt φ (Cantor D) z (strata (Cantor D) T) ∧
      ∀ i ∈ T, ¬entryAt φ (Cantor D) z (strata (Cantor D) i) :=
  reflects_first m dc ad t b

include m in
example {n : ℕ} (ψ : Form (Fin n)) {v : Fin n → Z} (a : X ∈ D) (b : InModel X v) :
    (∃ A ∈ D, Proved D D X (natZ (serial ψ Fin.val n)) (natZ n) A ∧ Language.tuple v ∈ A) ↔
      Holds X ψ v := (desk_zf m).interpret m a b ψ

include m dc in
example {n : ℕ} (ψ : Form (Fin n)) {v : Fin n → Z} (a : X ∈ hereditary D) (b : InModel X v) :
    (∃ A ∈ hereditary D, Proved D (hereditary D) X (natZ (serial ψ Fin.val n)) (natZ n) A ∧
      Language.tuple v ∈ A) ↔ Holds X ψ v := (desk_hc m dc).interpret m a b ψ

include m in
example (a : M ∈ D) :
    firstCode D X P z M T I H ↔
      ∃ φ : Form (Fin 2), P = natZ (serial φ Fin.val 2) ∧ Origin φ M X z T I H :=
  firstCode_iff m a

include m dc in
example (o : Origin φ M (Cantor D) z T I H) (a : M ∈ D) (i : x ∈ M) :
    ∃ r ∈ hereditary D, ∀ y, keyed D (Cantor D) r y ↔ y = x := o.full_key m dc a i

include w lr ad in
example : ∃ K, Theta D K ∧ ∃ L ∈ K, L.IsOrdinal ∧
    (∀ x, x ∈ L ↔ ∃ (φ : Form (Fin 2)), ∃ z ∈ Cantor D, ∃ T ∈ D, T.IsOrdinal ∧
      (entryAt φ (Cantor D) z (strata (Cantor D) T) ∧
       ∀ i ∈ T, ¬entryAt φ (Cantor D) z (strata (Cantor D) i)) ∧ (x ∈ T ∨ x = T)) ∧
    ∀ (φ : Form (Fin 2)), ∀ z ∈ Cantor D,
      (∃ T ∈ D, T.IsOrdinal ∧ entryAt φ (Cantor D) z (strata (Cantor D) T)) ↔
      ∃ T ∈ L, entryAt φ (Cantor D) z (strata (Cantor D) T) ∧
        ∀ i ∈ T, ¬entryAt φ (Cantor D) z (strata (Cantor D) i) :=
  common_bound_relative w lr ad

include m in
example (o : Origin φ M (Cantor D) z T I H) (a : M ∈ D) :
    ∃ R G, FullBook D φ (alphabet D) (flagKey D) z R M G := ⟨_,_,o.full_book m a⟩

include m in
example (o : Origin φ M (Cantor D) z T I H) :
    ∀ x ∈ Cantor D, ∀ y ∈ Cantor D, ∀ z ∈ M,
      (columnAt 1 M (stitch D x y) z ↔ z = x) ∧ (columnAt 2 M (stitch D x y) z ↔ z = y) :=
  o.unpack m

include m in
example (a : z ∈ Cantor D) :
    (∃ R M G, FullBook D φ (alphabet D) (flagKey D) z R M G) ↔
      ∃ T ∈ D, T.IsOrdinal ∧ entryAt φ (Cantor D) z (strata (Cantor D) T) := real_book m a

include m dc in
example : LocalRel D (examine D φ) := local_examine m dc φ

include m dc in
example (a : N ∈ D) (b : R ∈ D) (s : roster N ⊆ Cantor D) (e : examine D φ z N R) :
    Account D φ (alphabet D) (flagKey D) z N R :=
  examine_sound m dc a b s e

include m dc ad in
example : Positive D (fun z => ∃ T ∈ D, T.IsOrdinal ∧ entryAt φ (Cantor D) z
    (strata (Cantor D) T)) := success_tree m dc ad

include w lr ad in
example : ∃ K T, Closed D K T ∧ ∀ z ∈ Cantor D, ∀ y ∈ Cantor D,
    (∃ J ∈ D, J.IsOrdinal ∧ Cantor D ∈ strata (Cantor D) J ∧ z ∈ strata (Cantor D) J ∧
       Holds (strata (Cantor D) J) φ ![Cantor D,z]) ↔ ∃ s ∈ sequences D K, SuslinSelect.At T z y s :=
  success_tree_relative w lr ad

include w lr ad in
example {Q : Z → Z → Z → Prop}
    (e : Expressible (fun M (v : Fin 2 → Z) => Q M (v 0) (v 1)))
    (r : ∀ M ∈ D, M.IsTransitive → Cantor D ∈ M → ∀ z ∈ Cantor D,
      Q M (Cantor D) z → Q D (Cantor D) z) :
    Positive D (Q D (Cantor D)) := rising_tree w lr ad e r

example (d : Goldberg.Window D U) (i : X ∈ U) :
    Foundations.Construct.Test U omegaZ X ∅ B ↔ Foundations.Construct.Definable X ∅ B :=
  d.test i

example (d : Goldberg.Window D U) (a : M ∈ U) :
    recognized U omegaZ ∅ (natZ (serial φ Fin.val 2)) M X z T I H ↔ Origin φ M X z T I H :=
  d.recognized_iff a

example (d : Goldberg.Window D U) (o : Origin φ M (Cantor D) z T I H)
    (a : M ∈ U) (b : x ∈ Cantor D) :
    localName U omegaZ ∅ M (Cantor D) z T I H x y ↔
      y = ev (assignment D M (Cantor D) z T I H) x := d.names o a b

include w lr ad in
example (o : Origin φ M (Cantor D) z T I H) (a : M ∈ D) :
    RealCover D I (scores D M z T I H) ∧
    Project D (fun x y => ev (scores D M z T I H) x ∈ ev (scores D M z T I H) y) ∧
    Project D (fun x y => ev (scores D M z T I H) x ∉ ev (scores D M z T I H) y) :=
  o.ranked_scores a w lr ad

include w lr ad in
example (k : Theta D K) : ∀ i ∈ firstSup D K, i.Nonempty → ∃ P, RankedCover D i P :=
  first_ranked w lr ad k

include w lr ad in
example (k : Theta D K) :
    (∀ i ∈ firstSup D K, Pullback.CutTree.Available D i) ∧
    (∀ i ∈ firstSup D K, TA.Square.UAAt D i) ∧
    (∀ i ∈ firstSup D K, ∀ j ∈ firstSup D K, ∀ U V, IsMeasure D i U → IsMeasure D j V →
      ProductTest D i j U V ∧ Square D i j U V ∧ Boundary.Internal D i j U V) ∧
    (OrdinalUA D ↔ ∀ X ∈ K, firstSup D K ⊆ X → Propagation.Initial D X → TA.Square.UAAt D X) :=
  first_segment w lr ad k

include w lr ad in
example {Q : Z → Z → Z → Z → Z → Z → Prop} (k : Theta D K) (e : parameterCode Q)
    (a : I ∈ firstSup D K) (b : z ∈ Cantor D) (q : Q D omegaZ ∅ (Cantor D) I z) :
    ∃ U ∈ D, U.IsTransitive ∧ Cantor D ∈ U ∧ I ∈ U ∧
      (∀ i ∈ U, i.IsOrdinal → i ∈ firstSup D K) ∧ Q U omegaZ ∅ (Cantor D) I z := by
  obtain ⟨U,d,i,h⟩ := parameter_reflection w lr ad k e a b q
  exact ⟨_,d.inside,d.trans,d.seed,i,d.bound,h⟩

include w lr ad in
example (k : Theta D K) :
    omegaZ ∈ firstSup D K ∧ ∀ i ∈ firstSup D K, insert i i ∈ firstSup D K :=
  ⟨omega_before w lr ad k,fun _ => first_step w lr ad k⟩

include w lr ad in
example : ∃ B T, Closed D B T ∧ ∀ x ∈ Cantor D, ∀ y ∈ Cantor D,
    (∃ S i, ticket D x S i ∧ ∀ R j, ticket D y R j → S ∈ R ∨ (S = R ∧ i ∈ j)) ↔
      ∃ q ∈ sequences D B, SuslinSelect.At T x y q := precedes_tree w lr ad

include w lr ad in
example (t : Theta D K) :
    ∃ P ∈ D, ∃ J, J.IsOrdinal ∧ IsFunc (Cantor D) J P ∧
      firstSup D K ⊆ im (Cantor D) (ev P) ∧ StrictSuslin D P :=
  first_presentation w lr ad t

include m ad in
example (a : I ∈ D) (o : I.IsOrdinal) (p : RealCover D I P) :
    actualParts D omegaZ ∅ (Cantor D) I (powers D I) := actualParts_zf m ad a o p

include ad in
example (d : Goldberg.Window D U) (o : I.IsOrdinal) (a : V ∈ U)
    (k : actualParts U omegaZ ∅ (Cantor D) I V) : V = powers D I :=
  d.parts_eq ad o a k

include w lr ad in
example (t : Theta D K) (a : I ∈ firstSup D K) (n : I.Nonempty) (h : Hart D I H) :
    H ∈ firstSup D K := bounded_hart w lr ad t a n h

include w lr ad in
example (t : Theta D K) :
    firstSup D K ∈ K ∧ (omegaZ ∈ firstSup D K ∧ ∀ i ∈ firstSup D K, ¬Emb D (firstSup D K) i) ∧
    (∀ i ∈ firstSup D K, Pullback.CutTree.Available D i) ∧
    CommonBase.Presentation D (firstSup D K) ∧ ComparisonStep.Total D (firstSup D K) ∧
    Exclusion.SmallOrders D (firstSup D K) ∧ (∀ i ∈ firstSup D K, ¬Emb D (firstSup D K) (measures D i)) ∧
    TA.Square.UAAt D (firstSup D K) := first_base w lr ad t

include w lr ad in
example (t : Theta D K) (u : IsMeasure D I U) (v : IsMeasure D J V)
    (a : ∃ X ∈ U, Emb D X (firstSup D K)) (b : ∃ Y ∈ V, Emb D Y (firstSup D K)) :
    ProductTest D I J U V ∧ Square D I J U V ∧ Boundary.Internal D I J U V :=
  first_support w lr ad t u v a b

include w lr ad in
example (t : Theta D K) (a : I ⊆ firstSup D K) (b : J ⊆ firstSup D K)
    (u : IsMeasure D I U) (v : IsMeasure D J V) :
    ProductTest D I J U V ∧ Square D I J U V ∧ Boundary.Internal D I J U V :=
  through_first w lr ad t a b u v

include dc ad in
example (d : Goldberg.Window D U) (o : I.IsOrdinal) (e : V ∈ U) (s : S ∈ U)
    (k : hasData U omegaZ ∅ (Cantor D) I V S T) :
    V = powers D I ∧ S = sequences D (Cantor D) ∧ T = TA.traces D I :=
  d.data dc ad o e s k

include w lr ad in
example (t : Theta D K) : ∀ i ∈ firstSup D K, i.Nonempty →
    ∀ p : (Fin 11 → Z) → Prop, Expressible (fun _ v => p v) →
    (∃ J ∈ D, J.IsOrdinal ∧ CutRanks.checkAt D i p J) →
    ∃ J ∈ firstSup D K, CutRanks.checkAt D i p J := first_reflect w lr ad t

include w lr ad in
example (t : Theta D K) : ∀ i ∈ firstSup D K, ∃ J ∈ D, J ⊆ firstSup D K ∧
    ∃ r ∈ D, TA.Index (measures D i) J r ∧ (∀ j ∈ J, ∃ H ∈ measures D i, ev r H = j) ∧
      ∀ P Q, IsMeasure D i P → IsMeasure D i Q → (Ketonen D i P Q ↔ ev r P ∈ ev r Q) :=
  first_small w lr ad t

include w lr ad in
example (t : Theta D K) (q : Sample.Fits D K (firstSup D K)) :
    (∀ X ∈ D, X.IsOrdinal → ∀ U V, IsMeasure D X U → IsMeasure D X V → ProductTest D X X U V) ∧
      TA.UA D ∧ OrdinalUA D ∧ ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D :=
  from_first_fits w lr ad t q

include m in
example : IsFunc (Cantor D) (Sample.tests D) (queryGraph D) ∧
    ∀ y ∈ Sample.tests D, ∃ z ∈ Cantor D, ev (queryGraph D) z = y :=
  ⟨query_func m,fun _ => query_onto m⟩

include lr in
example (a : x ∈ D) :
    ∃ n : ℕ, ∃ p : Form (Option (Fin n)), ∃ v : Fin n → Z,
      (∀ i, (v i).IsOrdinal ∨ v i ∈ Cantor D) ∧ ∃ T ∈ D, T.IsOrdinal ∧
      InModel (strata (Cantor D) T) v ∧ x ∈ strata (Cantor D) T ∧
      ∀ y ∈ strata (Cantor D) T, Holds (strata (Cantor D) T) p (bindVar y v) ↔ y = x :=
  names_in_level lr a

example {n : ℕ} (p : Form (Option (Fin n))) (b : Fin n → Bool) (u : Fin n → Z)
    (q : Goldberg.Grid D K P) (h : InModel (Cantor D) u) :
    ∃ L ∈ D, ∀ x ∈ D, left x ∈ K → earlyName p b u D K x →
      ∃ i ∈ K, left x ∈ i ∧ ev L i = x := q.listing h p b

include w lr ad in
example (r : Theta D K) (a : x ∈ Sample.tuples D K) :
    ∃ L ∈ D, ∀ d ∈ CountableIn D (Cantor D), ∃ i ∈ firstSup D K,
      ev L i ∈ Sample.tuples D K ∧ left (ev L i) ∈ i ∧
      ∀ z ∈ d, Sample.test (ev L i) (ev (queryGraph D) z) ↔ Sample.test x (ev (queryGraph D) z) :=
  first_lists w lr ad r a

include w lr ad in
example (r : Theta D K) : ∀ x ∈ Sample.tuples D K, ∃ M, IsMeasure D (firstSup D K) M ∧
    ∃ L ∈ D, (AE M fun i => ev L i ∈ Sample.tuples D K ∧ left (ev L i) ∈ i) ∧
      ∀ y ∈ Sample.tests D, AE M fun i => Sample.test (ev L i) y ↔ Sample.test x y :=
  first_fits w lr ad r

example : Boundary.Goldberg420 := Goldberg.goldberg420

example : ∀ W D, ModelsZFC W → IsLR W D → AD D → ∀ I ∈ D, I.IsOrdinal →
    ∀ U V, IsMeasure D I U → IsMeasure D I V → ProductTest D I I U V :=
  Goldberg.goldberg420

example : ModelsZFC W → IsLR W D → AD D → OrdinalUA D := Goldberg.ordinal_ua

example : ModelsZFC W → IsLR W D → AD D → ∀ I ∈ D, I.IsOrdinal →
    ∀ U V, IsMeasure D I U → IsMeasure D I V → Boundary.Square D I I U V :=
  Goldberg.ordinal_ua

example : ModelsZFC W → IsLR W D → AD D → I.IsOrdinal → J.IsOrdinal →
    IsMeasure D I U → IsMeasure D J V →
    ProductTest D I J U V ∧ Boundary.Square D I J U V ∧ Boundary.Internal D I J U V :=
  Goldberg.ordinal_pair

example : ModelsZFC W → IsLR W D → AD D →
    TA.UA D ∧ OrdinalUA D ∧ ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D :=
  Goldberg.relative

include w lr ad in
example :
    (∀ X ∈ D, X.IsOrdinal → ∀ U V, IsMeasure D X U → IsMeasure D X V → ProductTest D X X U V) ∧
      TA.UA D ∧ OrdinalUA D ∧ ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D :=
  Goldberg.all_ordinals w lr ad

include m ad in
example (a : OmegaOne D K) :
    let X := K ∪ degrees D
    let U := enlargeTo D X (clubFilter D K)
    let V := enlargeTo D X (Boundary.martin D)
    X ∈ D ∧ ImageOf D (Cantor D) X ∧ IsMeasure D X U ∧ IsMeasure D X V ∧
      ¬ ProductTest D X X U V ∧ ¬ Boundary.Square D X X U V ∧ ¬ Boundary.Internal D X X U V :=
  Goldberg.single_image m ad a

example : ModelsZFC W → IsLR W D → AD D →
    TA.UA D ∧ OrdinalUA D ∧
      (∀ I J U V, I.IsOrdinal → J.IsOrdinal → IsMeasure D I U → IsMeasure D J V →
        ProductTest D I J U V ∧ Boundary.Square D I J U V ∧ Boundary.Internal D I J U V) ∧
      ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D ∧ ClubPart D ∧
      ∃ K, OmegaOne D K ∧ Boundary.push D K (Boundary.martin D) (ck D K) = clubFilter D K ∧
        Literature.Obstruction D K (clubFilter D K) ∧
        let X := K ∪ degrees D
        let U := enlargeTo D X (clubFilter D K)
        let V := enlargeTo D X (Boundary.martin D)
        X ∈ D ∧ ImageOf D (Cantor D) X ∧ IsMeasure D X U ∧ IsMeasure D X V ∧
          ¬ ProductTest D X X U V ∧ ¬ Boundary.Square D X X U V ∧ ¬ Boundary.Internal D X X U V :=
  Goldberg.commonreal

end
end GoldAudit
