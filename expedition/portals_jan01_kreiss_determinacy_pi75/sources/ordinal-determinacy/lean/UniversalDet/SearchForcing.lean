import UniversalDet.SearchImages

/-!
# Exact forcing-comparison interfaces for the moving-letter test

The definitions below use literal filters, finite functions, and a valuation
on all sets of the transitive ground. A non-pair in a name is ignored. The
standard absorption fact and homogeneous forcing truth are separate external
inputs. Neither mentions a payoff, a tower image, or a tree.
-/
namespace UniversalDet.Search.Code
noncomputable section

/-- Recursion on names, and the whole resulting transitive universe.
Total valuation on all ground sets amounts to ignoring ill-formed entries. -/
structure Valuation (M V g : Z) (val : Z → Z) : Prop where
  recurses : ∀ t ∈ M, ∀ z : Z,
    z ∈ val t ↔ ∃ u ∈ M, ∃ p ∈ g, ZFSet.pair u p ∈ t ∧ val u = z
  universe_eq : ∀ z : Z, z ∈ V ↔ ∃ t ∈ M, val t = z

def Dense (P : Z → Prop) (le : Z → Z → Prop) (D : Z) :=
  (∀ q ∈ D, P q) ∧ (∀ q, P q → ∃ p ∈ D, le p q) ∧
    (∀ q ∈ D, ∀ p, P p → le p q → p ∈ D)

structure MeetsGround (M : Z) (P : Z → Prop) (le : Z → Z → Prop) (g : Z) : Prop where
  nonempty : g.Nonempty
  cond : ∀ p ∈ g, P p
  upward : ∀ p ∈ g, ∀ q, P q → le p q → q ∈ g
  directed : ∀ p ∈ g, ∀ q ∈ g, ∃ t ∈ g, le t p ∧ le t q
  meet : ∀ D ∈ M, Dense P le D → ∃ p ∈ g, p ∈ D

/-- Col(ω,<δ) with finite domain in ω×δ and values in the corresponding column. -/
def LevyCondition (δ : Ord) (p : Z) :=
  (∃ l : List Z, ∀ x : Z, x ∈ p ↔ x ∈ l) ∧ UniqueValues p ∧
    ∀ a ∈ p, ∃ n ∈ omegaZ, ∃ β ∈ δ.toZFSet, ∃ y ∈ β, a = ZFSet.pair (ZFSet.pair n β) y

def FullCollapse (M : Z) (δ : Ord) (V : Z) :=
  M ⊆ V ∧ ∃ g : Z, MeetsGround M (LevyCondition δ) (fun p q => q ⊆ p) g ∧
    ∃ val : Z → Z, Valuation M V g val

def relates (R p q : Z) := ZFSet.pair p q ∈ R

structure GroundOrder (M P R : Z) : Prop where
  conditions : P ∈ M
  order : R ∈ M
  domain : R ⊆ ZFSet.prod P P
  refl : ∀ p ∈ P, relates R p p
  trans : ∀ p q t, relates R p q → relates R q t → relates R p t

/-- Standard small-forcing absorption, at an inaccessible δ of the ground.
In particular the family of generic filters here must be internal to the
chosen full collapse extension. Compare Berkeley, proof of 2.10, p. 5. -/
def SmallAbsorption (M : Z) (δ : Ord) : Prop :=
  ∀ P R, GroundOrder M P R → P.rank < δ → R.rank < δ →
    ∀ g, MeetsGround M (fun p => p ∈ P) (relates R) g →
    ∀ V val, Valuation M V g val → ∀ H, FullCollapse M δ H → g ∈ H → FullCollapse V δ H

/-- The value at the top of the collapse forcing for a sentence with two
checked parameters, in any base admitting the indicated full extension. -/
structure LevyTruth (δ : Ord) where
  top : Z → Form (Fin 2) → (Fin 2 → Z) → Prop
  homogeneous : ∀ V H, ModelsZF V → δ.toZFSet ∈ V → FullCollapse V δ H →
    ∀ f v, InModel V v → (top V f v ↔ Holds H f v)

variable {M : Z} {c : Parameters} {w : Ground M c} {δ : Ord}

/-- The ground order and dense subsets named by the table codes. The
incidence relation is literal membership for the relevant codes. -/
structure SmallOrder (w : Ground M c) (δ : Ord) (r : El (c 0)) where
  P : Z
  R : Z
  poset : GroundOrder M P R
  smallP : P.rank < δ
  smallR : R.rank < δ
  subset : P ⊆ c 0
  cond : ∀ p, (tbl w).condition r p ↔ p.val ∈ P
  below : ∀ p q, (tbl w).below r p q ↔ relates R p.val q.val
  code : ∀ D ∈ M, Dense (fun p => p ∈ P) (relates R) D →
    ∃ h : D ∈ c 0, (tbl w).denseOpen r ⟨D,h⟩
  hits : ∀ D p, (tbl w).hits D p → p.val ∈ D.val

theorem SmallOrder.generic {r : El (c 0)} (d : SmallOrder w δ r)
    {g : Set (El (c 0))} (G : Generic (tbl w) r g) :
    MeetsGround M (fun p => p ∈ d.P) (relates d.R) (filterZ g) := by
  have dec {p : Z} (hp : p ∈ filterZ g) : ∃ x ∈ g, x.val = p := by
    obtain ⟨_,h,hm⟩ := ZFSet.mem_sep.mp hp
    exact ⟨⟨p,h⟩,hm,rfl⟩
  have enc (p) (hp : p ∈ g) : p.val ∈ filterZ g := (filterZ_mem g p.property).mpr hp
  constructor
  · obtain ⟨p,hp⟩ := G.nonempty
    exact ⟨_,enc p hp⟩
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := dec hp
    exact (d.cond x).mp (G.cond _ hx)
  · intro p hp q hq h
    obtain ⟨x,hx,rfl⟩ := dec hp
    let y : El (c 0) := ⟨q,d.subset hq⟩
    exact enc y (G.upward x hx y ((d.cond y).mpr hq) ((d.below x y).mpr h))
  · intro p hp q hq
    obtain ⟨x,hx,rfl⟩ := dec hp
    obtain ⟨y,hy,rfl⟩ := dec hq
    obtain ⟨t,ht,h1,h2⟩ := G.directed x hx y hy
    exact ⟨_,enc t ht,(d.below t x).mp h1,(d.below t y).mp h2⟩
  · intro D hD h
    obtain ⟨hd,hcode⟩ := d.code D hD h
    obtain ⟨p,hp,hmem⟩ := G.meet _ hcode
    exact ⟨_,enc p hp,d.hits ⟨D,hd⟩ p hmem⟩

/-- Actual generic evaluation of a small name. -/
structure Eval (w : Ground M c) (r : El (c 0)) (g : Set (El (c 0))) where
  extension : Z
  model : ModelsZF extension
  base : M ⊆ extension
  val : Z → Z
  relation : Valuation M extension (filterZ g) val

/-- The code table uses names forced to be plays. A partial name can be
completed off its cone before it is entered into the table. -/
structure NameData (w : Ground M c) (δ : Ord) where
  order : ∀ r t, (tbl w).valid r t → SmallOrder w δ r
  evaluate : ∀ r (g : Set (El (c 0))), Generic (tbl w) r g → Eval w r g
  plays : ∀ r t, (tbl w).valid r t → ∀ g (G : Generic (tbl w) r g),
    ∃ x : Play (El (c 1)), (evaluate r g G).val t.val = playZ x
  read : ∀ r t, (tbl w).valid r t → ∀ g (G : Generic (tbl w) r g),
    ∀ p ∈ g, ∀ n y, (tbl w).reads r t p n y →
      ZFSet.pair (natZ n) y.val ∈ (evaluate r g G).val t.val

theorem NameData.input_in_extension (d : NameData w δ)
    {r : El (c 0)} {g : Set (El (c 0))} (G : Generic (tbl w) r g)
    {x : Play (El (c 1))} (hx : ∃ t, (tbl w).valid r t ∧ ∀ n,
      ∃ q ∈ g, (tbl w).reads r t q n (x n)) :
    playZ x ∈ (d.evaluate r g G).extension := by
  obtain ⟨t,ht,hh⟩ := hx
  obtain ⟨y,hy⟩ := d.plays r t ht g G
  have eq : y = x := by
    funext n
    obtain ⟨p,hp,hn⟩ := hh n
    have read := d.read r t ht g G p hp n (x n) hn
    rw [hy] at read
    exact Subtype.ext ((at_nat y n).mp read)
  rw [←eq,←hy]
  exact ((d.evaluate r g G).relation.universe_eq _).mpr
    ⟨_,w.model.trans _ (w.inside 0) t.property,rfl⟩

end
end UniversalDet.Search.Code
