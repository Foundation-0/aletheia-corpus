import V3Reflection.Letters
namespace V3Reflection
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
open CanonicalContinuum CanonicalContinuum.Labels
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "W₀" => omegaZ
local notation "Ω₀" => Ordinal.omega0
local notation "T₀" => Fixed M x

open CanonicalContinuum.Arithmetic

/-- All entries are ω-indexed graphs. No definability of the move set is needed. -/
def Interleaves (Y : Z) := ∀ u ∈ Y, ∀ v ∈ Y, ∃ z ∈ Y, ∀ (n : ℕ) a,
  (pair (natZ n) a ∈ u ↔ pair (natZ (2*n)) a ∈ z) ∧
  (pair (natZ n) a ∈ v ↔ pair (natZ (2*n+1)) a ∈ z)

def Spread (M w R S u v z : Z) :=
  ∀ j ∈ w, ∀ k ∈ w, ∀ a ∈ M,
    (pair j k ∈ R → (pair j a ∈ u ↔ pair k a ∈ z)) ∧
    (pair j k ∈ S → (pair j a ∈ v ↔ pair k a ∈ z))

def Mix (u v z : Z) := ∀ (n : ℕ) a,
  (pair (natZ n) a ∈ u ↔ pair (natZ (2*n)) a ∈ z) ∧
  (pair (natZ n) a ∈ v ↔ pair (natZ (2*n+1)) a ∈ z)

local notation "F₀" => rounds Seat.first
local notation "S₀" => rounds Seat.second

theorem spread (m : ModelsZF M) (i : u ∈ M) (j : v ∈ M) (k : z ∈ M) :
    Spread M W₀ F₀ S₀ u v z ↔ Mix u v z := by
  constructor
  · intro h n a
    by_cases e : a ∈ M
    · exact ⟨(h _ (natZ_in_omega n) _ (natZ_in_omega _) _ e).1
        ((rounds_at .first _ _).mpr rfl),
        (h _ (natZ_in_omega n) _ (natZ_in_omega _) _ e).2
        ((rounds_at .second _ _).mpr rfl)⟩
    have d {X : Z} (b : X ∈ M) (p : Z) : pair p a ∉ X :=
      fun t => e (snd_in m.trans (m.trans _ b t))
    exact ⟨iff_of_false (d i _) (d k _),iff_of_false (d j _) (d k _)⟩
  intro h n b l _ a _
  obtain ⟨n,rfl⟩ := omegaZ_cases b
  constructor
  · intro t
    obtain rfl := (rounds_at _ _ _).mp t
    exact (h _ _).1
  intro t
  obtain rfl := (rounds_at _ _ _).mp t
  exact (h _ _).2

theorem mix_inj (i : IsFunc W₀ K u) (j : IsFunc W₀ K v)
    (p : IsFunc W₀ K x) (q : IsFunc W₀ K y) (b : Mix u v z) (d : Mix x y z) :
    u = x ∧ v = y := by
  have g {A B : Z} (a : IsFunc W₀ K A) (b : IsFunc W₀ K B)
      (e : ∀ n t, pair (natZ n) t ∈ A ↔ pair (natZ n) t ∈ B) : A = B := by
    ext w
    constructor
    · intro k
      obtain ⟨_,l,_,_,rfl⟩ := mem_prod.mp (a.1 k)
      obtain ⟨n,rfl⟩ := omegaZ_cases l
      exact (e _ _).mp k
    intro k
    obtain ⟨_,l,_,_,rfl⟩ := mem_prod.mp (b.1 k)
    obtain ⟨n,rfl⟩ := omegaZ_cases l
    exact (e _ _).mpr k
  exact ⟨g i p (fun n t => (b n t).1.trans (d n t).1.symm),
    g j q (fun n t => (b n t).2.trans (d n t).2.symm)⟩

def indexed (M Y F : Z) := Y.sep fun z =>
  ∃ u ∈ Y, ∃ v ∈ Y, Spread M W₀ F₀ S₀ u v z ∧ ∃ B ∈ M, pair u B ∈ F ∧ v ∈ B

theorem indexed_in (m : ModelsZF M) (a : Y ∈ M) (d : OD M F) : indexed M Y F ∈ family M Y := by
  let P := fun (M : Z) (w : Option (Fin 5) → Z) => w none ∈ w (some 0) ∧
    ∃ u ∈ w (some 0), ∃ v ∈ w (some 0),
      Spread M (w (some 1)) (w (some 2)) (w (some 3)) u v (w none) ∧
      ∃ B ∈ M, pair u B ∈ w (some 4) ∧ v ∈ B
  have c : Expressible P := by unfold P Spread;firstOrder
  refine family_iff.mpr ⟨sep_subset,Def.subsets m (own a) sep_subset c ![Y,W₀,F₀,S₀,F] ?_
    (by intro z _;rw [indexed,mem_sep];rfl)⟩
  intro j;fin_cases j;exact own a;exact omega_def m;exact plain (rounds_od m _)
  exact plain (rounds_od m _);exact plain d

def SectionRule (M w R S Y x A D : Z) :=
  ∀ v ∈ Y, v ∈ D ↔ ∃ z ∈ Y, Spread M w R S x v z ∧ z ∈ A

def sectionGraph (M Y x A : Z) := filterPairs (prod A (space M Y)) (SectionRule M W₀ F₀ S₀ Y x)

theorem sectionGraph_mem (m : ModelsZF M) (b : Y ∈ M) (i : x ∈ Y) (a : A ∈ M) :
    sectionGraph M Y x A ∈ M := by
  let w := fun j : Fin 5 => some (some (some j))
  let P := fun M (v : Forcing.Three (Fin 5) → Z) =>
    SectionRule M (v (w 0)) (v (w 1)) (v (w 2)) (v (w 3)) (v (w 4))
      (v (some none)) (v none)
  have c : Expressible P := by unfold P SectionRule Spread; firstOrder
  have d : InModel M ![W₀,F₀,S₀,Y,x] := by
    intro j;fin_cases j;exact m.omega_mem;exact rounds_mem m _;exact rounds_mem m _
    exact b;exact m.trans _ b i
  unfold sectionGraph
  exact Long.filter_in m (m.product a (m.power _ b)) c d (fun _ _ _ => Iff.rfl)

theorem graph_total (m : ModelsZF M) (b : Y ∈ M) (i : x ∈ Y) (a : A ∈ M) :
    IsFunc A (space M Y) (sectionGraph M Y x A) := by
  refine isFunc_iff.mpr ⟨by unfold sectionGraph filterPairs;exact sep_subset,?_,?_⟩
  · intro B D E d e
    obtain ⟨p,g⟩ := pair_filterPairs.mp d
    obtain ⟨q,f⟩ := pair_filterPairs.mp e
    ext z
    exact ⟨fun j => (f _ ((in_space.mp (pair_mem_prod.mp p).2).1 j)).mpr
      ((g _ ((in_space.mp (pair_mem_prod.mp p).2).1 j)).mp j),
      fun j => (g _ ((in_space.mp (pair_mem_prod.mp q).2).1 j)).mpr
      ((f _ ((in_space.mp (pair_mem_prod.mp q).2).1 j)).mp j)⟩
  intro B h
  let P := fun M (v : Option (Fin 6) → Z) => ∃ z ∈ v (some 0),
    Spread M (v (some 1)) (v (some 2)) (v (some 3)) (v (some 4)) (v none) z ∧ z ∈ v (some 5)
  have c : Expressible P := by unfold P Spread; firstOrder
  let v := ![Y,W₀,F₀,S₀,x,B]
  have d := c.sep m b v (by intro j;fin_cases j;exact b;exact m.omega_mem;exact rounds_mem m _
                            exact rounds_mem m _;exact m.trans _ b i;exact m.trans _ a h)
  have j := in_space.mpr ⟨sep_subset,d⟩
  exact ⟨_,j,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨h,j⟩,fun _ k =>
    mem_sep.trans (and_iff_right k)⟩⟩

theorem arbitrary_sections (m : ModelsZF M) (i : x ∈ M) (y : Y ∈ T₀) (b : x ∈ Y)
    (u : ∀ a ∈ Y, IsFunc W₀ K a) (d : Interleaves Y) :
    sectionGraph T₀ Y x (family M Y) ∈ T₀ ∧
      Approx.Surjects (family M Y) (space T₀ Y) (sectionGraph T₀ Y x (family M Y)) := by
  have t := fixedZF m i
  have h := family_mem m i y
  have q (z) (k : z ∈ Y) := t.trans _ y k
  have e (z) (k : z ∈ Y) := Parameters.sub (q _ k)
  refine ⟨sectionGraph_mem t y b h,graph_total t y b h,?_⟩
  intro D v
  obtain ⟨s,k⟩ := in_space.mp v
  obtain ⟨F,f,r⟩ := od_table m i (Parameters.definable m k)
  have j := indexed_in m (Parameters.sub y) f
  refine ⟨_,j,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨j,v⟩,?_⟩⟩
  intro w l
  constructor
  · intro a
    obtain ⟨z,g,p⟩ := d _ b _ l
    exact ⟨_,g,(spread t (q _ b) (q _ l) (q _ g)).mpr p,mem_sep.mpr ⟨g,_,b,_,l,
      (spread m i (e _ l) (e _ g)).mpr p,_,Parameters.sub k,(r _ (Parameters.sub k)).mpr rfl,a⟩⟩
  rintro ⟨z,g,p,a⟩
  obtain ⟨_,x',l',w',l'',p',D',k',c,r'⟩ := mem_sep.mp a
  obtain ⟨rfl,rfl⟩ := mix_inj (u _ b) (u _ l) (u _ l') (u _ l'')
    ((spread t (q _ b) (q _ l) (q _ g)).mp p) ((spread m (e _ l') (e _ l'') (e _ g)).mp p')
  rwa [← (r _ k').mp c]

theorem arbitrary_counting (m : ModelsZF M) (i : x ∈ M) (y : Y ∈ T₀) (b : x ∈ Y)
    (u : ∀ a ∈ Y, IsFunc W₀ K a) (d : Interleaves Y)
    (ia : α.toZFSet ∈ T₀) (s : EqualSize T₀ α.toZFSet Y) (n : Next T₀ α β)
    (e : Lists T₀ β.toZFSet (family M Y)) :
    EqualSize T₀ β.toZFSet (space T₀ α.toZFSet) := by
  obtain ⟨f,g,h⟩ := arbitrary_sections m i y b u d
  exact V3Main.power_transport (fixedZFC m i) ia n (family_mem m i y) y s e
    ⟨_,f,isFunc_unique g,h⟩

end
end V3Reflection
