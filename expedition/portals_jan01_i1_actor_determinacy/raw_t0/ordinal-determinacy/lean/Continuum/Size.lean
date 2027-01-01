import Continuum.Profile
namespace CanonicalContinuum.Coding
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Matrix
noncomputable section
variable {M I R K C D B E F G J H U V X A L x y z t u i j a b c : Z}

variable {κ : UniversalDet.Ord} {p q r s T : Z}
local notation "λ₀" => κ.toZFSet
local notation "P₀" => poset M I R λ₀ I
local notation "S₀" => inclusion P₀

local notation "A₀" => prod I λ₀
local notation "L₀" => order I R λ₀
local notation "F₀" => space M A₀

variable {Y Z' : Z} {α β : UniversalDet.Ord}

/-- Strong limit with all powers and enumerations interpreted inside M.
Regularity and uncountability are provided separately by Arena.big. -/
def PowerBound (M : Z) (κ : UniversalDet.Ord) :=
  ∀ α < κ, Short M κ (space M α.toZFSet)

theorem Short.partialImage (w : Short M κ X) (m : ModelsZF M) (a : X ∈ M) (b : Y ∈ M)
    (n : Y.Nonempty) (e : E ∈ M)
    (u : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Y, pair x y ∈ E → pair x z ∈ E → y = z)
    (q : ∀ y ∈ Y, ∃ x ∈ X, pair x y ∈ E) : Short M κ Y := by
  obtain ⟨α,k,F,h,g⟩ := w
  obtain ⟨y₀,yb⟩ := n
  let W := (prod X Y).sep fun t =>
    ∃ x ∈ X, ∃ y ∈ Y, t = pair x y ∧ (pair x y ∈ E ∨ (y = y₀ ∧ ∀ z ∈ Y, pair x z ∉ E))
  have code : Expressible (fun _ (v : Option (Fin 4) → Z) =>
      ∃ x ∈ v (some 0), ∃ y ∈ v (some 1), v none = pair x y ∧
        (pair x y ∈ v (some 2) ∨ (y = v (some 3) ∧ ∀ z ∈ v (some 1), pair x z ∉ v (some 2)))) := by
    firstOrder
  have hw : W ∈ M := code.sep m (m.product a b) ![X,Y,E,y₀] (by
    intro i; fin_cases i; exact a; exact b; exact e; exact m.trans _ b yb)
  have pos (x) (hx : x ∈ X) (y) (hy : y ∈ Y) (v : pair x y ∈ E) : pair x y ∈ W :=
    mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hx,hy⟩,x,hx,y,hy,rfl,.inl v⟩
  have fn : IsFunc X Y W := by
    refine ⟨sep_subset,?_⟩
    intro x hx
    by_cases l : ∃ y ∈ Y, pair x y ∈ E
    · obtain ⟨y,hy,t⟩ := l
      refine ⟨y,pos x hx y hy t,?_⟩
      intro z hz
      obtain ⟨_,_,_,_,c,r,v⟩ := mem_sep.mp hz
      obtain ⟨rfl,rfl⟩ := pair_inj.mp r
      exact v.elim (fun i => u _ hx _ c _ hy i t) (fun i => (i.2 _ hy t).elim)
    refine ⟨y₀,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hx,yb⟩,_,hx,_,yb,rfl,
      .inr ⟨rfl,fun z i j => l ⟨z,i,j⟩⟩⟩,?_⟩
    intro z hz
    obtain ⟨_,_,_,_,c,r,v⟩ := mem_sep.mp hz
    obtain ⟨rfl,rfl⟩ := pair_inj.mp r
    exact v.elim (fun i => (l ⟨_,c,i⟩).elim) And.left
  have dom : α.toZFSet ∈ M := by
    have eq : α.toZFSet = (⋃₀ (⋃₀ F)).sep fun i => ∃ x ∈ X, pair i x ∈ F := by
      ext i
      rw [mem_sep]
      constructor
      · intro hi
        obtain ⟨x,hx,y⟩ := (isFunc_iff.mp g.1).2.2 _ hi
        exact ⟨mem_sUnion_of_mem (show i ∈ ({i} : Z) by simp)
          (mem_sUnion_of_mem (show ({i} : Z) ∈ pair i x by simp [pair]) y),x,hx,y⟩
      rintro ⟨_,_,_,p⟩
      exact (pair_mem_prod.mp (g.1.1 p)).1
    have r : Expressible (fun _ (v : Option (Fin 2) → Z) =>
        ∃ x ∈ v (some 0), pair (v none) x ∈ v (some 1)) := by firstOrder
    rw [eq]
    exact r.sep m (m.union _ (m.union _ h)) ![X,F] (by intro i; fin_cases i; exact a; exact h)
  refine ⟨α,k,_,m.compose_mem dom a b h hw,compose_function g.1 fn,?_⟩
  intro y hy
  obtain ⟨x,hx,v⟩ := q _ hy
  obtain ⟨i,hi,p⟩ := g.2 _ hx
  exact ⟨i,hi,pair_mem_compose.mpr ⟨hi,hy,x,hx,p,pos _ hx _ hy v⟩⟩

theorem Short.sub (w : Short M κ X) (m : ModelsZF M) (a : X ∈ M) (b : Y ∈ M)
    (n : Y.Nonempty) (s : Y ⊆ X) : Short M κ Y := by
  let E := (prod X Y).sep fun z => ∃ y ∈ Y, z = pair y y
  have c : Expressible (fun _ (v : Option (Fin 1) → Z) =>
      ∃ y ∈ v (some 0), v none = pair y y) := by firstOrder
  have e : E ∈ M := c.sep m (m.product a b) (fun _ => Y) (fun _ => b)
  refine w.partialImage m a b n e ?_ (fun y hy =>
    ⟨y,s hy,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨s hy,hy⟩,_,hy,rfl⟩⟩)
  intro x _ y _ z _ p q
  obtain ⟨_,_,l⟩ := (mem_sep.mp p).2
  obtain ⟨_,_,k⟩ := (mem_sep.mp q).2
  exact ((pair_inj.mp l).2.trans (pair_inj.mp l).1.symm).trans
    ((pair_inj.mp k).1.trans (pair_inj.mp k).2.symm)


end
end CanonicalContinuum.Coding
