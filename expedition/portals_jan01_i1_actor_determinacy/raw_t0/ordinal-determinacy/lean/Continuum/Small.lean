import Continuum.Size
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

variable {Y : Z} {α β : UniversalDet.Ord}

theorem empty_space (m : ModelsZF M) (X : Z) : (∅ : Z) ∈ space M X :=
  in_space.mpr ⟨fun _ i => (notMem_empty _ i).elim,m.empty⟩

theorem Short.power (w : Short M κ X) (m : ModelsZF M) (k : λ₀ ∈ M)
    (l : PowerBound M κ) (a : X ∈ M) : Short M κ (space M X) := by
  obtain ⟨α,r,F,h,g⟩ := w
  let A := α.toZFSet
  have c : A ∈ M := m.trans _ k (Ordinal.toZFSet_mem_toZFSet_iff.mpr r)
  let V := space M A
  let Y := space M X
  have u : V ∈ M := m.power _ c
  have v : Y ∈ M := m.power _ a
  let E := (prod V Y).sep fun z =>
    ∃ t ∈ V, ∃ y ∈ Y, z = pair t y ∧ ∀ i ∈ A, ∀ x ∈ X, pair i x ∈ F → (i ∈ t ↔ x ∈ y)
  have code : Expressible (fun _ (e : Option (Fin 5) → Z) =>
      ∃ t ∈ e (some 0), ∃ y ∈ e (some 1), e none = pair t y ∧
        ∀ i ∈ e (some 2), ∀ x ∈ e (some 3), pair i x ∈ e (some 4) → (i ∈ t ↔ x ∈ y)) := by
    firstOrder
  have e : E ∈ M := code.sep m (m.product u v) ![V,Y,A,X,F] (by
    intro i; fin_cases i; exact u; exact v; exact c; exact a; exact h)
  refine (l α r).partialImage m u v ⟨_,empty_space m X⟩ e ?_ ?_
  · intro t _ y hy z hz p q
    obtain ⟨_,_,_,_,_,i,b⟩ := mem_sep.mp p
    obtain ⟨_,_,_,_,_,j,d⟩ := mem_sep.mp q
    obtain ⟨rfl,rfl⟩ := pair_inj.mp i
    obtain ⟨rfl,rfl⟩ := pair_inj.mp j
    ext x
    by_cases hx : x ∈ X
    · obtain ⟨i,hi,k⟩ := g.2 _ hx
      exact (b _ hi _ hx k).symm.trans (d _ hi _ hx k)
    exact iff_of_false (fun i => hx ((in_space.mp hy).1 i)) (fun i => hx ((in_space.mp hz).1 i))
  intro y hy
  let t := A.sep fun i => ∃ x ∈ y, pair i x ∈ F
  have p : Expressible (fun _ (e : Option (Fin 2) → Z) =>
      ∃ x ∈ e (some 0), pair (e none) x ∈ e (some 1)) := by firstOrder
  have ht : t ∈ V := in_space.mpr ⟨sep_subset,p.sep m c ![y,F] (by
    intro i; fin_cases i; exact (in_space.mp hy).2; exact h)⟩
  refine ⟨t,ht,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨ht,hy⟩,_,ht,_,hy,rfl,?_⟩⟩
  intro i hi x _ q
  refine ⟨?_,fun z => mem_sep.mpr ⟨hi,x,z,q⟩⟩
  intro z
  obtain ⟨_,_,xy,j⟩ := mem_sep.mp z
  exact (isFunc_unique g.1 j q) ▸ xy

theorem small_ordinal (m : ModelsZF M) (k : λ₀ ∈ M) (a : α < κ) : Short M κ α.toZFSet := by
  have h := m.trans _ k (Ordinal.toZFSet_mem_toZFSet_iff.mpr a)
  let F := (prod α.toZFSet α.toZFSet).sep fun z => ∃ x ∈ α.toZFSet, z = pair x x
  have e : Expressible (fun _ (v : Option (Fin 1) → Z) =>
      ∃ x ∈ v (some 0), v none = pair x x) := by firstOrder
  have f : F ∈ M := e.sep m (m.product h h) (fun _ => α.toZFSet) (fun _ => h)
  have t (x : Z) (hx : x ∈ α.toZFSet) : pair x x ∈ F :=
    mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hx,hx⟩,x,hx,rfl⟩
  refine ⟨α,a,F,f,⟨sep_subset,?_⟩,fun x hx => ⟨x,hx,t x hx⟩⟩
  intro x hx
  refine ⟨x,t x hx,?_⟩
  intro y hy
  obtain ⟨_,_,v⟩ := (mem_sep.mp hy).2
  exact (pair_inj.mp v).2.trans (pair_inj.mp v).1.symm

theorem pair_code (m : ModelsZF M) (a : A ∈ M) (x : i ∈ A) (y : j ∈ A) :
    pair i j ∈ space M (space M A) := by
  have u := m.trans _ a x
  have v := m.trans _ a y
  refine in_space.mpr ⟨?_,m.ordered u v⟩
  intro z hz
  rcases mem_pair.mp hz with rfl|rfl
  · exact in_space.mpr ⟨fun _ i => (mem_singleton.mp i).symm ▸ x,m.sing u⟩
  exact in_space.mpr ⟨fun _ w => (mem_pair.mp w).elim (fun l => l.symm ▸ x)
    (fun l => l.symm ▸ y),m.adjoin u (m.sing v)⟩


end
end CanonicalContinuum.Coding
