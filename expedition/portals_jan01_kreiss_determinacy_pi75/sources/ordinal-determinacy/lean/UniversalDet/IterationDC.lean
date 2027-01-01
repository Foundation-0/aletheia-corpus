import UniversalDet.IterationDomain
import UniversalDet.TransitiveBound

/-! Full-history dependent choice for an ordinal length. Quantification
over rules, partial histories and successful runs is internal to M. -/
namespace UniversalDet.Iteration
open ZFSet
noncomputable section

variable {M I J X F G R : Z} {τ κ : Ord}

/-- Initial part of a graph, without altering the values. -/
def takeBelow (I F : Z) := filterPairs F fun i _ => i ∈ I

theorem take_mem (m : ModelsZF M) (hi : I ∈ M) (hf : F ∈ M) : takeBelow I F ∈ M :=
  m.filter hf _ (fun _ : Fin 1 => I) (fun _ => hi)
    (.mem (some none) (some (some (some 0)))) (fun _ _ _ _ _ _ => Iff.rfl)

theorem take_pair {i y : Z} : pair i y ∈ takeBelow I F ↔ pair i y ∈ F ∧ i ∈ I :=
  pair_filterPairs

theorem take_function (f : IsFunc J X F) (sub : I ⊆ J) : IsFunc I X (takeBelow I F) := by
  constructor
  · intro z hz
    unfold takeBelow filterPairs at hz
    obtain ⟨h,i,y,rfl,hi⟩ := mem_sep.mp hz
    exact pair_mem_prod.mpr ⟨hi,(pair_mem_prod.mp (f.1 h)).2⟩
  · intro i hi
    obtain ⟨y,hy,h⟩ := f.2 _ (sub hi)
    exact ⟨_,take_pair.mpr ⟨hy,hi⟩,fun t ht => h _ (take_pair.mp ht).1⟩

theorem equal_length (f : IsFunc I X F) (g : IsFunc J X F) : I = J := by
  ext i
  constructor
  · intro hi
    obtain ⟨_,h,_⟩ := f.2 _ hi
    exact (pair_mem_prod.mp (g.1 h)).1
  · intro hi
    obtain ⟨_,h,_⟩ := g.2 _ hi
    exact (pair_mem_prod.mp (f.1 h)).1

def HistoryDC (M : Z) (τ : Ord) : Prop :=
  ∀ X ∈ M, ∀ R ∈ M,
    (∀ i ∈ τ.toZFSet, ∀ f ∈ M, IsFunc i X f → ∃ y ∈ X, pair f y ∈ R) →
    ∃ F ∈ M, IsFunc τ.toZFSet X F ∧
      ∀ i ∈ τ.toZFSet, ∀ y, pair i y ∈ F → pair (takeBelow i F) y ∈ R

/-- Common ambient set for all partial histories. -/
def histories (M I X : Z) := (prod I X).powerset ∩ M

theorem histories_mem (m : ModelsZF M) (hi : I ∈ M) (hx : X ∈ M) :
    histories M I X ∈ M := m.power _ (m.product hi hx)

theorem in_histories (sub : I ⊆ J) (h : F ∈ M) (f : IsFunc I X F) :
    F ∈ histories M J X := by
  refine mem_inter.mpr ⟨mem_powerset.mpr ?_,h⟩
  intro z hz
  obtain ⟨i,hi,x,hx,rfl⟩ := mem_prod.mp (f.1 hz)
  exact pair_mem_prod.mpr ⟨sub hi,hx⟩

def chooseAtLength (M I X R : Z) :=
  filterPairs (prod (histories M I X) X) fun f y => ∃ i ∈ I, IsFunc i X f ∧ pair i y ∈ R

theorem length_rule (m : ModelsZF M) (hi : I ∈ M) (hx : X ∈ M) (hr : R ∈ M) :
    chooseAtLength M I X R ∈ M := by
  let v := ![I,X,R]
  have hv : InModel M v := by
    intro j
    fin_cases j
    · exact hi
    · exact hx
    · exact hr
  let k := fun i : Fin 3 => some (some (some i))
  have h : Expressible (fun _ (r : Option (Option (Option (Fin 3))) → Z) =>
      ∃ i ∈ r (k 0), IsFunc i (r (k 1)) (r (some none)) ∧ pair i (r none) ∈ r (k 2)) := by
    firstOrder
  obtain ⟨φ,hφ⟩ := h
  have bound := m.product (histories_mem m hi hx) hx
  apply m.filter bound _ v hv φ
  intro f hf y hy z hz
  apply hφ M m.trans _ (bindVar y (bindVar f (bindVar z v)))
  rintro (_|_|_|j)
  · exact hy
  · exact hf
  · exact m.trans _ bound hz
  · exact hv j

theorem short_choice (m : ModelsZF M) (hk : κ.toZFSet ∈ M)
    (dc : ∀ τ < κ, HistoryDC M τ) : SmallChoice M κ := by
  intro τ ht B hb R hr sub total
  have hi := m.trans _ hk (Ordinal.toZFSet_mem_toZFSet_iff.mpr ht)
  have tr := (isOrdinal_toZFSet τ).isTransitive
  have good : ∀ i ∈ τ.toZFSet, ∀ f ∈ M, IsFunc i B f →
      ∃ y ∈ B, pair f y ∈ chooseAtLength M τ.toZFSet B R := by
    intro i hi f hf h
    obtain ⟨y,hy⟩ := total _ hi
    have yb := (pair_mem_prod.mp (sub hy)).2
    exact ⟨y,yb,pair_filterPairs.mpr
      ⟨pair_mem_prod.mpr ⟨in_histories (tr _ hi) hf h,yb⟩,i,hi,h,hy⟩⟩
  obtain ⟨F,hF,f,h⟩ := dc τ ht B hb _ (length_rule m hi hb hr) good
  refine ⟨F,hF,f,?_⟩
  intro z hz
  obtain ⟨i,hI,y,_,rfl⟩ := mem_prod.mp (f.1 hz)
  obtain ⟨_,k,_,g,hy⟩ := pair_filterPairs.mp (h _ hI _ hz)
  rwa [equal_length (take_function f (tr _ hI)) g]

end
end UniversalDet.Iteration
