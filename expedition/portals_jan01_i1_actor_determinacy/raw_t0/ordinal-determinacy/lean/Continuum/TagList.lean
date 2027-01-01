import Continuum.Comparison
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

variable {W Y : Z}
local notation "Q₀" => preserving M I R λ₀ C B H
local notation "U₀" => assignments M I H

variable {N : Z}
local notation "g₀" => realized I λ₀ G
local notation "x₀" => readBits λ₀ G T
local notation "z₀" => classes M I λ₀ W g₀

open UniversalDet.Limit.Packing

def RowList (K F Y i f : Z) := IsFunc K F f ∧
  ∀ t ∈ F, pair i t ∈ Y → ∃ j ∈ K, pair j t ∈ f

def combined (K F Y U G : Z) := filterPairs (prod (prod K K) Y) fun x y =>
  ∃ i ∈ K, ∃ j ∈ K, ∃ t ∈ F, ∃ f ∈ U, x = pair i j ∧ y = pair i t ∧
    pair i f ∈ G ∧ pair j t ∈ f

theorem combined_mem (m : ModelsZF M) (h : K ∈ M) (a : F ∈ M) (b : Y ∈ M) (u : U ∈ M)
    (g : G ∈ M) : combined K F Y U G ∈ M := by
  let k := fun i : Fin 4 => some (some (some i))
  have e : Expressible (fun _ (v : Option (Option (Option (Fin 4))) → Z) =>
      ∃ i ∈ v (k 0), ∃ j ∈ v (k 0), ∃ t ∈ v (k 1), ∃ f ∈ v (k 2),
        v (some none) = pair i j ∧ v none = pair i t ∧
          pair i f ∈ v (k 3) ∧ pair j t ∈ f) := by firstOrder
  obtain ⟨φ,w⟩ := e
  have z := m.product (m.product h h) b
  have p : InModel M ![K,F,U,G] := by intro i; fin_cases i; exact h; exact a; exact u; exact g
  apply m.filter z _ _ p φ
  exact fun _ x _ y _ r => w _ m.trans (fun _ => False) _ (((p.cons (m.trans _ z r)).cons x).cons y)

theorem enumerate_rows (m : ModelsZFC M) (k : λ₀ ∈ M) (a : F ∈ M) (b : Y ∈ M)
    (big : Ordinal.omega0 ≤ κ) (s : Y ⊆ prod λ₀ F)
    (l : ∀ i ∈ λ₀, ∃ f ∈ M, RowList λ₀ F Y i f) : Lists M λ₀ Y := by
  let U := space M (prod λ₀ F)
  let D := (prod λ₀ U).sep fun z =>
    ∃ i ∈ λ₀, ∃ f ∈ U, z = pair i f ∧ RowList λ₀ F Y i f
  have u : U ∈ M := m.1.power _ (m.1.product k a)
  have e : Expressible (fun _ (v : Option (Fin 4) → Z) =>
      ∃ i ∈ v (some 0), ∃ f ∈ v (some 1), v none = pair i f ∧
        RowList (v (some 0)) (v (some 2)) (v (some 3)) i f) := by
    unfold RowList
    firstOrder
  have d : D ∈ M := e.sep m.1 (m.1.product k u) ![λ₀,U,F,Y] (by
    intro i; fin_cases i; exact k; exact u; exact a; exact b)
  have co : ∀ i ∈ λ₀, ∃ f ∈ U, pair i f ∈ D := by
    intro i hi
    obtain ⟨f,hf,w⟩ := l _ hi
    have z : f ∈ U := in_space.mpr ⟨w.1.1,hf⟩
    exact ⟨f,z,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hi,z⟩,_,hi,_,z,rfl,w⟩⟩
  obtain ⟨G,g,fn,p⟩ := Omega.select m k u d co
  have read (i f : Z) (w : pair i f ∈ G) : RowList λ₀ F Y i f := by
    obtain ⟨_,_,_,_,_,y,h⟩ := mem_sep.mp (p w)
    obtain ⟨rfl,rfl⟩ := pair_inj.mp y
    exact h
  have square : Lists M λ₀ (prod λ₀ λ₀) := Limit.Packing.square m.1 k big
  refine square.chain ⟨_,combined_mem m.1 k a b u g,?_,?_⟩ m.1 k (m.1.product k k) b
  · intro x y z v w
    obtain ⟨_,_,_,_,_,_,_,_,_,i,rfl,j,r⟩ := pair_filterPairs.mp v
    obtain ⟨_,_,_,_,_,_,_,_,_,i',rfl,j',r'⟩ := pair_filterPairs.mp w
    obtain ⟨rfl,rfl⟩ := pair_inj.mp (i.symm.trans i')
    obtain rfl := isFunc_unique fn j j'
    exact pair_inj.mpr ⟨rfl,isFunc_unique (read _ _ j).1 r r'⟩
  intro y hy
  obtain ⟨i,hi,t,ht,rfl⟩ := mem_prod.mp (s hy)
  obtain ⟨f,hf,q⟩ := (isFunc_iff.mp fn).2.2 i hi
  obtain ⟨j,hj,jt⟩ := (read _ _ q).2 _ ht hy
  have ij := pair_mem_prod.mpr ⟨hi,hj⟩
  exact ⟨_,ij,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨ij,hy⟩,i,hi,j,hj,t,ht,f,hf,rfl,rfl,q,jt⟩⟩

namespace Setting
variable (d : Setting M I R κ)
include d

theorem row_list (h : i ∈ λ₀) : ∃ f ∈ M, RowList λ₀ F₀ (tags M I λ₀) i f := by
  obtain ⟨a,n,_⟩ := d.through_level h
  obtain ⟨α,r,F,k,f⟩ := d.front_size a n
  have l : Lists M α.toZFSet (assignments M I (through i)) :=
    ⟨F,k,(isFunc_iff.mp f.1).2.1,f.2⟩
  obtain ⟨G,m,u,c⟩ := l.adjust (Ordinal.toZFSet_subset_toZFSet_iff.mpr r.le)
    (show assignments M I (through i) ⊆ assignments M I (through i) from fun _ v => v)
  obtain ⟨g,v,t,z⟩ := Columns.total d.base.model d.levels (d.assignments_mem a)
    ⟨_,empty_space d.base.model _⟩ m u c
  exact ⟨_,v,⟨fun _ p => prod_sub (fun _ v => v) (fun _ b => d.assignment a b) (t.1 p),t.2⟩,
    fun _ _ w => z _ ((tags_iff d.ordinal).mp w).2⟩

theorem enumerate_tags : ∃ F ∈ M, Approx.Surjects λ₀ (tags M I λ₀) F := by
  have s : tags M I λ₀ ⊆ prod λ₀ F₀ := sep_subset
  obtain ⟨f,k,u,c⟩ := enumerate_rows d.zfc d.levels d.frame.matrices d.tags_mem
    d.big.uncountable.le s (fun _ h => d.row_list h)
  have i : omegaZ ∈ λ₀ := Ordinal.toZFSet_mem_toZFSet_iff.mpr d.big.uncountable
  have n : (tags M I λ₀).Nonempty := ⟨_,(tags_iff d.ordinal).mpr ⟨i,empty_space d.base.model _⟩⟩
  exact Columns.total d.base.model d.levels d.tags_mem n k u c

end Setting

end
end CanonicalContinuum.Coding
