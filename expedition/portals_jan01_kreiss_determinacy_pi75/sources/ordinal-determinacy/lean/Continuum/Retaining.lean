import Continuum.Milestone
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

variable {P S : Z}

def Prepared (P S p i f : Z) :=
  Descends i P S f ∧ ∀ j ∈ i, ∀ B ∈ P, pair j B ∈ f → relates S B p

def Record (P S Y Z' C p T i f B : Z) :=
  relates S B p ∧ BelowList i P S f B ∧ pair i B ∈ T ∧
    ∃ D ∈ Y, pair B D ∈ Z' ∧ ∀ a ∈ C, (a ∈ i ∨ a = i) →
      (∀ j ∈ i, ∀ E ∈ P, ∀ F ∈ Y, pair j E ∈ f → pair E F ∈ Z' → a ∈ F) → a ∈ D

def route (M K P S Y Z' C p T : Z) :=
  filterPairs (prod (histories M K P) P) fun f B =>
    ∃ i ∈ K, IsFunc i P f ∧ (Prepared P S p i f → Record P S Y Z' C p T i f B)

set_option maxHeartbeats 1000000 in
theorem route_mem (o : Base M P S) (h : K ∈ M) (y : Y ∈ M) (v : V ∈ M)
    (c : C ∈ M) (a : p ∈ P) (b : T ∈ M) : route M K P S Y V C p T ∈ M := by
  let k := fun i : Fin 8 => some (some (some i))
  have e : Expressible (fun _ (u : Option (Option (Option (Fin 8))) → Z) =>
      ∃ i ∈ u (k 0), IsFunc i (u (k 1)) (u (some none)) ∧
        (Prepared (u (k 1)) (u (k 2)) (u (k 6)) i (u (some none)) →
          Record (u (k 1)) (u (k 2)) (u (k 3)) (u (k 4)) (u (k 5)) (u (k 6)) (u (k 7))
            i (u (some none)) (u none))) := by
    unfold Prepared Descends Record BelowList relates
    firstOrder
  obtain ⟨φ,t⟩ := e
  have env : InModel M ![K,P,S,Y,V,C,p,T] := by
    intro i; fin_cases i
    · exact h
    · exact o.order.conditions
    · exact o.order.order
    · exact y
    · exact v
    · exact c
    · exact o.point a
    · exact b
  have m := o.model
  have z := m.product (histories_mem m h o.order.conditions) o.order.conditions
  apply m.filter z _ _ env φ
  exact fun _ i _ j _ l => t _ m.trans (fun _ => False) _ (((env.cons (m.trans _ z l)).cons i).cons j)

theorem traverse (m : ModelsZFC M) (o : Base M P S) (h : λ₀ ∈ M) (y : Y ∈ M)
    (v : V ∈ M) (c : C ∈ M) (a : p ∈ P) (b : T ∈ M)
    (next : ∀ i ∈ λ₀, ∀ f ∈ M, IsFunc i P f → Prepared P S p i f →
      ∃ B ∈ P, Record P S Y V C p T i f B) :
    ∃ G ∈ M, IsFunc λ₀ P G ∧ Descends λ₀ P S G ∧
      ∀ i ∈ λ₀, ∀ B, pair i B ∈ G → Record P S Y V C p T i (takeBelow i G) B := by
  have tr := (isOrdinal_toZFSet κ).isTransitive
  have total : Seed.Total M λ₀ P (route M λ₀ P S Y V C p T) := by
    intro i hi f hf fn
    have x := in_histories (tr _ hi) hf fn
    by_cases k : Prepared P S p i f
    · obtain ⟨B,r,g⟩ := next _ hi _ hf fn k
      exact ⟨B,r,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨x,r⟩,i,hi,fn,fun _ => g⟩⟩
    exact ⟨p,a,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨x,a⟩,i,hi,fn,fun j => (k j).elim⟩⟩
  obtain ⟨G,r,fn,step⟩ := history m h _ o.order.conditions _ (route_mem o h y v c a b) total
  have all : ∀ i ∈ λ₀, ∀ B, pair i B ∈ G → Record P S Y V C p T i (takeBelow i G) B := by
    intro i
    induction i using ZFSet.inductionOn with
    | _ i ih =>
      intro hi B z
      obtain ⟨_,j,_,f,l⟩ := pair_filterPairs.mp (step _ hi B z)
      rw [equal_length f (take_function fn (tr _ hi))] at l
      apply l
      constructor
      · intro j hj k hk E _ F hf u w
        exact (ih _ hj (tr _ hi hj) _ (take_pair.mp u).1).2.1 _ hk _ hf
          (take_pair.mpr ⟨(take_pair.mp w).1,hk⟩)
      intro j hj E _ u
      exact (ih _ hj (tr _ hi hj) _ (take_pair.mp u).1).1
  refine ⟨G,r,fn,?_,all⟩
  intro i hi j hj E _ F hf u w
  exact (all _ hi _ u).2.1 _ hj _ hf (take_pair.mpr ⟨w,hj⟩)


end
end CanonicalContinuum.Coding
