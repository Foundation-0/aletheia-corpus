import Continuum.History
namespace CanonicalContinuum.Cone
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix
noncomputable section
variable {M I R X S K J H G F T W B D Y E U A C L V p q r i j k x y z a b : Z}
variable {f : Z → Z}
variable {κ : UniversalDet.Ord}
local notation "K₀" => κ.toZFSet

def Bound (K H y : Z) := ∀ i ∈ K, ∀ x ∈ K, pair i x ∈ H → x ∈ y
def Next (K C H y : Z) := y ∈ C ∧ Bound K H y ∧ ∀ z ∈ C, Bound K H z → z ∉ y
def steps (M K C : Z) := filterPairs (prod (histories M K K) K) (Next K C)

theorem steps_mem (m : ModelsZF M) (a : K ∈ M) (b : C ∈ M) : steps M K C ∈ M := by
  have e : Expressible (fun _ (v : Option (Option (Option (Fin 2))) → Z) =>
      Next (v (some (some (some 0)))) (v (some (some (some 1)))) (v (some none)) (v none)) := by
    unfold Next Bound
    firstOrder
  have t : InModel M ![K,C] := by intro i; fin_cases i; exact a; exact b
  have r := m.product (histories_mem m a a) a
  obtain ⟨φ,h⟩ := e
  apply m.filter r _ _ t φ
  intro x i y j z k
  exact h _ m.trans (fun _ => False) _ (((t.cons (m.trans _ r k)).cons i).cons j)

theorem next_exists (k : Omega.Big M κ) (c : Omega.Club M κ C)
    (hi : i ∈ K₀) (a : H ∈ M) (b : IsFunc i K₀ H) : ∃ y, Next K₀ C H y := by
  obtain ⟨α,w,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
  obtain ⟨β,v,r⟩ := k.reg _ w _ a b
  obtain ⟨γ,_,u,s⟩ := c.unbounded _ v
  have e : Bound K₀ H γ.toZFSet := by
    intro j _ x hx t
    have l := r j (pair_mem_prod.mp (b.1 t)).1 x t
    have z := Ordinal.toZFSet_mem_toZFSet_iff.mpr u
    rcases ((isOrdinal_toZFSet κ).mem hx).mem_trichotomous (isOrdinal_toZFSet β) with g|g|g
    · exact (isOrdinal_toZFSet γ).isTransitive _ z g
    · exact g.symm ▸ z
    exact (mem_irrefl _ (l g)).elim
  obtain ⟨y,⟨d,t⟩,p⟩ := ZFSet.mem_wf.has_min {y : Z | y ∈ C ∧ Bound K₀ H y} ⟨_,s,e⟩
  exact ⟨_,d,t,fun _ l h => p _ ⟨l,h⟩⟩

theorem list_exists (m : ModelsZFC M) (k : Omega.Big M κ) (c : Omega.Club M κ C) :
    ∃ F ∈ M, IsFunc K₀ K₀ F ∧ ∀ i ∈ K₀, ∀ y, pair i y ∈ F → Next K₀ C (takeBelow i F) y := by
  have a := k.card.1
  have w : ∀ i ∈ K₀, ∀ H ∈ M, IsFunc i K₀ H → ∃ y ∈ K₀, pair H y ∈ steps M K₀ C := by
    intro i hi H p q
    obtain ⟨y,h⟩ := next_exists k c hi p q
    have t := c.sub h.1
    have u := in_histories ((isOrdinal_toZFSet κ).isTransitive _ hi) p q
    exact ⟨_,t,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨u,t⟩,h⟩⟩
  obtain ⟨F,h,g,l⟩ := history m a _ a _ (steps_mem m.1 a c.mem) w
  exact ⟨F,h,g,fun _ i _ j => (pair_filterPairs.mp (l _ i _ j)).2⟩

end
end CanonicalContinuum.Cone
