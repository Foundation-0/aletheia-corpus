import Continuum.Labelling
namespace CanonicalContinuum.Diagram
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f g h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q w l m₁ b₁ p₁ : Z}

theorem read_def (m : ModelsZF M) (n : ModelsZF N) (s : M ⊆ N) (k : Λ ∈ M)
    (f : F ∈ M) (p : Chart M Λ F) (a : OD N (bits M Λ F))
    (h : H ∈ M) (t : H.IsTransitive) (r : ∀ x ∈ H, Reached M Λ F x)
    (b : x ∈ H) : OD N x := by
  obtain ⟨i,l,c⟩ := r x b
  let u := fun j : Fin 4 => some j
  apply od_iff.mpr
  apply Def.by_unique n (s (m.trans _ h b)) (reads_code (u 0) (u 1) (u 2) (u 3) none)
    ![Λ,F,bits M Λ F,i]
  · intro j; fin_cases j
    · exact parameter (s k) (isOrdinal_toZFSet _)
    · exact chart_def n (s k) (s f) (upward m n s k p)
    · exact od_iff.mp a
    exact parameter (s (m.trans _ k l)) ((isOrdinal_toZFSet _).mem l)
  intro y e
  change Reads N Λ F (bits M Λ F) i y ↔ y = x
  constructor
  · rintro ⟨T,_,z,d⟩
    exact (unique m n k p h t r b l c e z d).symm
  rintro rfl
  exact ⟨_,s (labels_mem m k f h),accurate m k p h t r,
    pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨l,b⟩,c⟩⟩

def Many (M N : Z) := ∀ α : UniversalDet.Ord, α.toZFSet ∈ M →
  ∃ κ : UniversalDet.Ord, α ≤ κ ∧ κ.toZFSet ∈ M ∧
    ∃ F ∈ M, Chart M κ.toZFSet F ∧ OD N (bits M κ.toZFSet F)

theorem recover (m : ModelsZF M) (n : ModelsZF N) (s : M ⊆ N) (u : Many M N) :
    HOD M ⊆ HOD N := by
  intro x a
  obtain ⟨l,H,h,b,t,e⟩ := mem_sep.mp a
  obtain ⟨α,i,r⟩ := Long.bound m m.empty h
    (fun _ j => (od_iff.mp (e _ j)).enlarge (fun _ v => Or.inl v))
  obtain ⟨κ,q,k,F,f,p,y⟩ := u α i
  have c : ∀ x ∈ H, Reached M κ.toZFSet F x := fun _ j => r _ j κ.toZFSet k (by simp)
    (fun _ v => Limit.Packing.sub q v) F f (chart_full m k p).1
  exact mem_sep.mpr ⟨s l,H,s h,b,t,fun _ j => read_def m n s k f p y h t c j⟩

def Subsets (M N : Z) := ∀ S, (∀ x ∈ S, x.IsOrdinal) → OD M S → OD N S

theorem many (m : ModelsZF M) (a : Subsets M N) : Many M N := by
  intro α i
  have l := Width.max_mem i m.omega_mem
  obtain ⟨κ,r⟩ := next_exists m l
  obtain ⟨q,u⟩ := max_lt_iff.mp (r.above m l)
  obtain ⟨F,f,p⟩ := chart_exists m (r.initial m l) u.le
  exact ⟨κ,q.le,r.mem,F,f,p,a _ (fun _ v => (isOrdinal_toZFSet _).mem (mem_sep.mp v).1)
    (bits_od m r.mem f p)⟩

theorem hereditary (m : ModelsZF M) (n : ModelsZF N) (s : M ⊆ N) (a : Subsets M N) :
    HOD M ⊆ HOD N := recover m n s (many m a)

end
end CanonicalContinuum.Diagram
