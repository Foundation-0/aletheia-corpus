import Continuum.TwoLevels
import Foundations.UnionZF
namespace CanonicalContinuum.Long
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Referee
noncomputable section
variable {M N V D K B X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ρ μ : UniversalDet.Ord} {ι : Type}
local notation "Λ" => κ.toZFSet
local notation "Κ" => ρ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0

def lists (V I X : Z) := (space V (prod I X)).sep (IsFunc I X)

theorem lists_iff : F ∈ lists V I X ↔ F ∈ V ∧ IsFunc I X F := by
  rw [lists,mem_sep,in_space]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.1,h.1⟩,h.2⟩⟩

theorem lists_mem (m : ModelsZF V) (l : I ∈ V) (x : X ∈ V) : lists V I X ∈ V := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    IsFunc (v (some 0)) (v (some 1)) (v none)) := by firstOrder
  exact e.sep m (m.power _ (m.product l x)) ![I,X] (by intro i; fin_cases i; exact l; exact x)

def base (X Y : Z) :=
  insert X (insert Y (X ∪ (Y ∪ (⋃₀ Y ∪ (⋃₀ ⋃₀ Y ∪ ⋃₀ ⋃₀ ⋃₀ Y)))))

theorem base_mem (m : ModelsZF V) (v : X ∈ V) (w : Y ∈ V) : base X Y ∈ V :=
  m.adjoin v (m.adjoin w (m.un v (m.un w (m.un (m.union _ w)
    (m.un (m.union _ (m.union _ w)) (m.union _ (m.union _ (m.union _ w))))))))

theorem in_base : x ∈ base X Y ↔ x = X ∨ x = Y ∨ x ∈ X ∨ x ∈ Y ∨
    (∃ f ∈ Y, x ∈ f) ∨ (∃ f ∈ Y, ∃ p ∈ f, x ∈ p) ∨ (∃ f ∈ Y, ∃ p ∈ f, ∃ q ∈ p, x ∈ q) := by
  simp only [base,mem_insert_iff,mem_union,mem_sUnion]
  apply or_congr_right
  apply or_congr_right
  apply or_congr_right
  apply or_congr_right
  apply or_congr_right
  constructor
  · rintro (⟨p,⟨f,h,k⟩,t⟩|⟨q,⟨p,⟨f,h,k⟩,s⟩,t⟩)
    · exact .inl ⟨f,h,p,k,t⟩
    exact .inr ⟨f,h,p,k,q,s,t⟩
  rintro (⟨f,h,p,k,t⟩|⟨f,h,p,k,q,s,t⟩)
  · exact .inl ⟨p,⟨f,h,k⟩,t⟩
  exact .inr ⟨q,⟨p,⟨f,h,k⟩,s⟩,t⟩

theorem least (u : B.IsTransitive) (v : X ∈ B) (w : Y ∈ B) : base X Y ⊆ B := by
  intro x k
  rcases in_base.mp k with rfl|rfl|a|a|⟨_,a,b⟩|⟨_,a,_,b,c⟩|⟨_,a,_,b,_,c,d⟩
  · exact v
  · exact w
  · exact u _ v a
  · exact u _ w a
  · exact u _ (u _ w a) b
  · exact u _ (u _ (u _ w a) b) c
  exact u _ (u _ (u _ (u _ w a) b) c) d

theorem trans (t : X.IsTransitive) (o : I.IsOrdinal) : (base X (lists V I X)).IsTransitive := by
  intro x hx y hy
  apply in_base.mpr
  rcases in_base.mp hx with rfl|rfl|a|a|⟨_,a,b⟩|⟨_,a,_,b,c⟩|⟨f,a,p,b,q,c,d⟩
  · exact .inr (.inr (.inl hy))
  · exact .inr (.inr (.inr (.inl hy)))
  · exact .inr (.inr (.inl (t _ a hy)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨_,a,hy⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_,a,_,b,hy⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨_,a,_,b,_,c,hy⟩)))))
  have h := (lists_iff.mp a).2
  obtain ⟨i,l,z,w,rfl⟩ := mem_prod.mp (h.1 b)
  have e : x = i ∨ x = z := by
    rcases mem_pair.mp c with rfl|rfl
    · exact .inl (mem_singleton.mp d)
    exact mem_pair.mp d
  rcases e with rfl|rfl
  · obtain ⟨u,_,k⟩ := (isFunc_iff.mp h).2.2 _ (o.isTransitive _ l hy)
    exact .inr (.inr (.inr (.inr (.inr (.inr ⟨f,a,_,k,{y},by simp [pair],by simp⟩)))))
  exact .inr (.inr (.inl (t _ w hy)))

end
end CanonicalContinuum.Long
