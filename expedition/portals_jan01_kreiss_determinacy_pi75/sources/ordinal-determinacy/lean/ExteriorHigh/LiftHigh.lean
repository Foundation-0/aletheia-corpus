import ExteriorHigh.TreeView
namespace UniversalDet.ExteriorHigh
noncomputable section
open ZFSet Search.Code Search.Code.Small Foundations Limit
variable {M W X A Y U V T H P R g : Z} {π : Z → Z}

open Descriptive Foundations.Tower Companion
variable {K L B I C F D O Q S Z' a b p q r i j k n o y z f x : Z} {χ μ : Ord} {ι : Type}

theorem transfer_data (e : Map W M π) (hx : X ∈ W) (ha : A ∈ W) (i : a ∈ W)
    (hk : K ∈ W) (hl : L ∈ W) (ht : T ∈ W)
    (d : Data W omegaZ X K L T A a) :
    Data M omegaZ (π X) (π K) (π L) (π T) (π A) (π a) := by
  obtain ⟨q₁,q₂,q₃,q₄,q₅,q₆⟩ := d
  have o := e.fix
  rw [← o]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact (table_code.transfer e.elem e.left e.right ![omegaZ,X,L] (by
      intro i';fin_cases i';exact e.omega;exact hx;exact hl)).mp q₁
  · exact (levels_code.transfer e.elem e.left e.right ![omegaZ,K,a,X,L] (by
      intro i';fin_cases i';exact e.omega;exact hk;exact i;exact hx;exact hl)).mp q₂
  · exact (coherent_code.transfer e.elem e.left e.right ![omegaZ,K,X,L] (by
      intro i';fin_cases i';exact e.omega;exact hk;exact hx;exact hl)).mp q₃
  · exact (represent_code.transfer e.elem e.left e.right ![omegaZ,X,K,L,A] (by
      intro i';fin_cases i';exact e.omega;exact hx;exact hk;exact hl;exact ha)).mp q₄
  · exact (tree_expr.transfer e.elem e.left e.right ![omegaZ,X,K,T] (by
      intro i';fin_cases i';exact e.omega;exact hx;exact hk;exact ht)).mp q₅
  · exact (view_code.transfer e.elem e.left e.right ![omegaZ,X,K,L,T,A] (by
      intro i';fin_cases i';exact e.omega;exact hx;exact hk;exact hl;exact ht;exact ha)).mp q₆

theorem transfer_rich (w : ModelsZF W) (m : ModelsZF M) (e : Map W M π)
    (hx : X ∈ W) (ha : A ∈ W) (a : χ.toZFSet ∈ W) (eq : π χ.toZFSet = μ.toZFSet)
    (d : Flow.Rich W X A χ) : Flow.Rich M (π X) (π A) μ := by
  obtain ⟨K,hk,L,hl,T,ht,r⟩ := (describe w hx).mp d
  have g := transfer_data e hx ha a hk hl ht r
  rw [eq] at g
  exact (describe m (e.elem.maps hx)).mpr
    ⟨_,e.elem.maps hk,_,e.elem.maps hl,_,e.elem.maps ht,g⟩

theorem rich_of_mem (m : ModelsZFC M) (u : UnboundedSupercompacts M)
    (hx : X ∈ M) (ne : X.Nonempty) (ha : A ∈ M) (abs : Absolute M X A)
    (a : χ.toZFSet ∈ M) : Flow.Rich M X A χ := by
  have sub : ({X,A,χ.toZFSet} : Set Z) ⊆ (M : Set Z) := by
    rintro z (rfl|rfl|rfl)
    · exact hx
    · exact ha
    · exact a
  obtain ⟨W,π,e,f,_⟩ := map_in m.1.trans m.1.omega_mem sub
    (((Set.countable_singleton χ.toZFSet).insert A).insert X) (fun _ _ => False)
  obtain ⟨x,xw,rfl⟩ := f X (by simp)
  obtain ⟨b,aw,rfl⟩ := f A (by simp)
  obtain ⟨z,zw,eq⟩ := f χ.toZFSet (by simp)
  have w := Down.model e.elem e.left m.1 e.omega
  have wz : ModelsZFC W := ⟨w,(e.elem.choice w m.1).mpr m.2⟩
  have g := (CardinalCode.unbounded w m.1 e.elem).mpr u
  have p : Expressible (fun _ (v : Fin 1 → Z) => ∃ z ∈ v 0, z = z) := by firstOrder
  obtain ⟨y,hy⟩ := ne
  obtain ⟨r,k,_⟩ := (p.transfer e.elem e.left e.right ![x]
    (by intro i; fin_cases i; exact xw)).mpr ⟨y,hy,rfl⟩
  have o := (e.ordinal zw).mpr (eq.symm ▸ isOrdinal_toZFSet χ)
  have l : z.rank.toZFSet ∈ W := o.toZFSet_rank_eq.symm ▸ zw
  exact transfer_rich w m.1 e xw aw l ((congrArg π o.toZFSet_rank_eq).trans eq)
    (Flow.rich_countable wz g e.count xw ⟨r,k⟩ (reflect_pairs w m.1 e xw aw abs) l)

end
end UniversalDet.ExteriorHigh
