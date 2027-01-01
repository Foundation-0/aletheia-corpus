import Continuum.Schemes
namespace CanonicalContinuum.Validation
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

open UniversalDet.Foundations CanonicalContinuum.Gap
variable {ι τ σ : Type} {f₁ f₂ : Z → Z}

def Trans (V p : Z) :=
  ∀ x ∈ V, Enumerates V p x → ∀ y ∈ x, Enumerates V p y

def Enclose (V p : Z) :=
  ∀ A ∈ V, ∃ B ∈ V, Enumerates V p B ∧ ∀ x ∈ A, Enumerates V p x → x ∈ B

theorem trans_iff (v : V.IsTransitive) : Trans V p ↔ (candidate V p).IsTransitive := by
  constructor
  · intro h x i y j
    obtain ⟨l,u⟩ := mem_sep.mp i
    exact mem_sep.mpr ⟨v _ l j,h _ l u _ j⟩
  exact fun h _ i u _ j => (mem_sep.mp (h _ (mem_sep.mpr ⟨i,u⟩) j)).2

theorem enclose_iff (v : V.IsTransitive) : Enclose V p ↔ Almost (candidate V p) V := by
  constructor
  · intro h A a
    obtain ⟨B,i,j,k⟩ := h _ a
    exact ⟨_,mem_sep.mpr ⟨i,j⟩,fun _ b c => k _ b (mem_sep.mp c).2⟩
  intro h A a
  obtain ⟨B,i,j⟩ := h _ a
  exact ⟨B,(mem_sep.mp i).1,(mem_sep.mp i).2,fun _ b c => j _ b (mem_sep.mpr ⟨v _ a b,c⟩)⟩

def Admissible (V p : Z) :=
  Trans V p ∧ Enclose V p ∧ FiniteTest (candidate V p)

theorem admissible_code (i : ι) : Expressible (fun V v => Admissible V (v i)) := by
  have e : Expressible (fun V v => Trans V (v i) ∧ Enclose V (v i)) := by
    unfold Trans Enclose; firstOrder
  obtain ⟨φ,w⟩ := finite_code (ι := Fin 0)
  obtain ⟨ψ,h⟩ := e.conj (relative φ i Fin.elim0)
  refine ⟨ψ,fun V t S v u => (h V t S v u).trans ?_⟩
  change ((Trans V (v i) ∧ Enclose V (v i)) ∧
    Holds (candidate V (v i)) φ (v ∘ Fin.elim0)) ↔ _
  rw [and_assoc]
  apply and_congr_right
  intro a
  exact and_congr_right (fun _ => w _ ((trans_iff t).mp a) (fun _ => False) _ (fun j => j.elim0))

theorem Admissible.zfc (a : Admissible V p) (v : ModelsZF V) (u : p ∈ V) :
    ModelsZFC (candidate V p) :=
  candidate_zfc v u rfl ((trans_iff v.trans).mp a.1) ((enclose_iff v.trans).mp a.2.1) a.2.2

theorem admissible (h : Geology.Ground (candidate V p) V) : Admissible V p :=
  ⟨(trans_iff h.zfc.1.trans).mpr h.1.1.trans,(enclose_iff h.zfc.1.trans).mpr (almost h),
    finite_of_zfc h.1⟩

def Evaluated (V G t x : Z) := ∃ F ∈ V, PartialVal V V G F ∧ pair t x ∈ F

theorem evaluated_iff (v : ModelsZF V) (g : G ∈ V) (a : t ∈ V) (b : x ∈ V) :
    Evaluated V G t x ↔ val G t = x := by
  constructor
  · rintro ⟨_,_,h,i⟩
    exact (h.correct v.trans v.trans a b i).symm
  rintro rfl
  obtain ⟨A,h,i,u,_⟩ := Definition.hull v a v.trans a
  have k := v.rankOrdinal h
  let D := rankIn V A.rank
  have d : D ∈ V := v.rank_mem k
  have y (s) (s' : s ∈ A) : val G s ∈ D := rankIn_iff.mpr
    ⟨val_mem v g (v.trans _ h s'),(val_rank G s).trans_lt (rank_lt_of_mem s')⟩
  have f' := valuation_graph v u (rankIn_trans v.trans _) h d g y
  refine ⟨_,f',?_,pair_graphOn.mpr ⟨i,rfl⟩⟩
  intro x _ z _ r
  obtain ⟨x',rfl⟩ := pair_graphOn.mp r
  constructor
  · intro j _ p p' l
    exact ⟨_,mem_val.mpr ⟨j,p,p',l,rfl⟩,pair_graphOn.mpr ⟨fst_in u (u _ x' l),rfl⟩⟩
  intro l a'
  obtain ⟨j,p,p',s,rfl⟩ := mem_val.mp a'
  have j' := fst_in u (u _ x' s)
  exact ⟨j,v.trans _ h j',p,p',s,pair_graphOn.mpr ⟨j',rfl⟩⟩
end
end CanonicalContinuum.Validation
