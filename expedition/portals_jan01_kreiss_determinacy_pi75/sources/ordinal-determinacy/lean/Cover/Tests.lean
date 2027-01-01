import Foundations.TowerApproximation

/-! The bounded cover predicate is evaluated in the ambient model on
three parameters from its inner model and an arbitrary ambient set A.
It is enough to reflect a nonempty small domain and a function whose
range covers A. This avoids asking the ambient ordinal enumeration
of A to be an element of the inner model. -/
namespace UniversalDet.Stronger.Cover
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Foundations
open Foundations.Berkeley Foundations.Transfer Foundations.Preserve
variable {M D V J L W X Y K B A F Q S C G : Z} {δ θ α : Ord} {i : Z → Z}


def Covers (K B F A : Z) :=
  ∃ X ∈ K, (∃ x ∈ X, x = x) ∧ ∃ f ∈ F, IsFunc X B f ∧
    ∀ z ∈ A, ∃ x ∈ X, pair x z ∈ f

def Covered (J : Z) (δ : Ord) (B A : Z) :=
  let K := rankIn J δ
  Covers K B ((prod K B).powerset ∩ J) A

theorem code : Expressible (fun _ (v : Fin 4 → Z) => Covers (v 0) (v 1) (v 2) (v 3)) := by
  unfold Covers
  firstOrder

theorem reflect (d : ModelsZF D) (u : Image D) (j : ModelsZF J) (v : Image J)
    (l : ModelsZF v.target) (eq : v.map = u.map) (sub : J ⊆ D)
    (hd : δ.toZFSet ∈ J) (hb : B ∈ J) (ha : A ∈ D)
    (h : Covered v.target (v.map δ.toZFSet).rank (v.map B) (v.map A)) :
    Covered J δ B A := by
  let K := rankIn J δ
  have hk := j.rank_mem hd
  have hp := j.product hk hb
  have hf := j.power _ hp
  let w := ![K,B,(prod K B).powerset ∩ J,A]
  have hw : InModel D w := by
    intro a; fin_cases a; exact sub hk; exact sub hb; exact sub hf; exact ha
  have w' : Covers (v.map K) (v.map B) (v.map ((prod K B).powerset ∩ J)) (v.map A) := by
    rw [Persist.map_power j v hp,product_map v.elem j l hk hb]
    unfold K
    rw [map_rankIn v.elem j l.trans hd]
    exact h
  rw [eq] at w'
  exact (code.transfer u.elem d.trans u.trans w hw).mpr w'

theorem realize (w : ModelsZF W) (sub : J ⊆ W) (j : ModelsZF J)
    (hd : δ.toZFSet ∈ J) (hb : B ∈ J) (h : Covered J δ B A) :
    ∃ τ ∈ W, Approx.SmallIn W δ τ ∧ A ⊆ τ := by
  obtain ⟨X,hx,⟨a,ax,_⟩,f,hf,fn,cov⟩ := h
  obtain ⟨xm,lt⟩ := rankIn_iff.mp hx
  have fm := (mem_inter.mp hf).2
  let σ := B.sep fun y => ∃ x ∈ X, pair x y ∈ f
  have hσ : σ ∈ J := by
    have c : Expressible (fun _ (v : Option (Fin 2) → Z) =>
        ∃ x ∈ v (some 0), pair x (v none) ∈ v (some 1)) := by firstOrder
    exact c.sep j hb ![X,f] (by intro n; fin_cases n; exact xm; exact fm)
  have ne : σ.Nonempty := by
    obtain ⟨b,k,_⟩ := fn.2 a ax
    exact ⟨b,mem_sep.mpr ⟨(pair_mem_prod.mp (fn.1 k)).2,a,ax,k⟩⟩
  have rank := w.rank_mem (sub (j.trans _ hd (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)))
  obtain ⟨t,ht,onto⟩ := Columns.total w rank (sub hσ) ne (sub fm) (isFunc_unique fn) (by
    intro y r
    obtain ⟨x,k,e⟩ := (mem_sep.mp r).2
    exact ⟨x,rankIn_iff.mpr ⟨sub (j.trans _ xm k),rank_lt_of_mem k⟩,e⟩)
  refine ⟨σ,sub hσ,⟨_,lt,t,ht,onto⟩,?_⟩
  intro z hz
  obtain ⟨x,hx,k⟩ := cov z hz
  exact mem_sep.mpr ⟨(pair_mem_prod.mp (fn.1 k)).2,x,hx,k⟩

end
end UniversalDet.Stronger.Cover
