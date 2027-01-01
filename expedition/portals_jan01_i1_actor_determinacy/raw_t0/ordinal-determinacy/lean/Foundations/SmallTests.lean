import Foundations.CutAgreement

/-! Local consequences of the exact small-set approximation hypothesis
in a choiceless inner model. All small maps use an internal
surjection from an internal rank, including the totalization step. -/
namespace UniversalDet.Foundations.Transfer
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Berkeley
variable {M D V J L W X Y K B A F Q S C G : Z} {δ θ α : Ord} {i : Z → Z}

def Agrees (K B F Q A : Z) :=
  ∀ X ∈ K, ∀ f ∈ F, IsFunc X B f →
    ∃ S ∈ Q, ∀ x ∈ X, ∀ y ∈ B, pair x y ∈ f → (y ∈ S ↔ y ∈ A)

def Test (J : Z) (δ : Ord) (B A : Z) :=
  let K := rankIn J δ
  Agrees K B ((prod K B).powerset ∩ J) (B.powerset ∩ J) A

theorem agrees_code : Expressible (fun _ (v : Fin 5 → Z) => Agrees (v 0) (v 1) (v 2) (v 3) (v 4)) := by
  unfold Agrees
  firstOrder

theorem local_test (w : ModelsZF W) (sub : J ⊆ W) (j : ModelsZF J)
    (hd : δ.toZFSet ∈ J) (hb : B ∈ J)
    (approx : ∀ σ ∈ W, Approx.SmallIn W δ σ → A ∩ σ ∈ W)
    (capture : ∀ Z' ∈ W, Z' ⊆ A → Z' ∈ J) : Test J δ B A := by
  intro X hx f hf fn
  obtain ⟨xm,lt⟩ := rankIn_iff.mp hx
  have fm := (mem_inter.mp hf).2
  let σ := B.sep fun y => ∃ x ∈ X, pair x y ∈ f
  have hσ : σ ∈ J := by
    have c : Expressible (fun _ (v : Option (Fin 2) → Z) =>
        ∃ x ∈ v (some 0), pair x (v none) ∈ v (some 1)) := by firstOrder
    exact c.sep j hb ![X,f] (by intro i; fin_cases i; exact xm; exact fm)
  by_cases ne : σ.Nonempty
  · have rank := w.rank_mem (sub (j.trans _ hd (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)))
    obtain ⟨t,ht,onto⟩ := Columns.total w rank (sub hσ) ne (sub fm) (isFunc_unique fn) (by
      intro y h
      obtain ⟨x,k,e⟩ := (mem_sep.mp h).2
      exact ⟨x,rankIn_iff.mpr ⟨sub (j.trans _ xm k),rank_lt_of_mem k⟩,e⟩)
    have old := approx σ (sub hσ) ⟨_,lt,t,ht,onto⟩
    have a := capture _ old (fun _ h => (mem_inter.mp h).1)
    refine ⟨_,mem_inter.mpr ⟨mem_powerset.mpr (fun _ h => (mem_sep.mp (mem_inter.mp h).2).1),a⟩,?_⟩
    intro x h y k e
    exact mem_inter.trans (and_iff_left (show y ∈ σ from mem_sep.mpr ⟨k,x,h,e⟩))
  refine ⟨∅,mem_inter.mpr ⟨mem_powerset.mpr (fun _ h => (notMem_empty _ h).elim),j.empty⟩,?_⟩
  intro x h y k e
  exact (ne ⟨y,mem_sep.mpr ⟨k,x,h,e⟩⟩).elim

theorem product_map (e : Elementary (fun _ => False) J L i) (j : ModelsZF J)
    (l : ModelsZF L) (hx : X ∈ J) (hy : Y ∈ J) : i (prod X Y) = prod (i X) (i Y) := by
  have c : Expressible (fun W (v : Fin 3 → Z) =>
      ∀ p ∈ W, p ∈ v 2 ↔ ∃ x ∈ v 0, ∃ y ∈ v 1, p = pair x y) := by firstOrder
  have h := j.product hx hy
  have a := (c.transfer e j.trans l.trans ![X,Y,prod X Y] (by
    intro u; fin_cases u; exact hx; exact hy; exact h)).mp (fun _ _ => mem_prod)
  ext p
  have ph := l.product (e.maps hx) (e.maps hy)
  exact ⟨fun k => mem_prod.mpr ((a _ (l.trans _ (e.maps h) k)).mp k),
    fun k => (a _ (l.trans _ ph k)).mpr (mem_prod.mp k)⟩

end
end UniversalDet.Foundations.Transfer
