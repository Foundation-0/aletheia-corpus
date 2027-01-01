import Foundations.TowerTables

/-! To lift a binary operation to two function codes, evaluate the
functions on separate coordinates and pair the inputs. Complete the
result arbitrarily off the set of pairs. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}

def Pointwise (K W F f g h : Z) :=
  ∀ x ∈ K, ∀ y ∈ K, ∀ a ∈ W, ∀ b ∈ W, ∀ z ∈ W,
    pair x a ∈ f → pair y b ∈ g → Link F a b z → Link h x y z

theorem pointwise_code (k w t f g h : ι) :
    Expressible (fun _ v => Pointwise (v k) (v w) (v t) (v f) (v g) (v h)) := by
  unfold Pointwise
  iterate 5 apply Expressible.boundedAll
  apply Expressible.impl (by firstOrder)
  apply Expressible.impl (by firstOrder)
  exact (link_code _ _ _ _).impl (link_code _ _ _ _)

def Evaluation : Forcing.Binary (Fin 5) := fun _ v p z =>
  ∀ x ∈ v 0, ∀ y ∈ v 0, p = pair x y → ∀ a ∈ v 1, ∀ b ∈ v 1,
    pair x a ∈ v 3 → pair y b ∈ v 4 → Link (v 2) a b z

theorem eval_code : Definable Evaluation := by
  intro β v p z
  unfold Evaluation
  iterate 2 apply Expressible.boundedAll
  apply Expressible.impl (by firstOrder)
  iterate 2 apply Expressible.boundedAll
  apply Expressible.impl (by firstOrder)
  apply Expressible.impl (by firstOrder)
  exact link_code _ _ _ _

theorem pointwise_exists (m : ModelsZFC M) (hk : K ∈ M) (hw : W ∈ M)
    (n : W.Nonempty) (k : prod K K ⊆ K) (t : F ∈ ops M W)
    (l : f ∈ book M K W) (r : g ∈ book M K W) :
    ∃ h ∈ book M K W, Pointwise K W F f g h := by
  obtain ⟨ht,u⟩ := book_iff.mp t
  obtain ⟨hf,v⟩ := book_iff.mp l
  obtain ⟨hg,w⟩ := book_iff.mp r
  have e : InModel M ![K,W,F,f,g] := by
    intro i; fin_cases i; exact hk; exact hw; exact ht; exact hf; exact hg
  obtain ⟨h,hh,o,s⟩ := Omega.select m hk hw (relation_mem m.1 eval_code e hk hw) (by
    intro p hp
    by_cases a : p ∈ prod K K
    · obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp a
      obtain ⟨i,hi,_⟩ := v.2 _ hx
      obtain ⟨j,hj,_⟩ := w.2 _ hy
      obtain ⟨z,hz,_⟩ := u.2 _ (pair_mem_prod.mpr
        ⟨(pair_mem_prod.mp (v.1 hi)).2,(pair_mem_prod.mp (w.1 hj)).2⟩)
      have zw := (pair_mem_prod.mp (u.1 hz)).2
      refine ⟨_,zw,relation_iff.mpr ⟨hp,zw,?_⟩⟩
      rintro x' _ y' _ eq a _ b _ ha hb
      obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
      obtain rfl := isFunc_unique v hi ha
      obtain rfl := isFunc_unique w hj hb
      exact hz
    obtain ⟨z,hz⟩ := n
    refine ⟨_,hz,relation_iff.mpr ⟨hp,hz,?_⟩⟩
    rintro x hx y hy rfl
    exact (a (pair_mem_prod.mpr ⟨hx,hy⟩)).elim)
  refine ⟨_,book_iff.mpr ⟨hh,o⟩,?_⟩
  intro x hx y hy a ha b hb z _ p q l
  obtain ⟨z',hz,_⟩ := o.2 _ (k (pair_mem_prod.mpr ⟨hx,hy⟩))
  have u' := (relation_iff.mp (s hz)).2.2 x hx y hy rfl a ha b hb p q
  exact isFunc_unique u u' l ▸ hz

def Lifts (K W J F H : Z) :=
  ∀ f ∈ J, ∀ g ∈ J, ∃ h ∈ J, Link H f g h ∧ Pointwise K W F f g h

theorem lifts_code (k w j f h : ι) :
    Expressible (fun _ v => Lifts (v k) (v w) (v j) (v f) (v h)) := by
  unfold Lifts
  iterate 2 apply Expressible.boundedAll
  apply Expressible.bounded
  exact (link_code _ _ _ _).conj (pointwise_code _ _ _ _ _ _)

theorem lifts_exists (m : ModelsZFC M) (hk : K ∈ M) (hw : W ∈ M)
    (n : W.Nonempty) (k : prod K K ⊆ K) (j : book M K W ⊆ W)
    (t : F ∈ ops M W) : ∃ H ∈ ops M W, Lifts K W (book M K W) F H := by
  let J := book M K W
  let T : Rule3 (Fin 4) := fun _ v f g h =>
    f ∈ v 2 → g ∈ v 2 → h ∈ v 2 ∧ Pointwise (v 0) (v 1) (v 3) f g h
  have c : Described3 T := by
    intro β v f g h
    unfold T
    apply Expressible.impl (by firstOrder)
    apply Expressible.impl (by firstOrder)
    exact (Expressible.member _ _).conj (pointwise_code _ _ _ _ _ _)
  have e : InModel M ![K,W,J,F] := by
    intro i; fin_cases i; exact hk; exact hw; exact book_mem m.1 hk hw; exact (book_iff.mp t).1
  obtain ⟨H,hH,r⟩ := binary m hw hw c e (by
    intro f hf g _
    by_cases u : f ∈ J ∧ g ∈ J
    · obtain ⟨h,l,q⟩ := pointwise_exists m hk hw n k t u.1 u.2
      exact ⟨_,j l,fun _ _ => ⟨l,q⟩⟩
    exact ⟨_,hf,fun a b => (u ⟨a,b⟩).elim⟩)
  refine ⟨_,hH,?_⟩
  intro f hf g hg
  obtain ⟨h,z,_⟩ := (book_iff.mp hH).2.2 _ (pair_mem_prod.mpr ⟨j hf,j hg⟩)
  obtain ⟨a,b⟩ := r _ (j hf) _ (j hg) _ z hf hg
  exact ⟨_,a,z,b⟩

end
end UniversalDet.Foundations.Tower
