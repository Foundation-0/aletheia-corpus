import UniversalDet.LimitAdvance

/-!
# Dependent choice from blocks indexed by a cofinal partial enumeration

The sequence of targets need not be continuous, increasing, or even
total. Every block extends all previous blocks and includes the answer
at the target, if specified. At malformed histories the auxiliary rule
allows a default. Induction proves that a successful run of the rule
never needs this alternative.
-/
namespace UniversalDet.Limit.Runs
noncomputable section
open ZFSet Iteration

variable {M K X R F I Y H i : Z} {κ γ : Ord}

def Request (Y K X F i h U : Z) : Prop :=
  (∀ j ∈ i, ∀ G ∈ Y, pair j G ∈ h → ∀ e ∈ G, e ∈ U) ∧
  (∀ a ∈ K, pair i a ∈ F → ∃ x ∈ X, pair a x ∈ U)

def blocks (M I Y K X F : Z) :=
  filterPairs (prod (histories M I Y) Y) fun h U =>
    ∃ i ∈ I, IsFunc i Y h ∧
      ((¬ ∃ G ∈ Y, Request Y K X F i h G) ∨ Request Y K X F i h U)

theorem blocks_mem (m : ModelsZF M) (hi : I ∈ M) (hy : Y ∈ M)
    (hk : K ∈ M) (hx : X ∈ M) (hf : F ∈ M) : blocks M I Y K X F ∈ M := by
  let v := ![I,Y,K,X,F]
  have hv : InModel M v := by
    intro j; fin_cases j; exact hi; exact hy; exact hk; exact hx; exact hf
  let k := fun j : Fin 5 => some (some (some j))
  have c : Expressible (fun _ (u : Option (Option (Option (Fin 5))) → Z) =>
      ∃ i ∈ u (k 0), IsFunc i (u (k 1)) (u (some none)) ∧
        ((¬ ∃ G ∈ u (k 1), Request (u (k 1)) (u (k 2)) (u (k 3)) (u (k 4)) i
          (u (some none)) G) ∨ Request (u (k 1)) (u (k 2)) (u (k 3)) (u (k 4)) i
            (u (some none)) (u none))) := by
    unfold Request
    firstOrder
  obtain ⟨p,hp⟩ := c
  have bound := m.product (histories_mem m hi hy) hy
  apply m.filter bound _ v hv p
  intro f a y b z d
  exact hp M m.trans (fun _ => False) (bindVar y (bindVar f (bindVar z v)))
    (((hv.cons (m.trans _ bound d)).cons a).cons b)

theorem blocks_total (y : Y.Nonempty) (tr : I.IsTransitive) :
    Total M I Y (blocks M I Y K X F) := by
  intro i hi h hh fn
  have w := in_histories (tr _ hi) hh fn
  by_cases r : ∃ G ∈ Y, Request Y K X F i h G
  · obtain ⟨G,hG,q⟩ := r
    exact ⟨G,hG,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨w,hG⟩,i,hi,fn,.inr q⟩⟩
  · obtain ⟨G,hG⟩ := y
    exact ⟨G,hG,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨w,hG⟩,i,hi,fn,.inl r⟩⟩

theorem possible (m : ModelsZF M) (hk : κ.toZFSet ∈ M)
    (hx : X ∈ M) (hr : R ∈ M) (tot : Total M κ.toZFSet X R)
    (dc : ∀ a < κ, HistoryDC M a) (u : UniqueValues F)
    (hi : i ∈ M) (ord : i.IsOrdinal)
    (hh : H ∈ M) (fn : IsFunc i (pool M κ.toZFSet X R) H)
    (coh : Chain i (pool M κ.toZFSet X R) H) :
    ∃ G ∈ pool M κ.toZFSet X R, Request (pool M κ.toZFSet X R) κ.toZFSet X F i H G := by
  have h := join_pool m hi ord (pool_mem m hk hx hr) hh fn coh
  by_cases t : ∃ a ∈ κ.toZFSet, pair i a ∈ F
  · obtain ⟨a,ha,p⟩ := t
    obtain ⟨b,hb,rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
    obtain ⟨G,hG,s,hit⟩ := advance m hk (isOrdinal_toZFSet κ) hx hr tot h
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb) (dc _ hb)
    exact ⟨G,hG,fun _ j _ g e _ k => s (in_sub j g e k),fun _ _ q => u p q ▸ hit⟩
  · exact ⟨_,h,fun _ j _ g e _ k => in_sub j g e k,
      fun a ha p => (t ⟨a,ha,p⟩).elim⟩

theorem success (m : ModelsZF M) (hk : κ.toZFSet ∈ M) (hi : I ∈ M) (ord : I.IsOrdinal)
    (hx : X ∈ M) (hr : R ∈ M) (tot : Total M κ.toZFSet X R)
    (dc : ∀ a < κ, HistoryDC M a) (u : UniqueValues F)
    (hh : H ∈ M) (fn : IsFunc I (pool M κ.toZFSet X R) H)
    (ok : ∀ i ∈ I, ∀ y, pair i y ∈ H →
      pair (takeBelow i H) y ∈ blocks M I (pool M κ.toZFSet X R) κ.toZFSet X F) :
    ∀ i ∈ I, ∀ y, pair i y ∈ H →
      Request (pool M κ.toZFSet X R) κ.toZFSet X F i (takeBelow i H) y := by
  intro i
  induction i using ZFSet.mem_wf.induction with
  | h i ih =>
    intro ii y hy
    have tr := ord.isTransitive _ ii
    have f := take_function fn tr
    obtain ⟨_,j,_,fj,r⟩ := pair_filterPairs.mp (ok _ ii _ hy)
    obtain rfl := equal_length f fj
    apply r.resolve_left
    apply not_not.mpr
    apply possible m hk hx hr tot dc u (m.trans _ hi ii) (ord.mem ii)
      (take_mem m (m.trans _ hi ii) hh) f
    intro j ji G _ jG k kj A hA kA e he
    exact (ih j ji (tr ji) G (take_pair.mp jG).1).1 k kj A hA
      (take_pair.mpr ⟨(take_pair.mp kA).1,kj⟩) e he

/-- Cofinality measured by inclusion between ordinals. -/
def Cofinal (I K F : Z) : Prop :=
  ∀ a ∈ K, ∃ i ∈ I, ∃ b ∈ K, pair i b ∈ F ∧ a ⊆ b

theorem cofinal_dc (m : ModelsZF M) (hk : κ.toZFSet ∈ M)
    (hi : γ.toZFSet ∈ M) (hγ : HistoryDC M γ)
    (dc : ∀ a < κ, HistoryDC M a) (hf : F ∈ M) (u : UniqueValues F)
    (cof : Cofinal γ.toZFSet κ.toZFSet F) : HistoryDC M κ := by
  intro X hx R hr tot
  let Y := pool M κ.toZFSet X R
  have hy := pool_mem m hk hx hr
  have ord := isOrdinal_toZFSet γ
  obtain ⟨H,hh,fn,ok⟩ := hγ Y hy _ (blocks_mem m hi hy hk hx hf)
    (blocks_total ⟨∅,empty_pool m⟩ ord.isTransitive)
  have s := success m hk hi ord hx hr tot dc u hh fn ok
  have coh : Chain γ.toZFSet Y H := by
    intro i ii y _ p j ji G hG q e he
    exact (s _ ii _ p).1 j ji G hG (take_pair.mpr ⟨q,ji⟩) e he
  refine ⟨_,complete (join_pool m hi ord hy hh fn coh) ?_⟩
  intro a ha
  obtain ⟨i,ii,b,hb,p,sub⟩ := cof a ha
  obtain ⟨G,hG,_⟩ := fn.2 i ii
  have gy := (pair_mem_prod.mp (fn.1 hG)).2
  have inc := in_sub ii gy hG
  obtain ⟨y,yx,q⟩ := (s _ ii G hG).2 b hb p
  have o := isOrdinal_toZFSet κ
  rcases (o.mem ha).mem_trichotomous (o.mem hb) with t|t|t
  · obtain ⟨f,_,ff,k,_⟩ := (mem_pool.mp gy).2.2.2 b hb y yx q
    obtain ⟨z,hz,_⟩ := ff.2 a t
    exact ⟨z,(pair_mem_prod.mp (ff.1 hz)).2,inc (k _ hz)⟩
  · subst a
    exact ⟨y,yx,inc q⟩
  · exact (ZFSet.mem_irrefl b (sub t)).elim

end
end UniversalDet.Limit.Runs
