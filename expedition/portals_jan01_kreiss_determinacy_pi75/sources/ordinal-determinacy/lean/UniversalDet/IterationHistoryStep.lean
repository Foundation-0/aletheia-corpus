import UniversalDet.IterationHistoryNames

/-! A single ground history supports all prefix queries that have
a possible answer in this extension. In particular the empty alphabet
case requires no exception in the forcing construction. -/
namespace UniversalDet.Iteration.History
open ZFSet Forcing Search.Code
noncomputable section
variable {M P R G I A X L K t i f x p : Z} {τ : Ord}

theorem decided (b : Base M P R) (gen : Generic M P R G)
    (hI : I ∈ M) (tr : I.IsTransitive) (ha : A ∈ M)
    (ht : t ∈ G) (hi : i ∈ I) (hf : f ∈ M) (func : IsFunc i (prod P A) f)
    (hk : K ∈ M) (hx : X ∈ M) (hl : L ∈ M)
    (hp : p ∈ G) (h : x ∈ A)
    (decision : Settled (prod P A) (tagged P R A) (table M P R I A t K X L) f (pair p x))
    (possible : ∃ y ∈ A,
      Answers (extension M G) i f (val G K) (val G X) (val G L) (val G y)) :
    Answers (extension M G) i f (val G K) (val G X) (val G L) (val G x) := by
  have hm := b.point (gen.cond _ ht)
  have hi' := b.model.trans _ hI hi
  apply (positive b gen ht hi' hf hk hx hl (b.model.trans _ ha h)).mp
  refine ⟨p,hp,(table_iff b.model hm hI tr hi hf func (gen.cond _ hp) h).mp ?_⟩
  apply decision.resolve_right
  intro neg
  obtain ⟨y,hy,k⟩ := possible
  obtain ⟨q,hq,force⟩ := (positive b gen ht hi' hf hk hx hl (b.model.trans _ ha hy)).mpr k
  obtain ⟨r,hr,l,k⟩ := gen.directed _ hp _ hq
  have hr' := gen.cond _ hr
  exact neg ⟨_,pair_mem_prod.mpr ⟨hr',hy⟩,(tagged_iff hr' hy (gen.cond _ hp) h).mpr l,
    (table_iff b.model hm hI tr hi hf func hr' hy).mpr (b.monotone k force)⟩

def Promises (W G I A K X L F : Z) :=
  ∀ i ∈ I, ∀ p x, pair i (pair p x) ∈ F →
    (∃ y ∈ A, Answers W i (takeBelow i F) K X L (val G y)) →
    Answers W i (takeBelow i F) K X L (val G x)

theorem planned (b : Base M P R) (gen : Generic M P R G)
    (hI : τ.toZFSet ∈ M) (dc : HistoryDC M τ) (closed : OrdinalClosed M P R τ)
    (ha : A ∈ M) (ne : A.Nonempty) (hk : K ∈ extension M G)
    (hx : X ∈ extension M G) (hl : L ∈ extension M G) :
    ∃ F ∈ M, IsFunc τ.toZFSet (prod P A) F ∧
      Promises (extension M G) G τ.toZFSet A K X L F := by
  obtain ⟨k,hkD,rfl⟩ := (eval_extension _ _ _).mp hk
  obtain ⟨z,hz,rfl⟩ := (eval_extension _ _ _).mp hx
  obtain ⟨l,hlD,rfl⟩ := (eval_extension _ _ _).mp hl
  obtain ⟨t,ht⟩ := gen.nonempty
  have hs := table_mem b hI ha (b.point (gen.cond _ ht)) hkD hz hlD
  obtain ⟨F,hf,func,step⟩ := plan_dc (tagged_base b ha) hI dc
    (tagged_closed b hI ha ne closed) (tagged_generic b ha ne gen) hs
  refine ⟨F,hf,func,?_⟩
  intro i hi p x h
  obtain ⟨g,d⟩ := step _ hi _ h
  obtain ⟨hp,hx⟩ := pair_mem_prod.mp g
  have tr := (isOrdinal_toZFSet τ).isTransitive
  exact decided b gen hI tr ha ht hi (take_mem b.model (b.model.trans _ hI hi) hf)
    (take_function func (tr _ hi)) hkD hz hlD hp hx d

end
end UniversalDet.Iteration.History
