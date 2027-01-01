import Foundations.Quotient

/-! Bounded support for a short list of old objects of arbitrary rank.
Reflect decisions on the domain only. The name need not be forced to
be a partial function. Functionality in the actual extension suffices. -/
namespace UniversalDet.Foundations
noncomputable section
open ZFSet Search.Code Search.Code.Collapse Forcing Iteration
variable {M I P Q T G g f p i x : Z} {δ α : Ord}

def available (I P Q T : Z) := (prod I Q).sep fun e =>
  ∃ i ∈ I, ∃ p ∈ Q, e = pair i p ∧ ∃ x ∈ P, ∃ z ∈ prod I P, z = pair i x ∧ pair z p ∈ T

theorem available_mem (m : ModelsZF M) (hi : I ∈ M) (hp : P ∈ M) (hq : Q ∈ M)
    (ht : T ∈ M) : available I P Q T ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 5) → Z) =>
    ∃ i ∈ v (some 0), ∃ p ∈ v (some 1), v none = pair i p ∧
      ∃ x ∈ v (some 2), ∃ z ∈ v (some 3), z = pair i x ∧ pair z p ∈ v (some 4)) := by firstOrder
  exact c.sep m (m.product hi hq) ![I,Q,P,prod I P,T]
    (by intro j; fin_cases j; exact hi; exact hq; exact hp; exact m.product hi hp; exact ht)

theorem available_iff (hi : i ∈ I) (hp : p ∈ Q) :
    pair i p ∈ available I P Q T ↔ ∃ x ∈ P, pair (pair i x) p ∈ T := by
  constructor
  · intro k
    obtain ⟨_,_,_,_,e,y,hy,_,_,rfl,h⟩ := (mem_sep.mp k).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨y,hy,h⟩
  exact fun ⟨x,hx,h⟩ => mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hi,hp⟩,_,hi,_,hp,rfl,x,hx,
    _,pair_mem_prod.mpr ⟨hi,hx⟩,rfl,h⟩

def outputs (I P G T : Z) := P.sep fun x =>
  ∃ i ∈ I, ∃ z ∈ prod I P, z = pair i x ∧ ∃ p ∈ G, pair z p ∈ T

theorem outputs_mem (m : ModelsZF M) (hi : I ∈ M) (hp : P ∈ M) (hg : G ∈ M)
    (ht : T ∈ M) : outputs I P G T ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 4) → Z) =>
    ∃ i ∈ v (some 0), ∃ z ∈ v (some 1), z = pair i (v none) ∧
      ∃ p ∈ v (some 2), pair z p ∈ v (some 3)) := by firstOrder
  exact c.sep m hp ![I,prod I P,G,T] (by
    intro j; fin_cases j; exact hi; exact m.product hi hp; exact hg; exact ht)

theorem local_range (m : ModelsZF M) (large : ExtendibleIn M δ ∨ SupercompactIn M δ)
    (gen : LevyGeneric M δ G) (hi : I ∈ M) (low : I.rank < δ) (hp : P ∈ M)
    (hf : f ∈ extension M G) (unique : UniqueValues f)
    (sub : g ⊆ P) (range' : ∀ x ∈ P, x ∈ g ↔ ∃ i ∈ I, pair i x ∈ f) :
    ∃ α < δ, Ordinal.omega0 < α ∧ g ∈ extension M (G ∩ levy α) := by
  have hd := (cardinal_of_either large).2.1
  have b := levy_order m hd
  obtain ⟨T,ht,read,mono⟩ := positive_table b gen hf (m.product hi hp)
  let B := available I P (levy δ) T
  have hk := decisions_mem m hi b.order.conditions (available_mem m hi hp b.order.conditions ht)
  obtain ⟨α,lt,w,_,dense⟩ := cut_dense m large hi low hk (decisions_dense _ _ _)
  have ha := m.trans _ hd (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
  have init := initial_generic m hd gen lt.le
  have a := levy_order m ha
  have eq : g = outputs I P (G ∩ levy α) T := by
    ext x
    rw [outputs,mem_sep]
    constructor
    · intro hx
      have xp := sub hx
      obtain ⟨i,ix,entry⟩ := (range' _ xp).mp hx
      have e := pair_mem_prod.mpr ⟨ix,xp⟩
      obtain ⟨s,hs,yes⟩ := (read _ e).mp entry
      obtain ⟨p,pg,k⟩ := meet_row m ha hk init (m.trans _ hi ix) (dense _ ix)
      obtain ⟨_,_,_,_,z,alt⟩ := (mem_sep.mp k).2
      obtain ⟨rfl,rfl⟩ := pair_inj.mp z
      have pg' := (mem_inter.mp pg).1
      have good : pair i p ∈ B := by
        apply alt.resolve_right
        intro no
        obtain ⟨t,hg,l,r⟩ := gen.directed _ pg' _ hs
        have tc := gen.cond _ hg
        exact no ⟨t,tc,fun _ h => (reverse_mem.mp l).2.2 h,(available_iff ix tc).mpr
          ⟨x,xp,mono _ e _ (gen.cond _ hs) _ tc r yes⟩⟩
      obtain ⟨y,hy,h⟩ := (available_iff ix (gen.cond _ pg')).mp good
      have value := (read _ (pair_mem_prod.mpr ⟨ix,hy⟩)).mpr ⟨p,pg',h⟩
      obtain rfl := unique entry value
      exact ⟨xp,i,ix,_,e,rfl,p,pg,h⟩
    rintro ⟨xp,i,ix,_,h,rfl,p,pg,k⟩
    exact (range' _ xp).mpr ⟨i,ix,(read _ h).mpr ⟨p,(mem_inter.mp pg).1,k⟩⟩
  refine ⟨α,lt,w,?_⟩
  rw [eq]
  exact outputs_mem (a.zf init) (a.ground init hi) (a.ground init hp)
    (a.generic_mem init) (a.ground init ht)

theorem local_small (m : ModelsZF M) (large : ExtendibleIn M δ ∨ SupercompactIn M δ)
    (gen : LevyGeneric M δ G) (hp : P ∈ M) (sub : g ⊆ P) (hg : g ∈ extension M G)
    (small : HereditarilySmall (extension M G) δ g) :
    ∃ α < δ, Ordinal.omega0 < α ∧ g ∈ extension M (G ∩ levy α) := by
  obtain ⟨_,_,_,inc,β,lt,f,hf,fn,surj⟩ := small
  have b := levy_order m (cardinal_of_either large).2.1
  have hi := m.trans _ (cardinal_of_either large).2.1 (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
  have w := b.zf gen
  have h := w.intersection hf (w.product (b.ground gen hi) hg)
  apply local_range m large gen hi ((Ordinal.rank_toZFSet _).trans_lt lt) hp h _ sub
  · intro x _
    constructor
    · intro hx
      obtain ⟨i,k,l⟩ := surj _ (inc hx)
      exact ⟨i,k,mem_inter.mpr ⟨l,pair_mem_prod.mpr ⟨k,hx⟩⟩⟩
    exact fun ⟨_,_,k⟩ => (pair_mem_prod.mp (mem_inter.mp k).2).2
  exact fun _ _ _ e k => isFunc_unique fn (mem_inter.mp e).1 (mem_inter.mp k).1

end
end UniversalDet.Foundations
