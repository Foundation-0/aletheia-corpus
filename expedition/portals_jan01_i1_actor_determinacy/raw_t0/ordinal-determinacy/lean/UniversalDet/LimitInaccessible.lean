import UniversalDet.LimitControl

/-!
# Size bounds at the critical point

Any set of rank below κ has cardinality below cof κ. Otherwise there
is a map from it onto a cofinal subset of κ. In the target the new
ordinal κ must be covered, although all entries are fixed.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Order Cardinal
open scoped Cardinal
variable {Ω : Cardinal.{0}} {κ η ζ : Ord} {D : Ord → Z} {P : Z → Prop}
    {q : Z → Z} {A : Z}

def Tall (A K F : Z) : Prop :=
  ∀ i ∈ K, ∃ x ∈ A, ∃ y ∈ K, pair x y ∈ F ∧ (i = y ∨ i ∈ y)

theorem no_tall (e : Tagged (vonNeumann Ω.ord) D P κ η ζ q)
    (hη : η < Ω.ord) (ha : A.rank < κ) {F : Z} (hf : F ⊆ prod A κ.toZFSet)
    (funct : UniqueValues F) (tot : ∀ x ∈ A, ∃ y ∈ κ.toZFSet, pair x y ∈ F) :
    ¬ Tall A κ.toZFSet F := by
  intro t
  have hr := ha.trans e.src
  have ha' := mem_vonNeumann.mpr (hr.trans hη)
  have hm := rankIn_iff.mpr ⟨ha',hr⟩
  have hk := e.ordinal e.src
  have hfr := (rank_mono hf).trans_lt
    (Iteration.rank_prod_lt e.lim hr ((Ordinal.rank_toZFSet _).trans_lt e.src))
  have hfm := rankIn_iff.mpr ⟨mem_vonNeumann.mpr (hfr.trans hη),hfr⟩
  let v := ![A,κ.toZFSet,F]
  have hv : InModel (rankIn (vonNeumann Ω.ord) η) v := by
    intro i
    fin_cases i
    · exact hm
    · exact hk
    · exact hfm
  have p : Expressible (fun _ (r : Fin 3 → Z) => Tall (r 0) (r 1) (r 2)) := by
    unfold Tall
    firstOrder
  have high : Tall (q A) (q κ.toZFSet) (q F) := (p.transfer e.elem e.source e.target v hv).mp t
  have ord := Iteration.maps_ordinal e.elem e.source e.target hk (isOrdinal_toZFSet _)
  have move := ord.isTransitive _ e.jump.2 (Ordinal.toZFSet_mem_toZFSet_iff.mpr e.src)
  rw [e.fixed ha' ha] at high
  obtain ⟨x,hx,y,_,hp,large⟩ := high _ move
  obtain ⟨z,hz,hp'⟩ := tot x hx
  obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
  have ent := e.elem.entry e.source e.target hfm hp'
  rw [e.fixed (e.model.trans _ ha' hx) ((rank_lt_of_mem hx).trans ha),e.jump.1 _ hi] at ent
  obtain rfl := e.elem.unique e.source e.target hfm funct hp ent
  exact large.elim (fun eq => hi.ne' (Ordinal.toZFSet_injective eq))
    (fun lt => hi.asymm (Ordinal.toZFSet_mem_toZFSet_iff.mp lt))

theorem Supply.card_lt (s : Supply Ω D P κ) (h : A.rank < κ) : A.card < κ.cof := by
  by_contra! bad
  obtain ⟨U,cof,count⟩ := Order.exists_cof_eq (Set.Iio κ)
  have le : #U ≤ #A := by
    rw [count,Ordinal.cof_Iio,← Ordinal.lift_cof,cardinalMk_coe_sort,lift_le]
    exact bad
  obtain ⟨inj⟩ := le
  obtain ⟨u,hu,_⟩ := cof ⟨0,s.2.1.pos⟩
  let : Nonempty U := ⟨⟨u,hu⟩⟩
  let f : A → U := Function.invFun inj
  have inv (t : U) : f (inj t) = t := Function.leftInverse_invFun inj.injective t
  let F := ZFSet.range (fun x : A => pair x.val (f x).val.val.toZFSet)
  have sub : F ⊆ prod A κ.toZFSet := by
    intro z hz
    obtain ⟨x,rfl⟩ := mem_range.mp hz
    exact pair_mem_prod.mpr ⟨x.property,Ordinal.toZFSet_mem_toZFSet_iff.mpr (f x).val.property⟩
  have funF : UniqueValues F := by
    intro x y z a b
    obtain ⟨i,hi⟩ := mem_range.mp a
    obtain ⟨j,hj⟩ := mem_range.mp b
    obtain ⟨ex,rfl⟩ := pair_inj.mp hi
    obtain ⟨ex',rfl⟩ := pair_inj.mp hj
    rw [show i = j from Subtype.ext (ex.trans ex'.symm)]
  have total (x : Z) (hx : x ∈ A) : ∃ y ∈ κ.toZFSet, pair x y ∈ F :=
    ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr (f ⟨x,hx⟩).val.property,mem_range.mpr ⟨⟨x,hx⟩,rfl⟩⟩
  obtain ⟨_,_,hη,_,_,_,e,_⟩ := s.2.2.2 _ s.1
  apply no_tall e hη h sub funF total
  intro i hi
  obtain ⟨a,ha,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
  obtain ⟨b,hb,hab⟩ := cof ⟨a,ha⟩
  let t : U := ⟨b,hb⟩
  refine ⟨_,(inj t).property,_,Ordinal.toZFSet_mem_toZFSet_iff.mpr b.property,
    mem_range.mpr ⟨inj t,?_⟩,?_⟩
  · rw [inv]
  · exact (show a ≤ b.val from hab).eq_or_lt.imp (congrArg _) Ordinal.toZFSet_mem_toZFSet_iff.mpr

theorem Supply.initial (s : Supply Ω D P κ) : κ.cof.ord = κ := by
  refine (Ordinal.ord_cof_le κ).eq_of_not_lt ?_
  intro lt
  have h := s.card_lt ((Ordinal.rank_toZFSet _).trans_lt lt)
  rw [Ordinal.card_toZFSet,card_ord] at h
  exact h.false

theorem Supply.inaccessible (s : Supply Ω D P κ) : κ.cof.IsInaccessible := by
  constructor
  · rw [← ord_lt_ord,ord_aleph0,s.initial]
    exact s.2.2.1
  · exact (Ordinal.cof_ord_cof κ).ge
  · intro a ha
    have h : a.ord < κ := (ord_lt_ord.mpr ha).trans_eq s.initial
    have ht : a.ord.toZFSet.powerset.rank < κ := by
      rw [rank_powerset,Ordinal.rank_toZFSet]
      exact s.2.1.succ_lt h
    have lt := s.card_lt ht
    rwa [card_powerset,Ordinal.card_toZFSet,card_ord] at lt

end
end UniversalDet.Limit
