import UniversalDet.CheckedNames
import UniversalDet.IterationPermutation
/-! Rename every raw name along a relation on the conditions. -/
namespace UniversalDet.Forcing
noncomputable section
open ZFSet Iteration
variable {M P R A L G x y t p q : Z}

def coords (a : Z) : Z := ⋃₀ ⋃₀ a

theorem components (k : pair x y ∈ t) : x ∈ coords t ∧ y ∈ coords t := by
  have h : ({x,y} : Z) ∈ ⋃₀ t := mem_sUnion_of_mem (by simp [pair]) k
  exact ⟨mem_sUnion_of_mem (mem_pair.mpr (.inl rfl)) h,mem_sUnion_of_mem (mem_pair.mpr (.inr rfl)) h⟩

abbrev Track (A t : Z) :=
  {a : Letter (coords t) × Letter (coords A) //
    ∃ p : Z, pair a.1.val p ∈ t ∧ pair p a.2.val ∈ A}

theorem lower (a : Track A t) : a.val.1.val.rank < t.rank := by
  obtain ⟨_,h,_⟩ := a.property
  exact first_lower h

def act (A t : Z) : Z :=
  ZFSet.range fun a : Track A t => pair (act A a.val.1.val) a.val.2.val
termination_by t.rank
decreasing_by exact lower a

theorem mem_act : x ∈ act A t ↔ ∃ u p q : Z, pair u p ∈ t ∧ pair p q ∈ A ∧
    x = pair (act A u) q := by
  rw [act,mem_range]
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨p,k,l⟩ := a.property
    exact ⟨_,p,_,k,l,h.symm⟩
  · rintro ⟨u,p,q,k,l,rfl⟩
    exact ⟨⟨(⟨u,(components k).1⟩,⟨q,(components l).2⟩),p,k,l⟩,rfl⟩

theorem val_act (sub : A ⊆ prod P P) (G t : Z) :
    val G (act A t) = val (Iteration.pull P A G) t := by
  induction t using WellFounded.induction
      (show WellFounded (fun a b : Z => a.rank < b.rank) from
        InvImage.wf ZFSet.rank (inferInstance : WellFoundedLT Ord)) with
  | h t ih =>
    ext z
    rw [mem_val,mem_val]
    constructor
    · rintro ⟨v,q,hq,h,rfl⟩
      obtain ⟨u,p,r,k,l,e⟩ := mem_act.mp h
      obtain ⟨rfl,rfl⟩ := pair_inj.mp e
      exact ⟨u,p,mem_sep.mpr ⟨(pair_mem_prod.mp (sub l)).1,_,hq,l⟩,k,
        (ih _ (first_lower k)).symm⟩
    · rintro ⟨u,p,hp,k,rfl⟩
      obtain ⟨_,q,hq,l⟩ := mem_sep.mp hp
      exact ⟨_,q,hq,mem_act.mpr ⟨u,p,q,k,l,rfl⟩,ih _ (first_lower k)⟩

def Occurs (M A f t z : Z) :=
  ∃ u ∈ M, ∃ p ∈ M, ∃ q ∈ M, ∃ v ∈ M,
    pair u p ∈ t ∧ pair p q ∈ A ∧ pair u v ∈ f ∧ z = pair v q

def Rename : Rule := fun M A f t y =>
  (∀ z ∈ M, z ∈ y ↔ Occurs M A f t z) ∧
  ∀ u ∈ M, ∀ p ∈ M, pair u p ∈ t → ∃ v ∈ M, pair u v ∈ f

theorem rename_code : LocalRule Rename := by
  intro α a f x y
  unfold Rename Occurs
  firstOrder

theorem coords_mem (m : ModelsZF M) (ht : t ∈ M) : coords t ∈ M :=
  m.union _ (m.union _ ht)

theorem act_recursive (m : ModelsZF M) (ha : A ∈ M) :
    Recursive Rename M A (act A) := by
  refine ⟨m,ha,rename_code,?_,?_⟩
  · intro t ht f _ ih y hy h
    ext z
    rw [mem_act]
    constructor
    · intro hz
      obtain ⟨u,hu,p,_,q,_,v,hv,k,l,b,rfl⟩ := (h.1 z (m.trans _ hy hz)).mp hz
      exact ⟨u,p,q,k,l,by rw [ih u hu (first_lower k) v hv b]⟩
    · rintro ⟨u,p,q,k,l,rfl⟩
      have hu := fst_in m.trans (m.trans _ ht k)
      have hq := snd_in m.trans (m.trans _ ha l)
      have hp := snd_in m.trans (m.trans _ ht k)
      obtain ⟨v,hv,w⟩ := h.2 _ hu _ hp k
      rw [← ih u hu (first_lower k) _ hv w]
      exact (h.1 _ (m.ordered hv hq)).mpr ⟨u,hu,p,hp,q,hq,v,hv,k,l,w,rfl⟩
  · intro t ht f hf ih
    have eq (z : Z) : z ∈ act A t ↔ Occurs M A f t z := by
      rw [mem_act]
      constructor
      · rintro ⟨u,p,q,k,l,rfl⟩
        have hu := fst_in m.trans (m.trans _ ht k)
        obtain ⟨hv,w⟩ := ih u hu (first_lower k)
        exact ⟨u,hu,p,snd_in m.trans (m.trans _ ht k),q,snd_in m.trans (m.trans _ ha l),
          _,hv,k,l,(w _ hv).mpr rfl,rfl⟩
      · rintro ⟨u,hu,p,_,q,_,v,hv,k,l,b,rfl⟩
        exact ⟨u,p,q,k,l,by rw [((ih u hu (first_lower k)).2 v hv).mp b]⟩
    refine ⟨?_,(fun z _ => eq z),fun u hu _ _ h => ?_⟩
    case refine_2 =>
      obtain ⟨a,w⟩ := ih u hu (first_lower h)
      exact ⟨_,a,(w _ a).mpr rfl⟩
    have e : act A t = (prod (coords f) (coords A)).sep (Occurs M A f t) := by
      ext z
      rw [mem_sep,eq]
      refine (and_iff_right_of_imp ?_).symm
      rintro ⟨u,_,p,_,q,_,v,_,_,l,b,rfl⟩
      exact pair_mem_prod.mpr ⟨(components b).2,(components l).2⟩
    rw [e]
    let v : Fin 3 → Z := ![A,f,t]
    have hv : InModel M v := by intro i; fin_cases i; exact ha; exact hf; exact ht
    have o : Expressible (fun W (w : Option (Fin 3) → Z) =>
        Occurs W (w (some 0)) (w (some 1)) (w (some 2)) (w none)) := by
      unfold Occurs; firstOrder
    exact o.sep m (m.product (coords_mem m hf) (coords_mem m ha)) v hv
end
end UniversalDet.Forcing
