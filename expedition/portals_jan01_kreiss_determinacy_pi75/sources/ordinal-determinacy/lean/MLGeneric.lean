import MLAction

/-! Generic words and positive name tables over the internal tree. -/
namespace UniversalDet.MitchellChoice.Tri
noncomputable section
open ZFSet Forcing Iteration TA Search.Code
variable {T : Rule} {M t K I J X Y Z₀ g h L s : Z}

abbrev TreeGen (M K g : Z) := Generic M (nodes M K) (order M K) g

theorem move_image (m : ModelsZF M) (o : K.IsOrdinal) (hk : K ∈ M)
    (ht : t ∈ M) (c : Coded T) (u : LocalRule T M t K) (gen : TreeGen M K g) :
    ∃ h, TreeGen M K h ∧ extension M h = extension M g ∧
      (∀ p ∈ g, ∃ q ∈ h, pair p q ∈ action T M K t) ∧
      (∀ q ∈ h, ∃ p ∈ g, pair p q ∈ action T M K t) := by
  have f := automatic m o hk ht (coded_back c) (local_back u)
    (L := ∅) (fun p hp => (notMem_empty p hp).elim)
  have x := nodes_mem m hk
  have y := action_mem m hk ht (coded_back c)
  refine ⟨_,f.generic m x y gen,invariant m x y f (fun {_} z => gen.cond _ z),?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,b⟩ := f.onto _ (gen.cond _ hp)
    exact ⟨q,mem_sep.mpr ⟨hq,p,hp,b⟩,swap b⟩
  intro q hq
  obtain ⟨_,p,hp,b⟩ := mem_sep.mp hq
  exact ⟨p,hp,swap b⟩

theorem through_stem (o : K.IsOrdinal) (gen : TreeGen M K g)
    (old : pair s X ∈ g) (early : ∀ i ∈ s, ∀ x ∈ M, ∀ y ∈ M, ¬ T M t i x y)
    (f : ∀ p ∈ g, ∃ q ∈ h, pair p q ∈ action T M K t)
    (m : ModelsZF M) (hk : K ∈ M) (ht : t ∈ M) (c : Coded T) (u : LocalRule T M t K) :
    pair s X ∈ h := by
  have a := gen.cond _ old
  obtain ⟨_,hx,_⟩ := (node o).mp a
  have b : pair (pair s X) (pair s X) ∈ action T M K t := by
    apply (stepAction o a a).mpr
    refine ⟨rfl,fun i hi => ?_⟩
    exact ⟨fun q => ⟨fun _ => early i hi X hx X hx,fun _ => q⟩,
      fun q => q.mpr (early i hi X hx X hx)⟩
  obtain ⟨q,hq,k⟩ := f _ old
  exact ((fn m o hk ht c u).2 _ a).unique k b ▸ hq

def word (K g : Z) :=
  K.sep fun i => ∃ p ∈ g, ∃ j ∈ K, ∃ x ∈ K.powerset, p = pair j x ∧ i ∈ x

theorem read_word (o : K.IsOrdinal) (gen : TreeGen M K g) (p : pair I X ∈ g) :
    Agree I (word K g) X := by
  obtain ⟨hi,_,s⟩ := (node o).mp (gen.cond _ p)
  intro i hit
  rw [word,mem_sep,and_iff_right (o.isTransitive _ hi hit)]
  constructor
  · rintro ⟨_,q,j,_,y,_,rfl,r⟩
    obtain ⟨_,_,d⟩ := (node o).mp (gen.cond _ q)
    obtain ⟨z,hz,k,b⟩ := gen.directed _ p _ q
    obtain ⟨_,_,rfl⟩ := parts (gen.cond _ hz)
    have l := ((stepOrder o (gen.cond _ hz) (gen.cond _ p)).mp k).2
    have w := ((stepOrder o (gen.cond _ hz) (gen.cond _ q)).mp b).2
    exact (l i hit).mp ((w i (d r)).mpr r)
  exact fun a => ⟨_,p,I,hi,X,mem_powerset.mpr (fun _ k => o.isTransitive _ hi (s k)),rfl,a⟩

theorem word_mem (m : ModelsZF M) (o : K.IsOrdinal) (hk : K ∈ M)
    (gen : TreeGen M K g) : word K g ∈ extension M g := by
  have b : Base M (nodes M K) (order M K) := ⟨m,ground m hk o⟩
  have u := b.ground gen hk
  have v := b.generic_mem gen
  have e : Expressible (fun N (r : Option (Fin 2) → Z) =>
      ∃ p ∈ r (some 0), ∃ j ∈ r (some 1), ∃ x ∈ N, p = pair j x ∧ r none ∈ x) := by
    firstOrder
  have w := e.sep (b.zf gen) u ![g,K] (by intro i; fin_cases i; exact v; exact u)
  convert w using 1
  ext i
  rw [word,mem_sep,mem_sep]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨_,p,j,hj,x,_,rfl,hx⟩
    have h := (node o).mp (gen.cond _ p)
    exact ⟨_,p,j,hj,x,b.ground gen h.2.1,rfl,hx⟩
  rintro ⟨_,p,j,hj,x,_,rfl,hx⟩
  have h := (node o).mp (gen.cond _ p)
  exact ⟨_,p,j,hj,x,mem_powerset.mpr (fun _ a => o.isTransitive _ hj (h.2.2 a)),rfl,hx⟩

def read (K g L : Z) := K.sep fun i => ∃ p ∈ g, pair i p ∈ L

/-- Positive tests suffice. No uniform selection of deciding conditions. -/
theorem table {κ : Ord} {P R p : Z} (b : Base M P R) (top : IsTop P R p)
    (gen : Generic M P R g) (hk : κ.toZFSet ∈ M) (hx : X ∈ extension M g)
    (s : X ⊆ κ.toZFSet) :
    ∃ L ∈ M, L ⊆ prod κ.toZFSet P ∧ read κ.toZFSet g L = X := by
  have m := b.model
  have d := b.point top.1
  let F := fun a => check p a
  have all (x : Z) (h : x ∈ κ.toZFSet) : F x ∈ M ∧ Checks M p x (F x) := by
    obtain ⟨i,_,rfl⟩ := Ordinal.mem_toZFSet_iff.mp h
    exact checks_ord m d (m.trans _ hk h)
  have h : Expressible (fun V (r : Option (Option (Fin 1)) → Z) =>
      Checks V (r (some (some 0))) (r (some none)) (r none)) := by
    unfold Checks Collects
    firstOrder
  have z := image_in m hk ![p] (by intro i; fin_cases i; exact d) h F (fun x hx => (all x hx).1)
    (fun x hx y _ => ⟨fun k => Checks.correct k |>.symm,fun k => k ▸ (all x hx).2⟩)
  have bound : ∀ y ∈ X, ∃ a ∈ ZFSet.range (fun i : κ.toZFSet => F i.val), val g a = y := by
    intro y hy
    exact ⟨F y,mem_range.mpr ⟨⟨y,s hy⟩,rfl⟩,val_check (top.member gen) y⟩
  obtain ⟨a,ha,sub,eq⟩ := b.collect gen z (Expressible.member none (some 0))
    (fun _ : Fin 1 => X) (fun _ => hx) bound (fun _ _ => Iff.rfl)
  let L := filterPairs (prod κ.toZFSet P) fun i q => ∃ y ∈ M, Checks M p i y ∧ pair y q ∈ a
  have code : Definable (α := Fin 2) (fun N v i q => ∃ y ∈ N,
      Checks N (v 0) i y ∧ pair y q ∈ v 1) := by
    intro α f i q
    unfold Checks Collects
    firstOrder
  have mem : L ∈ M := internal_pairs m (m.product hk b.order.conditions) (@code)
    (v := ![p,a]) (by intro i; fin_cases i; exact d; exact ha)
  refine ⟨L,mem,by unfold L filterPairs; exact sep_subset,?_⟩
  ext i
  rw [read,mem_sep,← eq,mem_val]
  constructor
  · rintro ⟨_,q,hq,l⟩
    obtain ⟨_,y,_,u,k⟩ := pair_filterPairs.mp l
    exact ⟨y,q,hq,k,u.correct.symm ▸ val_check (top.member gen) i⟩
  rintro ⟨y,q,hq,k,rfl⟩
  obtain ⟨u,v⟩ := pair_mem_prod.mp (sub k)
  obtain ⟨⟨i,hi⟩,rfl⟩ := mem_range.mp u
  have e : val g (F i) = i := val_check (top.member gen) i
  change val g (F i) ∈ κ.toZFSet ∧ _
  rw [e]
  exact ⟨hi,q,hq,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hi,v⟩,_,(all _ hi).1,(all _ hi).2,k⟩⟩

#print axioms move_image
#print axioms word_mem
#print axioms table
end
end UniversalDet.MitchellChoice.Tri
