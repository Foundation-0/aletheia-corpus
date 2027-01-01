import UniversalDet.IterationLift

/-! Checked names and the action of the lift on ground ordinals.
The check pair uses an arbitrary fixed member of the smaller filter.
Its image is a member of the larger filter by the master condition. -/
namespace UniversalDet.Iteration
open ZFSet
noncomputable section
variable {M N W G t p X Y A B : Z} {j : Z → Z} {S : Z → Prop}

def check (p X : Z) : Z :=
  ZFSet.range fun a : X => pair (check p a.val) p
termination_by X.rank
decreasing_by exact rank_lt_of_mem a.property

theorem mem_check : t ∈ check p X ↔ ∃ x ∈ X, t = pair (check p x) p := by
  rw [check,mem_range]
  exact ⟨fun ⟨a,he⟩ => ⟨_,a.property,he.symm⟩,fun ⟨x,hx,he⟩ => ⟨⟨x,hx⟩,he.symm⟩⟩

theorem val_check (hp : p ∈ G) (x : Z) : val G (check p x) = x := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    ext y
    rw [mem_val]
    constructor
    · rintro ⟨t,q,_,he,rfl⟩
      obtain ⟨z,hz,h⟩ := mem_check.mp he
      obtain ⟨rfl,rfl⟩ := pair_inj.mp h
      rwa [ih _ hz]
    · intro hy
      exact ⟨_,p,hp,mem_check.mpr ⟨_,hy,rfl⟩,ih _ hy⟩

def Collects (M p F A B : Z) : Prop :=
  (∀ x ∈ A, ∃ y ∈ M, pair x y ∈ F ∧ pair y p ∈ B) ∧
  (∀ z ∈ B, ∃ x ∈ A, ∃ y ∈ M, pair x y ∈ F ∧ z = pair y p)

def Checks (M p X Y : Z) : Prop :=
  (∀ x ∈ X, ∀ z ∈ x, z ∈ X) ∧ ∃ f ∈ M, Collects M p f X Y ∧
    (∀ a ∈ X, ∀ b ∈ M, pair a b ∈ f → Collects M p f a b)

theorem Checks.correct (h : Checks M p X Y) : Y = check p X := by
  obtain ⟨tr,f,_,hc,hf⟩ := h
  suffices ∀ A B : Z, A ⊆ X → Collects M p f A B → B = check p A from this X Y (fun _ hn => hn) hc
  intro A
  induction A using ZFSet.inductionOn with
  | _ A ih =>
    intro B ha hb
    have eq : ∀ x ∈ A, ∀ y ∈ M, pair x y ∈ f → y = check p x := by
      intro x hx y hy hxy
      exact ih x hx _ (fun z hz => tr x (ha hx) z hz) (hf x (ha hx) y hy hxy)
    ext z
    rw [mem_check]
    constructor
    · intro hz
      obtain ⟨x,hx,y,hy,hxy,rfl⟩ := hb.2 z hz
      exact ⟨x,hx,by rw [eq x hx y hy hxy]⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨y,hy,hxy,hey⟩ := hb.1 x hx
      rwa [← eq x hx y hy hxy]

theorem Checks.build (tr : X.IsTransitive) (h : graphOn X (check p) ∈ M)
    (map : ∀ a ∈ X, check p a ∈ M) : Checks M p X (check p X) := by
  have col : ∀ A : Z, A ⊆ X → Collects M p (graphOn X (check p)) A (check p A) := by
    intro A ha
    constructor
    · intro x hx
      exact ⟨_,map _ (ha hx),pair_graphOn.mpr ⟨ha hx,rfl⟩,mem_check.mpr ⟨x,hx,rfl⟩⟩
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_check.mp hz
      exact ⟨x,hx,_,map _ (ha hx),pair_graphOn.mpr ⟨ha hx,rfl⟩,rfl⟩
  refine ⟨fun x hx _ hz => tr x hx hz,_,h,col X (fun _ hn => hn),?_⟩
  intro a ha b _ he
  rw [(pair_graphOn.mp he).2]
  exact col a (tr _ ha)

/-- A form of Replacement that directly constructs a coded range. -/
theorem image_in {n : ℕ} (m : ModelsZF M) (hX : X ∈ M) (v : Fin n → Z)
    (hv : InModel M v) {P : Z → (Option (Option (Fin n)) → Z) → Prop}
    (e : Expressible P) (f : Z → Z) (inside : ∀ x ∈ X, f x ∈ M)
    (rep : ∀ x ∈ X, ∀ y ∈ M, P M (bindVar y (bindVar x v)) ↔ f x = y) :
    ZFSet.range (fun i : X => f i.val) ∈ M := by
  obtain ⟨p,hp⟩ := e
  have h : ∀ x ∈ X, ∀ y ∈ M, Holds M p (bindVar y (bindVar x v)) ↔ f x = y := by
    intro x hx y hy
    exact (hp M m.trans _ _ (Limit.in_bind hy (Limit.in_bind (m.trans _ hX hx) hv))).trans
      (rep x hx y hy)
  have total : ∀ x ∈ X, ∃! y, y ∈ M ∧ Holds M p (bindVar y (bindVar x v)) := by
    intro x hx
    exact ⟨_,⟨inside x hx,(h x hx _ (inside x hx)).mpr rfl⟩,
      fun y hy => ((h x hx y hy.1).mp hy.2).symm⟩
  obtain ⟨b,hb,iffb⟩ := m.repl n p v hv X hX total
  have eq : ZFSet.range (fun i : X => f i.val) = b := by
    ext y
    rw [mem_range,iffb]
    constructor
    · rintro ⟨i,rfl⟩
      have hi := inside _ i.property
      exact ⟨hi,i.val,i.property,(h _ i.property _ hi).mpr rfl⟩
    · rintro ⟨hy,x,hx,he⟩
      exact ⟨⟨x,hx⟩,(h x hx y hy).mp he⟩
  rwa [eq]

theorem checks_ord (m : ModelsZF M) (hp : p ∈ M) {a : Ord} (ha : a.toZFSet ∈ M) :
    check p a.toZFSet ∈ M ∧ Checks M p a.toZFSet (check p a.toZFSet) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    have hs : ∀ x ∈ a.toZFSet, check p x ∈ M ∧ Checks M p x (check p x) := by
      intro x hx
      obtain ⟨b,hb,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
      exact ih b hb (m.trans _ ha hx)
    let v := fun _ : Fin 1 => p
    let k : Option (Option (Fin 1)) := some (some 0)
    have z : Expressible (fun V (r : Option (Option (Fin 1)) → Z) =>
        ∃ y ∈ V, Checks V (r k) (r (some none)) y ∧ r none = pair y (r k)) := by
      unfold Checks Collects
      firstOrder
    have g : Expressible (fun V (r : Option (Option (Fin 1)) → Z) =>
        ∃ y ∈ V, Checks V (r k) (r (some none)) y ∧ r none = pair (r (some none)) y) := by
      unfold Checks Collects
      firstOrder
    constructor
    · rw [check]
      apply image_in m ha v (fun _ => hp) z (fun x => pair (check p x) p)
        (fun x hx => m.ordered (hs x hx).1 hp)
      intro x hx y _
      constructor
      · rintro ⟨t,_,ht,eq⟩
        rw [← (show t = check p x from ht.correct)]
        exact eq.symm
      · intro he
        exact ⟨_,(hs x hx).1,(hs x hx).2,he.symm⟩
    · apply Checks.build (isOrdinal_toZFSet a).isTransitive _ (fun x hx => (hs x hx).1)
      apply image_in m ha v (fun _ => hp) g (fun x => pair x (check p x))
        (fun x hx => m.ordered (m.trans _ ha hx) (hs x hx).1)
      intro x hx y _
      constructor
      · rintro ⟨t,_,ht,eq⟩
        rw [← (show t = check p x from ht.correct)]
        exact eq.symm
      · intro he
        exact ⟨_,(hs x hx).1,(hs x hx).2,he.symm⟩

theorem map_check (e : Elementary S M N j) (m : ModelsZF M) (hn : N.IsTransitive)
    (hp : p ∈ M) {a : Ord} (ha : a.toZFSet ∈ M) :
    j (check p a.toZFSet) = check (j p) (j a.toZFSet) := by
  obtain ⟨hc,hc'⟩ := checks_ord m hp ha
  have z : Expressible (fun V (v : Fin 3 → Z) => Checks V (v 0) (v 1) (v 2)) := by
    unfold Checks Collects
    firstOrder
  let v := ![p,a.toZFSet,check p a.toZFSet]
  have hv : InModel M v := by
    intro i
    fin_cases i
    · exact hp
    · exact ha
    · exact hc
  exact Checks.correct ((z.transfer e m.trans hn v hv).mp hc')

theorem LiftData.ordinals {F : UniformForcing} {V U H : Z}
    (d : LiftData F M N V U G H j) (m : ModelsZF M) (hn : N.IsTransitive)
    (ne : G.Nonempty) {l : Z → Z} (com : ∀ t ∈ M, l (val G t) = val H (j t))
    (a : Ord) (ha : a.toZFSet ∈ M) : l a.toZFSet = j a.toZFSet := by
  obtain ⟨r,hr⟩ := ne
  have h := com _ (checks_ord m (d.small hr) ha).1
  rwa [val_check hr,map_check d.elem m hn (d.small hr) ha,val_check (d.hits r hr)] at h

theorem LiftData.moves {F : UniformForcing} {V U H : Z} {κ η : Ord}
    (d : LiftData F M N V U G H j) (m : ModelsZF M) (hn : N.IsTransitive)
    (ne : G.Nonempty) {l : Z → Z} (com : ∀ t ∈ M, l (val G t) = val H (j t))
    (hk : κ.toZFSet ∈ M) (jump : MovesPast j κ η) : MovesPast l κ η := by
  constructor
  · intro α hα
    exact (d.ordinals m hn ne com _ (m.trans _ hk
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr hα))).trans (jump.1 _ hα)
  · rw [d.ordinals m hn ne com _ hk]
    exact jump.2

end
end UniversalDet.Iteration
