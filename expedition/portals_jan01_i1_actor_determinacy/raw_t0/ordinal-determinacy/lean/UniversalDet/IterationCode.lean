import UniversalDet.IterationMaster

/-!
Finite pure formulas constructing the actual membership tables for raw
merges in the ground. The column values in these tables are *names*.
-/

namespace UniversalDet.Iteration.Code
open ZFSet
noncomputable section

variable {ι : Type} {W P F O E J U H B Q : Z}

def either (l r : Form ι) : Form ι := .neg (.conj (.neg l) (.neg r))

theorem sat_either (v : ι → Z) (l r : Form ι) :
    Holds W (either l r) v ↔ Holds W l v ∨ Holds W r v := by
  simp only [Holds,either,Form.sat]
  tauto

def entry (s j a t e : ι) : Form ι :=
  .ex (.conj (.ordered (some s) (some j) none)
    (.ex (.conj (.ordered (some (some a)) (some (some t)) none)
      (.link (some none) none (some (some e))))))

theorem sat_entry (m : ModelsZF W) (v : ι → Z) (s j a t e : ι)
    (he : v e ∈ W) :
    Holds W (entry s j a t e) v ↔ pair (pair (v s) (v j)) (pair (v a) (v t)) ∈ v e := by
  simp only [Holds,entry,Form.sat]
  constructor
  · rintro ⟨x,hx,h,y,hy,g,link⟩
    have ex : x = pair (v s) (v j) :=
      (Form.sat_ordered m.trans _ (bindVar x v) (some s) (some j) none hx).mp h
    have ey : y = pair (v a) (v t) :=
      (Form.sat_ordered m.trans _ (bindVar y (bindVar x v)) (some (some a))
        (some (some t)) none hy).mp g
    rw [← ex,← ey]
    exact (Form.sat_link m.trans _ (bindVar y (bindVar x v)) (some none) none
      (some (some e)) he).mp link
  · intro h
    have hxy := m.trans _ he h
    have hx := fst_in m.trans hxy
    have hy := snd_in m.trans hxy
    let u := bindVar (pair (v s) (v j)) v
    let z := bindVar (pair (v a) (v t)) u
    exact ⟨_,hx,(Form.sat_ordered m.trans _ u (some s) (some j) none hx).mpr rfl,
      _,hy,(Form.sat_ordered m.trans _ z (some (some a)) (some (some t)) none hy).mpr rfl,
      (Form.sat_link m.trans _ z (some none) none (some (some e)) he).mpr h⟩

def Trigger (P F O E j r t : Z) : Prop :=
  ∃ s ∈ P, pair r s ∈ O ∧ ∃ p ∈ P, pair s p ∈ F ∧
    ∃ a ∈ P, pair r a ∈ O ∧ pair (pair p j) (pair a t) ∈ E

def trigger (P F O E j r t : ι) : Form ι :=
  .under P (.conj (.link (some r) none (some O))
    (.under (some P) (.conj (.link (some none) none (some (some F)))
      (.under (some (some P))
        (.conj (.link (some (some (some r))) none (some (some (some O))))
          (entry (some none) (some (some (some j))) none
            (some (some (some t))) (some (some (some E)))))))))

theorem sat_trigger (m : ModelsZF W) (v : ι → Z) (P F O E j r t : ι)
    (hp : v P ∈ W) (hf : v F ∈ W) (ho : v O ∈ W) (he : v E ∈ W) :
    Holds W (trigger P F O E j r t) v ↔ Trigger (v P) (v F) (v O) (v E) (v j) (v r) (v t) := by
  unfold Holds Trigger trigger
  rw [Form.sat_under m.trans _ v _ _ hp]
  apply exists_congr
  intro s
  apply and_congr_right
  intro _
  rw [Form.sat,Form.sat_link m.trans _ (bindVar s v) (some r) none (some O) ho,
    Form.sat_under m.trans _ (bindVar s v) (some P) _ hp]
  apply and_congr Iff.rfl
  apply exists_congr
  intro p
  apply and_congr_right
  intro _
  let a := bindVar p (bindVar s v)
  rw [Form.sat,Form.sat_link m.trans _ a (some none) none (some (some F)) hf,
    Form.sat_under m.trans _ a (some (some P)) _ hp]
  apply and_congr Iff.rfl
  apply exists_congr
  intro b
  apply and_congr_right
  intro _
  let z := bindVar b a
  rw [Form.sat]
  exact and_congr (Form.sat_link m.trans _ z (some (some (some r))) none
      (some (some (some O))) ho)
    (sat_entry m z (some none) (some (some (some j))) none (some (some (some t)))
      (some (some (some E))) he)

/-- The table is on ((coordinate, label condition), (argument, value name)).
H records membership in each prefix. -/
def branch (P F O E H B Q j r t : Z) : Prop :=
  (j ∈ B ∧ pair (pair Q j) (pair r t) ∈ E) ∨
  (j ∉ B ∧ pair j r ∈ H ∧ Trigger P F O E j r t)

def branchFormula (P F O E H B Q j r t : ι) : Form ι :=
  either (.conj (.mem j B) (entry Q j r t E))
    (.conj (.neg (.mem j B)) (.conj (.link j r H) (trigger P F O E j r t)))

theorem sat_branch (m : ModelsZF W) (v : ι → Z) (P F O E H B Q j r t : ι)
    (hp : v P ∈ W) (hf : v F ∈ W) (ho : v O ∈ W) (he : v E ∈ W) (hh : v H ∈ W) :
    Holds W (branchFormula P F O E H B Q j r t) v ↔
      branch (v P) (v F) (v O) (v E) (v H) (v B) (v Q) (v j) (v r) (v t) := by
  rw [branchFormula,sat_either]
  exact or_congr (and_congr Iff.rfl (sat_entry m v Q j r t E he))
    (and_congr Iff.rfl (and_congr (Form.sat_link m.trans _ v j r H hh)
      (sat_trigger m v P F O E j r t hp hf ho he)))

def table (W J P U F O E H B Q : Z) : Z :=
  filterPairs (prod (prod J P) U) fun z t =>
    ∃ j ∈ W, ∃ r ∈ W, z = pair j r ∧ branch P F O E H B Q j r t

theorem table_mem (m : ModelsZF W) (hj : J ∈ W) (hp : P ∈ W) (hu : U ∈ W)
    (hf : F ∈ W) (ho : O ∈ W) (he : E ∈ W) (hh : H ∈ W)
    (hb : B ∈ W) (hq : Q ∈ W) :
    table W J P U F O E H B Q ∈ W := by
  let v : Fin 7 → Z := ![P,F,O,E,H,B,Q]
  have hv : InModel W v := by
    intro i
    fin_cases i
    · exact hp
    · exact hf
    · exact ho
    · exact he
    · exact hh
    · exact hb
    · exact hq
  let k := fun i : Fin 7 => some (some (some (some (some i))))
  apply m.filter (m.product (m.product hj hp) hu) _ v hv
    (.ex (.ex (.conj (.ordered (some none) none (some (some (some none))))
      (branchFormula (k 0) (k 1) (k 2) (k 3) (k 4) (k 5) (k 6)
        (some none) none (some (some none))))))
  intro z hz t _ u _
  simp only [Holds,Form.sat]
  apply exists_congr
  intro j
  apply and_congr_right
  intro _
  apply exists_congr
  intro r
  apply and_congr_right
  intro _
  let a := bindVar r (bindVar j (bindVar t (bindVar z (bindVar u v))))
  exact and_congr (Form.sat_ordered m.trans _ a (some none) none (some (some (some none))) hz)
    (sat_branch m a (k 0) (k 1) (k 2) (k 3) (k 4) (k 5) (k 6)
      (some none) none (some (some none)) hp hf ho he hh)

theorem table_entry (m : ModelsZF W) (hj : J ∈ W) (hp : P ∈ W)
    {j r t : Z} (hjj : j ∈ J) (hr : r ∈ P) :
    pair (pair j r) t ∈ table W J P U F O E H B Q ↔
      t ∈ U ∧ branch P F O E H B Q j r t := by
  rw [table,pair_filterPairs]
  constructor
  · rintro ⟨h,j',_,r',_,he,hb⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp he
    exact ⟨(pair_mem_prod.mp h).2,hb⟩
  · rintro ⟨ht,hb⟩
    exact ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨hjj,hr⟩,ht⟩,
      j,m.trans _ hj hjj,r,m.trans _ hp hr,rfl,hb⟩

end
end UniversalDet.Iteration.Code

namespace UniversalDet.Iteration.Frame
open ZFSet Code
noncomputable section

variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D : Z}
    {b : Ord} {q : P} {F : Set (P × P)} {C : Coding D T}

def Flat (C : Coding D T) (N : Z) (v : Plan Ord P Z Z) : Prop :=
  ∀ j < T.endPt, ∀ a x y,
    pair (pair j.toZFSet (C.code a)) (pair x y) ∈ N ↔ (a,x,y) ∈ v j

/-- First-order ground encodings of the bounded order and the label
matrix. The interpretation of ground membership uses a flat graph, so
there is no closure hypothesis for merged plans. -/
structure Alphabet (C : Coding D T) where
  E : Z
  O : Z
  H : Z
  U : Z
  entries : E ∈ D
  order : O ∈ D
  fixed : H ∈ D
  terms : U ∈ D
  height : T.endPt.toZFSet ∈ D
  contains : ∀ p, C.code p ∈ C.poset
  token : ∀ p j, j < T.endPt → ∀ a x y, (a,x,y) ∈ T.read p j → pair x y ∈ U
  matrix : ∀ p j, j < T.endPt → ∀ a x y,
    pair (pair (C.code p) j.toZFSet) (pair (C.code a) (pair x y)) ∈ E ↔
      (a,x,y) ∈ T.read p j
  le : ∀ p q, pair (C.code p) (C.code q) ∈ O ↔ p ≤ q
  self : ∀ j, j < T.endPt → ∀ p, pair j.toZFSet (C.code p) ∈ H ↔ T.proj j p = p
  decode : ∀ v, (∃ N ∈ D, Flat C N v) → C.ground v

/-- Exact graph after projecting the guards. This assertion is a
condition on data in D and is independent of any generic. -/
def GateCode (C : Coding D T) (b : Ord) (F : Set (P × P)) (G : Z) : Prop :=
  ∀ s p, pair (C.code s) (C.code p) ∈ G ↔ ∃ t, T.proj b t = s ∧ (t,p) ∈ F

theorem guarded_code (a : Alphabet C) {G : Z} (gate : GateCode C b F G)
    {j : Ord} (hj : j < T.endPt) (r : P) (x y : Z) :
    (pair j.toZFSet (C.code r) ∈ a.H ∧
      Trigger C.poset G a.O a.E j.toZFSet (C.code r) (pair x y)) ↔
    (r,x,y) ∈ T.guarded b F j := by
  rw [a.self j hj r]
  constructor
  · rintro ⟨hfix,s,hs,hrs,p,hp,hsp,e,he,hre,hep⟩
    obtain ⟨s',rfl⟩ := C.range s hs
    obtain ⟨p',rfl⟩ := C.range p hp
    obtain ⟨e',rfl⟩ := C.range e he
    obtain ⟨t,ht,hpt⟩ := (gate s' p').mp hsp
    exact ⟨hfix,t,p',hpt,ht.symm ▸ (a.le r s').mp hrs,e',
      (a.matrix p' j hj e' x y).mp hep,(a.le r e').mp hre⟩
  · rintro ⟨hfix,t,p,hpt,hrs,e,hep,hre⟩
    exact ⟨hfix,_,a.contains (T.proj b t),(a.le _ _).mpr hrs,_,a.contains p,
      (gate _ _).mpr ⟨t,rfl,hpt⟩,_,a.contains e,(a.le _ _).mpr hre,
      (a.matrix p j hj e x y).mpr hep⟩

theorem merge_ground (m : ModelsZF D) (a : Alphabet C) (hb : b ≤ T.endPt)
    {G : Z} (hG : G ∈ D) (gate : GateCode C b F G) :
    C.ground (T.merge b q F) := by
  have hbd : b.toZFSet ∈ D := by
    rcases hb.eq_or_lt with he|he
    · rw [he]
      exact a.height
    · exact m.trans _ a.height (Ordinal.toZFSet_mem_toZFSet_iff.mpr he)
  have hqd := m.trans _ C.known (a.contains q)
  apply a.decode
  refine ⟨_,table_mem m a.height C.known a.terms hG a.order a.entries a.fixed hbd hqd,?_⟩
  intro j hj r x y
  rw [table_entry m a.height C.known (Ordinal.toZFSet_mem_toZFSet_iff.mpr hj) (a.contains r),
    branch,Ordinal.toZFSet_mem_toZFSet_iff,a.matrix q j hj r x y,
    guarded_code a gate hj r x y]
  by_cases hl : j < b
  · rw [merge,ite_eq_left hl,or_iff_left (fun h => h.1 hl),and_iff_right hl]
    exact ⟨And.right,fun h => ⟨a.token q j hj r x y h,h⟩⟩
  · rw [merge,ite_eq_right hl,or_iff_right (fun h => hl h.1),and_iff_right hl]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨_,_,p,_,_,e,he,_⟩ := h
    exact a.token p j hj e x y he

theorem code_injective (A : T.Presentation) (a : Alphabet C) : Function.Injective C.code := by
  intro p r e
  have eq : T.proj T.endPt p = T.proj T.endPt r := by
    apply A.restrict le_rfl le_rfl
    intro j hj
    ext ⟨u,x,y⟩
    rw [← a.matrix _ _ hj,← a.matrix _ _ hj,e]
  rwa [A.last,A.last] at eq

/-- The graph of the tagged embedding itself provides projected guards.
Filtering by prefix membership avoids assumptions on its other entries. -/
theorem image_code (A : T.Presentation) (m : ModelsZF D) (a : Alphabet C)
    {φ : P → P} {c : Ord} (hb : b < T.endPt) (tbl : MasterTable C b c φ) :
    ∃ G ∈ D, GateCode C b (imageGuards φ) G := by
  have hBD := m.trans _ a.height (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb)
  let v : Fin 2 → Z := ![b.toZFSet,a.H]
  have hv : InModel D v := by
    intro i
    fin_cases i
    · exact hBD
    · exact a.fixed
  let k := fun i : Fin 2 => some (some (some i))
  have hin : filterPairs tbl.table (fun s _ => pair b.toZFSet s ∈ a.H) ∈ D := by
    apply m.filter tbl.mem _ v hv (.link (k 0) (some none) (k 1))
    intro x _ y _ z _
    exact Form.sat_link m.trans _ (bindVar y (bindVar x (bindVar z v)))
      (k 0) (some none) (k 1) a.fixed
  refine ⟨_,hin,?_⟩
  intro s p
  rw [pair_filterPairs,a.self _ hb]
  constructor
  · rintro ⟨he,hfix⟩
    have h := tbl.covers s
    rw [hfix] at h
    exact ⟨s,hfix,code_injective A a (isFunc_unique tbl.graph h he)⟩
  · rintro ⟨t,rfl,hφ⟩
    change φ t = p at hφ
    subst p
    exact ⟨tbl.covers t,proj_proj A le_rfl hb.le t⟩

theorem splice_ground (m : ModelsZF D) (a : Alphabet C) (hb : b ≤ T.endPt)
    (s p : P) : C.ground (T.splice b s p) := by
  have hbd : b.toZFSet ∈ D := by
    rcases hb.eq_or_lt with he|he
    · rw [he]
      exact a.height
    · exact m.trans _ a.height (Ordinal.toZFSet_mem_toZFSet_iff.mpr he)
  let v : Fin 4 → Z := ![b.toZFSet,C.code s,C.code p,a.E]
  have hv : InModel D v := by
    intro i
    fin_cases i
    · exact hbd
    · exact m.trans _ C.known (a.contains s)
    · exact m.trans _ C.known (a.contains p)
    · exact a.entries
  let k := fun i : Fin 4 => some (some (some (some (some i))))
  let loc := fun i : Fin 4 => entry (k i) (some none) none (some (some none)) (k 3)
  let E := fun (u j r t : Z) => pair (pair u j) (pair r t) ∈ a.E
  let pred := fun z t : Z => ∃ j ∈ D, ∃ r ∈ D, z = pair j r ∧
    ((j ∈ b.toZFSet ∧ E (C.code s) j r t) ∨ (j ∉ b.toZFSet ∧ E (C.code p) j r t))
  have hin : filterPairs (prod (prod T.endPt.toZFSet C.poset) a.U) pred ∈ D := by
    apply m.filter (m.product (m.product a.height C.known) a.terms) _ v hv
      (.ex (.ex (.conj (.ordered (some none) none (some (some (some none))))
        (either (.conj (.mem (some none) (k 0)) (loc 1))
          (.conj (.neg (.mem (some none) (k 0))) (loc 2))))))
    intro z hz t _ u _
    simp only [Holds,Form.sat]
    apply exists_congr
    intro j
    apply and_congr_right
    intro _
    apply exists_congr
    intro r
    apply and_congr_right
    intro _
    let w := bindVar r (bindVar j (bindVar t (bindVar z (bindVar u v))))
    apply and_congr (Form.sat_ordered m.trans _ w (some none) none (some (some (some none))) hz)
    apply (sat_either w _ _).trans
    exact or_congr
      (and_congr Iff.rfl (sat_entry m w (k 1) (some none) none (some (some none)) (k 3) a.entries))
      (and_congr Iff.rfl (sat_entry m w (k 2) (some none) none (some (some none)) (k 3) a.entries))
  apply a.decode
  refine ⟨_,hin,?_⟩
  intro j hj r x y
  have hjm := Ordinal.toZFSet_mem_toZFSet_iff.mpr hj
  have hr := a.contains r
  rw [pair_filterPairs]
  constructor
  · rintro ⟨_,j',_,r',_,eq,hh⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    rcases hh with h|h
    · rw [splice,ite_eq_left (Ordinal.toZFSet_mem_toZFSet_iff.mp h.1)]
      exact (a.matrix s _ hj r x y).mp h.2
    · rw [splice,ite_eq_right (mt Ordinal.toZFSet_mem_toZFSet_iff.mpr h.1)]
      exact (a.matrix p _ hj r x y).mp h.2
  · intro he
    have tok : pair x y ∈ a.U := by
      rw [splice] at he
      split at he
      · exact a.token s _ hj _ _ _ he
      · exact a.token p _ hj _ _ _ he
    refine ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨hjm,hr⟩,tok⟩,
      _,m.trans _ a.height hjm,_,m.trans _ C.known hr,rfl,?_⟩
    rw [splice] at he
    split at he
    next h => exact Or.inl ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr h,(a.matrix s _ hj r x y).mpr he⟩
    next h => exact Or.inr ⟨mt Ordinal.toZFSet_mem_toZFSet_iff.mp h,(a.matrix p _ hj r x y).mpr he⟩

end
end UniversalDet.Iteration.Frame
