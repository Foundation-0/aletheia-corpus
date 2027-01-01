import MLPattern

/-! Full pattern theorem when the binary tree is the final forcing.
    The truth assertion uses a fixed first-order definition of the
    family with an arbitrary finite environment from M. -/
namespace UniversalDet.MitchellChoice
noncomputable section
open ZFSet Forcing Iteration TA Search.Code Measure Tri
variable {M W P R p K F A B g h X L U : Z} {κ : Ord} {n : ℕ}

def NamedFamily (M W B : Z) :=
  ∃ n : ℕ, ∃ φ : Form (Option (Fin n)), ∃ v : Fin n → Z, InModel M v ∧
    ∀ u ∈ W, u ∈ B ↔ Holds W φ (bindVar u v)

theorem uniformGeneric (b : Base M P R) (top : IsTop P R p) :
    ∃ G ∈ M, ∀ g, Generic M P R g → val g G = g := by
  have m := b.model
  have hp := b.point top.1
  let C := coords (check p P)
  have hc : C ∈ M := coords_mem m (check_mem m hp b.order.conditions)
  let G := filterPairs (prod C P) fun y q => Trace Collects M p q y
  have code : Definable (α := Fin 1) (fun N v y q => Trace Collects N (v 0) q y) := by
    intro α f y q
    apply trace_code collects_code
  have z : G ∈ M := internal_pairs m (m.product hc b.order.conditions) (@code)
    (v := ![p]) (by intro i; fin_cases i; exact hp)
  refine ⟨G,z,?_⟩
  intro h hg
  ext x
  rw [mem_val]
  constructor
  · rintro ⟨y,q,hq,k,rfl⟩
    obtain ⟨u,v⟩ := pair_filterPairs.mp k
    obtain ⟨a,d⟩ := pair_mem_prod.mp u
    rw [(check_iff m hp (b.point d) (m.trans _ hc a)).mp v,val_check (top.member hg)]
    exact hq
  intro hx
  have a := hg.cond _ hx
  have mem : check p x ∈ C := (components (mem_check.mpr ⟨x,a,rfl⟩ :
    pair (check p x) p ∈ check p P)).1
  exact ⟨_,x,hx,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨mem,a⟩,
    (check_iff m hp (b.point a) (check_mem m hp (b.point a))).mpr rfl⟩,val_check (top.member hg) x⟩

theorem open_generic (b : Base M P R) (top : IsTop P R p) (gen : Generic M P R g)
    {α : Type} [Fintype α] {V : Z → Z → (α → Z) → Prop}
    (c : Expressible (fun N (v : Option α → Z) => V N (v none) (v ∘ some)))
    {v : α → Z} (hv : InModel M v) (hit : V (extension M g) g v) :
    ∃ q ∈ g, ∀ h, Generic M P R h → q ∈ h → V (extension M h) h v := by
  obtain ⟨G,hG,ev⟩ := uniformGeneric b top
  obtain ⟨φ,hφ⟩ := c
  let w := bindVar G (check p ∘ v)
  have hw : InModel M w := by
    have z : InModel M (check p ∘ v) := fun i => check_mem b.model (b.point top.1) (hv i)
    exact z.cons hG
  have e (h : Z) (hg : Generic M P R h) :
      V (extension M h) h v ↔ ∃ q ∈ h, forces M P R q φ w := by
    have eq : val h ∘ w = bindVar h v := by
      funext i
      cases i with
      | none => exact ev _ hg
      | some j => exact val_check (top.member hg) _
    have t := b.truth hg φ w hw
    rw [eq] at t
    have inc := b.ground hg
    have small : InModel (extension M h) v := fun i => inc (hv i)
    exact (hφ _ (b.zf hg).trans (fun _ => False) _
      (small.cons (b.generic_mem hg))).symm.trans t
  obtain ⟨q,hq,t⟩ := (e _ gen).mp hit
  exact ⟨q,hq,fun h hg a => (e h hg).mpr ⟨q,a,t⟩⟩

def Test (φ : Form (Option (Fin n))) (W g K F L : Z) (v : Fin n → Z) :=
  ∃ U ∈ W, Holds W φ (bindVar U v) ∧
    ∀ r ∈ K, (∃ p ∈ g, pair r p ∈ L) ↔
      ∃ E ∈ U, (∀ j ∈ E, j ∈ K) ∧ ∀ j ∈ K, j ∈ E ↔
        ∃ i ∈ K, First F r j i ∧ ∃ p ∈ g, ∃ a ∈ K, ∃ x ∈ W, p = pair a x ∧ i ∈ x

theorem test_iff (w : ModelsZF W) (o : K.IsOrdinal) (inc : M ⊆ W)
    (gen : TreeGen M K g) (hb : B ∈ W)
    {φ : Form (Option (Fin n))} {v : Fin n → Z}
    (defn : ∀ u ∈ W, u ∈ B ↔ Holds W φ (bindVar u v)) :
    Test φ W g K F L v ↔ Gives W K F B g L := by
  have eq (i : Z) : i ∈ word K g ↔ i ∈ K ∧
      ∃ p ∈ g, ∃ a ∈ K, ∃ x ∈ W, p = pair a x ∧ i ∈ x := by
    rw [word,mem_sep]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨_,p,j,hj,x,_,rfl,hx⟩
      exact ⟨_,p,j,hj,x,inc ((node o).mp (gen.cond _ p)).2.1,rfl,hx⟩
    rintro ⟨_,p,j,hj,x,_,rfl,hx⟩
    have z := ((node o).mp (gen.cond _ p)).2.2
    exact ⟨_,p,j,hj,x,mem_powerset.mpr (fun _ b => o.isTransitive _ hj (z b)),rfl,hx⟩
  have iffU (U : Z) (hu : U ∈ W) : Verdict K (lines W K F (word K g)) U (read K g L) ↔
      ∀ r ∈ K, (∃ p ∈ g, pair r p ∈ L) ↔
        ∃ E ∈ U, (∀ j ∈ E, j ∈ K) ∧ ∀ j ∈ K, j ∈ E ↔
          ∃ i ∈ K, First F r j i ∧ ∃ p ∈ g, ∃ a ∈ K, ∃ x ∈ W, p = pair a x ∧ i ∈ x := by
    unfold Verdict
    apply forall_congr'
    intro r
    apply forall_congr'
    intro hr
    rw [Tri.read,mem_sep,and_iff_right hr]
    apply iff_congr Iff.rfl
    apply exists_congr
    intro E
    apply and_congr_right
    intro he
    rw [lines,pair_filterPairs,pair_mem_prod,and_iff_right hr,mem_powers,and_iff_right (w.trans _ hu he)]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro j
    apply forall_congr'
    intro _
    apply iff_congr Iff.rfl
    constructor
    · rintro ⟨i,k,t⟩
      obtain ⟨a,b⟩ := (eq _).mp k
      exact ⟨i,a,t,b⟩
    rintro ⟨i,k,t,f⟩
    exact ⟨i,(eq _).mpr ⟨k,f⟩,t⟩
  constructor
  · rintro ⟨u,k,t,z⟩
    exact ⟨u,(defn u k).mpr t,(iffU u k).mpr z⟩
  rintro ⟨u,k,t⟩
  have e := w.trans _ hb k
  exact ⟨u,e,(defn u e).mp k,(iffU u e).mp t⟩

abbrev Args (n : ℕ) := Option (Option (Option (Fin n)))

def Inquiry (φ : Form (Option (Fin n))) (W g : Z) (v : Args n → Z) :=
  Test φ W g (v none) (v (some none)) (v (some (some none))) (v ∘ some ∘ some ∘ some)

theorem test_code (φ : Form (Option (Fin n))) :
    Expressible (fun W (v : Option (Args n) → Z) => Inquiry φ W (v none) (v ∘ some)) := by
  unfold Inquiry Test
  simp only [Function.comp_apply]
  apply Expressible.bound
  apply Expressible.conj
  · exact Limit.Down.code_one φ (some ∘ some ∘ some ∘ some ∘ some) none
  apply Expressible.boundedAll
  apply Expressible.iff
  · firstOrder
  apply Expressible.bounded
  apply Expressible.conj
  · firstOrder
  apply Expressible.boundedAll
  apply Expressible.iff
  · firstOrder
  apply Expressible.bounded
  apply Expressible.conj
  · apply first_code
  firstOrder

theorem pure_transfer (m : ModelsZF M) (hk : K ∈ M) (o : K.IsOrdinal) (pos : ∅ ∈ K)
    (hf : F ∈ M) (gen : TreeGen M K g)
    (hb : B ∈ extension M g) (fam : NamedFamily M (extension M g) B) :
    StemTransfer M (extension M g) K F B g := by
  have b : Base M (nodes M K) (Tri.order M K) := ⟨m,Tri.ground m hk o⟩
  obtain ⟨n,φ,v,hv,defn⟩ := fam
  intro L hl _ hit
  have e := test_iff (b.zf gen) o (b.ground gen) gen hb defn (L := L) (F := F)
  obtain ⟨p,hp,keep⟩ := open_generic b (top_node m o pos) gen (V := Inquiry φ)
    (test_code φ) (((hv.cons hl).cons hf).cons hk) (e.mpr hit)
  refine ⟨p,hp,?_⟩
  intro h hg same k
  have a := keep _ hg k
  rw [same] at a
  have inc := b.ground hg
  rw [same] at inc
  exact (test_iff (b.zf gen) o inc hg hb defn).mp a

theorem cohen (m : ModelsZF M) (c : CardinalIn M κ) (big : Ordinal.omega0 ≤ κ)
    (gen : TreeGen M κ.toZFSet g) (w : ModelsZFC (extension M g))
    (reg : RegularBound (extension M g) κ) :
    ∃ A ∈ extension M g, IsFunc κ.toZFSet (powers (extension M g) κ.toZFSet) A ∧
      ∀ B ∈ extension M g, B.Nonempty → TailFamily (extension M g) κ.toZFSet B →
        NamedFamily M (extension M g) B →
        AllVerdicts (extension M g) κ.toZFSet A B ∧
        ∃ b ∈ extension M g, IsFunc (powers (extension M g) κ.toZFSet) B b ∧
          Bounds.Injects (powers (extension M g) κ.toZFSet) B b ∧
          ∀ z U, pair z U ∈ b → Verdict κ.toZFSet A U z := by
  obtain ⟨F,hf,_,A,ha,q,all⟩ := patterns_of_transfer m w c big reg gen
    (fun _ h => h) (fun _ h => (mem_powers.mp h).1)
  have pos : ∅ ∈ κ.toZFSet := by
    simpa using Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans_le big)
  refine ⟨A,ha,q,?_⟩
  intro B hb ne fam defn
  exact all B hb ne fam (pure_transfer m c.1 (isOrdinal_toZFSet κ) pos hf gen hb defn)

#print axioms cohen
#print axioms uniformGeneric
#print axioms open_generic
#print axioms test_iff
end
end UniversalDet.MitchellChoice
