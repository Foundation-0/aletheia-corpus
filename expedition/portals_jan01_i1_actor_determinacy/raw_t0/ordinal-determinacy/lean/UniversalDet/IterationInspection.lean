import UniversalDet.IterationRead

/-! First-order predicates for changing the names of two fibers
and asking the set forcing question. -/
namespace UniversalDet.Iteration.Frame
open ZFSet Forcing
noncomputable section
variable {α : Type} {M P R J u i b A B C z Y : Z} {back : Bool}

theorem four_code (φ : Form (Fin 4)) (p r s a b c z : α) :
    Expressible (fun W v => forces W (v p) (v r) (v s) φ ![v a,v b,v c,v z]) := by
  have h := forces_code φ p r s ![a,b,c,z]
  have eq (v : α → Z) : v ∘ ![a,b,c,z] = ![v a,v b,v c,v z] := by
    funext j
    fin_cases j <;> rfl
  simp only [eq] at h
  exact h

theorem query_code (p r s i b a t c z : α) :
    Expressible (fun W v => forces W (v p) (v r) (v s) (query (v i) (v b))
      ![v a,v t,v c,v z]) := by
  have h := Expressible.disj
    ((Expressible.member i b).conj (four_code (.mem 3 2) p r s a t c z))
    ((Expressible.member i b).neg.conj (four_code switchFormula p r s a t c z))
  obtain ⟨φ,hφ⟩ := h
  refine ⟨φ,fun W m S v hv => (hφ W m S v hv).trans ?_⟩
  by_cases he : v i ∈ v b <;> simp only [query,he,ite_true,ite_false,true_and,false_and,
    not_true,not_false_eq_true,or_false,false_or]

def Routed (back : Bool) (M P R J u i b A B C z : Z) : Prop :=
  ∃ t ∈ M, ∃ v ∈ M, Trace Rename M J (if back then B else A) t ∧
    Trace Rename M J C v ∧ forces M P R u (query i b)
      ![if back then A else t,if back then t else B,v,z]

theorem route_code (back : Bool) (p r j u i b a t c z : α) :
    Expressible (fun W v => Routed back W (v p) (v r) (v j) (v u) (v i)
      (v b) (v a) (v t) (v c) (v z)) := by
  unfold Routed
  cases back <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  all_goals
    apply Expressible.bound
    apply Expressible.bound
    apply Expressible.conj
    · apply trace_code rename_code
    apply Expressible.conj
    · apply trace_code rename_code
    · apply query_code

theorem route_iff (m : ModelsZF M) (hj : J ∈ M) (ha : A ∈ M) (hb : B ∈ M) (hc : C ∈ M) :
    Routed back M P R J u i b A B C z ↔
      forces M P R u (query i b) (inputs back J A B C z) := by
  have act := act_recursive m hj
  have h : (if back then B else A) ∈ M := by split <;> assumption
  constructor
  · rintro ⟨x,hx,y,hy,tx,ty,he⟩
    rw [(act.iff h hx).mp tx,(act.iff hc hy).mp ty] at he
    cases back <;> exact he
  · intro he
    obtain ⟨h₁,t₁⟩ := act.total h
    obtain ⟨h₂,t₂⟩ := act.total hc
    refine ⟨_,h₁,_,h₂,t₁,t₂,?_⟩
    cases back <;> exact he

def RestrictedGraph (back : Bool) (M P Y J : Z) :=
  ∀ z ∈ M, z ∈ J ↔ ∃ x ∈ P, ∃ y ∈ P, z = pair x y ∧
    (if back then pair y x ∈ Y else pair x y ∈ Y)

theorem restricted_code (back : Bool) (p y j : α) :
    Expressible (fun W v => RestrictedGraph back W (v p) (v y) (v j)) := by
  unfold RestrictedGraph
  cases back <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> firstOrder

theorem restricted_iff (m : ModelsZF M) (hp : P ∈ M) (hy : Y ∈ M) (hj : J ∈ M) :
    RestrictedGraph back M P Y J ↔ J = altered back P Y := by
  have e (z : Z) : z ∈ altered back P Y ↔ ∃ x ∈ P, ∃ y ∈ P, z = pair x y ∧
      (if back then pair y x ∈ Y else pair x y ∈ Y) := by
    cases back
    · change z ∈ Y ∩ prod P P ↔ ∃ x ∈ P, ∃ y ∈ P, z = pair x y ∧ pair x y ∈ Y
      rw [mem_inter,mem_prod]
      constructor
      · rintro ⟨h,x,hx,y,hy,rfl⟩
        exact ⟨x,hx,y,hy,rfl,h⟩
      · rintro ⟨x,hx,y,hy,rfl,h⟩
        exact ⟨h,x,hx,y,hy,rfl⟩
    · change z ∈ transposeGraph P (Y ∩ prod P P) ↔ ∃ x ∈ P, ∃ y ∈ P,
        z = pair x y ∧ pair y x ∈ Y
      constructor
      · intro h
        unfold transposeGraph filterPairs at h
        obtain ⟨hp,x,y,rfl,he⟩ := mem_sep.mp h
        obtain ⟨hx,hy⟩ := pair_mem_prod.mp hp
        exact ⟨x,hx,y,hy,rfl,(mem_inter.mp he).1⟩
      · rintro ⟨x,hx,y,hy,rfl,h⟩
        exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hx,hy⟩,
          mem_inter.mpr ⟨h,pair_mem_prod.mpr ⟨hy,hx⟩⟩⟩
  constructor
  · intro h
    ext z
    exact ⟨fun hz => (e z).mpr ((h z (m.trans _ hj hz)).mp hz),
      fun hz => (h z (m.trans _ (altered_mem m hp hy back) hz)).mpr ((e z).mp hz)⟩
  · rintro rfl z _
    exact e z

def Inspect (back : Bool) (M P E H O b p q i Y s u x z : Z) : Prop :=
  ∃ K ∈ M, (∀ t ∈ M, t ∈ K ↔ t ∈ P ∧ pair i t ∈ H) ∧
    ∃ R ∈ M, RestrictedGraph false M K O R ∧
    ∃ J ∈ M, RestrictedGraph back M K Y J ∧
    ∃ A ∈ M, IsFiber M P E p i x A ∧
    ∃ B ∈ M, IsFiber M P E q i x B ∧
    ∃ C ∈ M, IsFiber M P E s i x C ∧ Routed back M K R J u i b A B C z

theorem fiber_code (p e s i x f : α) :
    Expressible (fun W v => IsFiber W (v p) (v e) (v s) (v i) (v x) (v f)) := by
  unfold IsFiber termEntry lookup
  firstOrder

theorem inspect_code (back : Bool) (p e h o b p' q i y s u x z : α) :
    Expressible (fun W v => Inspect back W (v p) (v e) (v h) (v o) (v b) (v p') (v q)
      (v i) (v y) (v s) (v u) (v x) (v z)) := by
  unfold Inspect
  apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  apply Expressible.bound
  apply Expressible.conj
  · apply restricted_code
  apply Expressible.bound
  apply Expressible.conj
  · apply restricted_code
  apply Expressible.bound
  apply Expressible.conj
  · apply fiber_code
  apply Expressible.bound
  apply Expressible.conj
  · apply fiber_code
  apply Expressible.bound
  apply Expressible.conj
  · apply fiber_code
  · apply route_code

theorem inspect_iff {Q : Type*} [Preorder Q] {T : Frame Ord Q Z Z} {c : Coding M T}
    (m : ModelsZF M) (a : Alphabet c) {k : Ord} (hk : k < T.endPt) (hy : Y ∈ M)
    {x : Z} (hx : x ∈ M) (p q s r : Q) (b : Ord) (back : Bool) :
    Inspect back M c.poset a.E a.H a.O b.toZFSet (c.code p) (c.code q) k.toZFSet Y
      (c.code s) (c.code r) x z ↔ LocalPositive a b p q back Y k s r x z := by
  have hK := a.earlier_mem m hk
  have bound (t) := fiber_mem m a hk t hx
  constructor
  · rintro ⟨K,hk',eq,R,hr,dr,J,hj,dj,A,ha,ea,B,hb,eb,C,hc,ec,he⟩
    have eq' : K = a.earlier k := by
      ext t
      exact ⟨fun ht => mem_sep.mpr ((eq _ (m.trans _ hk' ht)).mp ht),
        fun ht => (eq _ (m.trans _ hK ht)).mpr (mem_sep.mp ht)⟩
    subst K
    rw [route_iff m hj ha hb hc] at he
    rw [(restricted_iff m hK a.order hr).mp dr,(restricted_iff m hK hy hj).mp dj,
      (fiber_iff m a hk p).mp ea,(fiber_iff m a hk q).mp eb,(fiber_iff m a hk s).mp ec] at he
    exact he
  · intro he
    have hr := altered_mem m hK a.order false
    have hj := altered_mem m hK hy back
    exact ⟨_,hK,fun _ _ => mem_sep,_,hr,(restricted_iff m hK a.order hr).mpr rfl,
      _,hj,(restricted_iff m hK hy hj).mpr rfl,_,bound p,(fiber_iff m a hk p).mpr rfl,
      _,bound q,(fiber_iff m a hk q).mpr rfl,_,bound s,(fiber_iff m a hk s).mpr rfl,
      (route_iff m hj (bound p) (bound q) (bound s)).mpr he⟩

end
end UniversalDet.Iteration.Frame
