import UniversalDet.IterationInspection

/-! Homogeneity for the bounded iteration from the ordinary presentation
data and the rank supply of admissible value names. The array of positive
decisions, including those for the inverse, is formed by Separation.
No choice of automorphisms at earlier stages is assumed. -/
namespace UniversalDet.Iteration.Frame
open ZFSet
noncomputable section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E : Z}
    {C : Coding D T} {p q : P} {i b : Ord} {a : Alphabet C} {worlds : Tower C}

def Accept (back : Bool) (M P E H O B p q U l r : Z) : Prop :=
  ∃ I ∈ M, ∃ s ∈ M, l = pair I s ∧ ∃ i ∈ M, ∃ Y ∈ M, I = pair i Y ∧
    ∃ u ∈ M, ∃ t ∈ M, r = pair u t ∧ ∃ x ∈ M, ∃ z ∈ M, t = pair x z ∧
      pair i u ∈ H ∧ pair i t ∈ U ∧ Inspect back M P E H O B p q i Y s u x z

theorem accept_code {α : Type} (back : Bool) (p e h o b s t u l r : α) :
    Expressible (fun W v => Accept back W (v p) (v e) (v h) (v o) (v b)
      (v s) (v t) (v u) (v l) (v r)) := by
  unfold Accept
  repeat' first
    | apply inspect_code
    | apply Expressible.bound
    | apply Expressible.conj
    | apply Expressible.ordered
    | apply Expressible.link

def positiveTable (tokens : Tokens a worlds) (b : Ord) (p q : P) (back : Bool) :=
  filterPairs (prod (prod (prod T.endPt.toZFSet C.candidates) C.poset) (prod C.poset a.U))
    (Accept back D C.poset a.E a.H a.O b.toZFSet (C.code p) (C.code q) tokens.table)

theorem positive_mem (d : ModelsZF D) (tokens : Tokens a worlds) (hb : b < T.endPt)
    (p q : P) (back : Bool) : positiveTable tokens b p q back ∈ D := by
  let v := ![C.poset,a.E,a.H,a.O,b.toZFSet,C.code p,C.code q,tokens.table]
  have hv : InModel D v := by
    intro i
    fin_cases i
    · exact C.known
    · exact a.entries
    · exact a.fixed
    · exact a.order
    · exact d.trans _ a.height (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb)
    · exact d.trans _ C.known (a.contains p)
    · exact d.trans _ C.known (a.contains q)
    · exact tokens.ground
  let k := fun j : Fin 8 => some (some (some j))
  obtain ⟨φ,hφ⟩ := accept_code back (k 0) (k 1) (k 2) (k 3) (k 4) (k 5) (k 6) (k 7)
    (some none) none
  have right := d.product C.known a.terms
  have left := d.product (d.product a.height (d.power _ (d.product C.known C.known))) C.known
  have bound := d.product left right
  apply d.filter bound _ v hv φ
  intro s hs t ht z hz
  apply hφ D d.trans _ (bindVar t (bindVar s (bindVar z v)))
  rintro (_|_|_|j)
  · exact ht
  · exact hs
  · exact d.trans _ bound hz
  · exact hv j

theorem positive_rule (d : ModelsZF D) (tokens : Tokens a worlds)
    (p q : P) (back : Bool) (b : Ord) :
    SignedTable tokens b p q back (positiveTable tokens b p q back) := by
  intro i hi Y hy s u x z
  change pair (pair (pair i.toZFSet Y) (C.code s)) (pair (C.code u) (pair x z)) ∈
      positiveTable tokens b p q back ↔ _
  rw [positiveTable,pair_filterPairs]
  have hyD := (mem_inter.mp hy).2
  constructor
  · rintro ⟨_,I,_,s',_,he,j,_,Y',_,he',u',_,t,_,e,x',hx,z',_,e',fix,tok,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp he
    obtain ⟨rfl,rfl⟩ := pair_inj.mp he'
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e'
    exact ⟨(a.self _ hi u).mp fix,tok,(inspect_iff d a hi hyD hx p q s u b back).mp h⟩
  · rintro ⟨fix,tok,h⟩
    have term := tokens.bound i hi x z ((tokens.term _ hi x z).mp tok)
    have ht := d.trans _ a.terms term
    have hx := fst_in d.trans ht
    have hi' := Ordinal.toZFSet_mem_toZFSet_iff.mpr hi
    have hiD := d.trans _ a.height hi'
    exact ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr
      ⟨pair_mem_prod.mpr ⟨hi',hy⟩,a.contains s⟩,pair_mem_prod.mpr ⟨a.contains u,term⟩⟩,
      _,d.ordered hiD hyD,_,d.trans _ C.known (a.contains s),rfl,_,hiD,_,hyD,rfl,
      _,d.trans _ C.known (a.contains u),_,ht,rfl,_,hx,_,snd_in d.trans ht,rfl,
      (a.self _ hi u).mpr fix,tok,(inspect_iff d a hi hyD hx p q s u b back).mpr h⟩

theorem sign_rules (pres : T.Presentation) (d : ModelsZF D) (real : Realized E a worlds)
    (tokens : Tokens a worlds) (hb : b < T.endPt) (p q : P) :
    Signs a b p q (positiveTable tokens b p q) where
  ground := positive_mem d tokens hb p q
  token := by
    intro back i hi Y hy s u x z h
    have e := (positive_rule d tokens p q back b i hi Y hy s u x z).mp h
    exact tokens.bound _ hi x z ((tokens.term _ hi x z).mp e.2.1)
  read := by
    intro back i hi Y hy L enc ch rule full kind
    exact decoded_of_table pres d real tokens hi hy enc ch rule full kind
      (positive_rule d tokens p q back b)

/-- The conjunction of all successor and limit calculations. In
particular the automorphism belongs to D and fixes the chosen prefix. -/
theorem relative_homogeneous (pres : T.Presentation) (d : ModelsZF D)
    (real : Realized E a worlds) (tokens : Tokens a worlds)
    (size : AtLeastThree worlds) (hb : b < T.endPt)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅) :
    RelativeHomogeneous D C.poset a.relation (a.earlier b) :=
  homogeneous_of_signs pres d real size hb tail
    (fun p q => ⟨_,sign_rules pres d real tokens hb p q⟩)

end
end UniversalDet.Iteration.Frame
