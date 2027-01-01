import Continuum.ShiftDecisions
import UniversalDet.IterationRule

/- Adapted from UniversalDet.IterationHomogeneity and IterationLiftAtCut. Row sizes are compared only from block boundaries. -/
namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet UniversalDet.Forcing
local notation "Ord" => UniversalDet.Ord

section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E : Z}
    {C : Coding D T} {p q : P} {i b : Ord} {a : Alphabet C} {worlds : Bundle C}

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
section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E G W V : Z} {C : Coding D T}
    {b c δ η : Ord} {q : P} {j : Z → Z} {φ : P → P} {F : UniformForcing}
    {a : Alphabet C} {worlds : Bundle C}

theorem weak_homogeneous (pres : T.Presentation) (d : ModelsZF D)
    (prefixes : Realized E a worlds) (tokens : Tokens a worlds) (size : AtLeastThree worlds)
    (h0 : 0 < T.endPt) (top : ∀ i < T.endPt, T.read q i = ∅)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅) :
    RelativeHomogeneous D C.poset a.relation {C.code q} := by
  have eq : a.earlier 0 = {C.code q} := by
    ext x
    constructor
    · intro h
      obtain ⟨s,rfl⟩ := a.earlier_range h0 _ h
      rw [zero_fix pres top tail]
      exact mem_singleton.mpr rfl
    · intro h
      rw [mem_singleton.mp h]
      exact (a.earlier_iff h0 _).mpr (zero_fix pres top tail _)
  rw [← eq]
  exact relative_homogeneous pres d prefixes tokens size h0 tail

/-- The master and the actual ground automorphism are constructed here.
Input data describe the prefix interpretation, the two good cuts and
the restriction of the tagged map to the old bounded order. -/
theorem lift_at_cut (A : T.Presentation) (d : ModelsZF D)
    (a : Alphabet C) (worlds : Bundle C) (edge : Boundary c) (hδ : δ < b) (hbc : b < c) (hc : c < T.endPt)
    (top : ∀ i < T.endPt, T.read q i = ∅)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (mon : ∀ s t, T.proj b s ≤ T.proj b t → φ s ≤ φ t)
    (jump : ∀ s, T.proj c (φ s) = T.proj δ s)
    (link : ∀ s, C.code (φ s) = j (C.code (T.proj b s)))
    (low : a.earlier b ⊆ rankIn D b)
    (col : ∀ g, ∀ hg : g ∈ T.worlds,
      Column (worlds.atCut c hc g hg).row.W (worlds.atCut c hc g hg).row.κ (a.earlier b))
    (prefixes : Realized E a worlds) (tokens : Tokens a worlds)
    (size : AtLeastThree worlds)
    (real : ∀ H, GenericOver a E H → Alphabet.fromWorld (C := C) H ∈ T.worlds)
    (g : GenericOver a E G)
    (w : ModelsZF W) (wd : D ⊆ W) (wg : G ∈ W)
    (src : ModelsZF (rankIn D b)) (liftSrc : ModelsZF (rankIn W b))
    (emb : Elementary (fun _ => False) (rankIn D b) (rankIn D T.endPt) j)
    (graph : graphOn (rankIn D b) j ∈ D) (moves : MovesPast j δ η)
    (hei : η.toZFSet ∈ rankIn W b)
    (smaller : CutSemantics F D (G ∩ a.earlier b) W b)
    (larger : ∀ H, GenericOver a E H → ∃ U, PrefixExtension D H U ∧ CutSemantics F D H U T.endPt)
    (actual : PrefixExtension D G V) (stable : rankIn V T.endPt = rankIn W T.endPt) :
    ∃ (ζ : Ord) (l : Z → Z), ζ.toZFSet ∈ W ∧ graphOn (rankIn W η) l ∈ W ∧
      Elementary (fun _ => False) (rankIn W η) (rankIn W ζ) l ∧ MovesPast l δ η := by
  exact transport_witness A d a worlds edge hδ hbc hc top tail mon jump link low col
    prefixes.exterior prefixes.contains (relative_homogeneous A d prefixes tokens size hc tail)
    real g w wd wg src liftSrc emb graph moves hei smaller larger actual stable

end

end
end CanonicalContinuum.Flat.Shift
