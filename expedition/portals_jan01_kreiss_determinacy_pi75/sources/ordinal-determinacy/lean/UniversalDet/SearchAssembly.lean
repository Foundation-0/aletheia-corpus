import UniversalDet.SearchPaths
import UniversalDet.SearchSchedule
import UniversalDet.SearchLift
import UniversalDet.Neeman

/-!
# One pair of trees at all the indicated extensions

Separate the usual two applications of forcing truth and the existence
of names from the construction of a branch. The same finite enumeration
graph is used in the ground and in every extension.
-/
namespace UniversalDet.Search.Code
noncomputable section
variable {M C Ω : Z} {c : Parameters} {w : Ground M c} {δ : Ord} {ι : Type*}
    {images : ι → Image M} {extensions : Z → Prop}

def Realized (d : NameData w δ) (x : Play (El (c 1))) :=
  ∃ r t, (tbl w).valid r t ∧ ∃ g, ∃ G : Generic (tbl w) r g,
    (d.evaluate r g G).val t.val = playZ x

/-- Truth and the truth lemma for individual statements. A verdict and
a coordinate need not be forced by the same condition. -/
structure DecisionTruth (a : Params M c images) (d : NameData w δ)
    (L : Language) (F : LevyTruth δ) : Prop where
  sound : a.VerdictSound d L F
  decide : ∀ r t, (tbl w).valid r t → ∀ g (G : Generic (tbl w) r g) x,
    (d.evaluate r g G).val t.val = playZ x → ∀ s : Bool,
      (F.top (d.evaluate r g G).extension (L.formula a.ψ) (twoVars (a.input x) a.fixed) ↔
        s = true) → ∃ p ∈ g, (tbl w).verdict r t p s
  read : ∀ r t, (tbl w).valid r t → ∀ g (G : Generic (tbl w) r g) x,
    (d.evaluate r g G).val t.val = playZ x → ∀ n,
      ∃ p ∈ g, (tbl w).reads r t p n (x n)

theorem DecisionTruth.name {d : NameData w δ} {a : Params M c images}
    {L : Language} {F : LevyTruth δ} (h : DecisionTruth a d L F)
    {x : Play (El (c 1))} (hx : Realized d x) : Nonempty (Named (tbl w) x) := by
  obtain ⟨r,t,ht,g,G,e⟩ := hx
  let P := F.top (d.evaluate r g G).extension (L.formula a.ψ) (twoVars (a.input x) a.fixed)
  have sign : ∃ s : Bool, P ↔ s = true := by
    by_cases p : P
    · exact ⟨true,iff_of_true p rfl⟩
    · exact ⟨false,iff_of_false p Bool.false_ne_true⟩
  obtain ⟨s,hs⟩ := sign
  exact ⟨r,t,g,s,ht,G,h.decide r t ht g G x e s hs,h.read r t ht g G x e⟩

theorem Setup.absolute (a : Setup w C Ω) (ac : ChoiceIn M)
    (ext : ∀ E, extensions E → ModelsZFC E ∧ M ⊆ E)
    (law : Laws (tbl w))
    (good : ∀ b ∈ C, CorrectIn (tbl w) (payoff c) (inputs c) (conditions c) (trace c b))
    (name : ∀ x, old M x → Nonempty (Named (tbl w) x))
    (name' : ∀ E, extensions E → ∀ x, old E x → Nonempty (Named (tbl w) x)) :
    AbsolutePair M (c 1) (c 14) extensions := by
  let t := pair (tbl w) (unname a.f a.schedule)
  have int : TreePairIn M (renamePair a.f t) :=
    internal_pair w a.f a.hf a.schedule a.schedule_in
  have sync := sync_dichotomy w.model ac (w.inside 1) a.hf.alphabet a.full.plays int
  let K := {E : Z // extensions E}
  have ranks (E : Z) (e : ModelsZFC E) (sub : M ⊆ E) (x : Play (El (c 1))) (hx : old E x)
      (s : Bool) : PathOrRank
        (sectionAt (searchTree (tbl w) (unname a.f a.schedule) s) x)
        (witnessScope a.f (old E)) := by
    apply section_dichotomy e.1 e.2 (sub (w.inside 1)) (sub a.hf.alphabet) _ hx
    exact sub (internal_tree w a.f a.hf _ a.schedule_in s)
  have base (x) (hx : inputs c x) : old M x := w.model.trans _ (w.inside 10) hx
  obtain ⟨rep,cover⟩ := absolute_pair a.scope (good_pool good) law
    (fun x hx => name _ (base x hx))
    (fun x hx => ranks M ⟨w.model,ac⟩ (fun _ h => h) x (base x hx)) sync
    (fun i : K => old i.val) (fun i => witnessScope a.f (old i.val))
    (fun i => name' _ i.property)
    (fun i => ranks _ (ext _ i.property).1 (ext _ i.property).2)
  have r := (rename_represents a.f t _ (old M) _).mpr rep
  have h : ∀ E, extensions E → (renamePair a.f t).Covers (old E) (old E) (old E) :=
    fun E hE => (rename_covers a.f t _ _).mpr (cover ⟨E,hE⟩)
  have ord := a.hf.ordinal.toZFSet_rank_eq
  have result : ∃ t : PairTrees (El (c 1)) (El Ω) (El Ω), TreePairIn M t ∧
      t.Represents (old M) (old M) (old M) (fun x => playZ x ∈ c 14) ∧
      ∀ E, extensions E → t.Covers (old E) (old E) (old E) :=
    ⟨_,int,fun x hx => r x (a.full.plays x hx),h⟩
  refine ⟨Ω.rank,Ω.rank,by rw [ord]; exact a.hf.alphabet,by rw [ord]; exact a.hf.alphabet,?_⟩
  rw [ord]
  exact result

/-- The family of tower outcomes and their corresponding full collapses.
The exact instances of the external Berkeley comparison are in
Comparison and ExpandedMap. -/
structure TowerData (w : Ground M c) (images : ι → Image M)
    (a : Params M c images) (L : Language) (δ : Ord) where
  N : Z → Expanded
  defn : Defined (N M) (c 14) a.parameter a.ψ
  clubs : Set Z
  dom : ∀ C ∈ clubs, C ⊆ c 15
  club : ∀ C ∈ clubs, ClubIn M (c 0) C
  seed : SeedPrinciple images clubs c
  compare : ∀ i, Comparison w (images i) N
  map : ∀ i, ExpandedMap (N M) (N (images i).target) (images i).map
  collapse : ∀ i, FullCollapse M δ (compare i).collapse
  describe : ∀ i, Describes L (compare i).collapse (N (compare i).collapse)

theorem absolute_of_data (w : Ground M c) (ac : ChoiceIn M) (full : FullDomains M c)
    (ext : ∀ E, extensions E → ModelsZFC E ∧ M ⊆ E)
    (f : Decoder Ω (c 0)) (hf : InternalDecoder M f) (code : OrdCode M (c 0))
    (law : Laws (tbl w)) (a : Params M c images) (d : NameData w δ)
    (L : Language) (F : LevyTruth δ) (truth : DecisionTruth a d L F)
    (D : TowerData w images a L δ) (hδ : δ.toZFSet ∈ M) (absorb : SmallAbsorption M δ)
    (ground : ∀ x, old M x → Realized d x)
    (new : ∀ E, extensions E → ∀ x, old E x → Realized d x) :
    AbsolutePair M (c 1) (c 14) extensions := by
  have lift := fun k => a.lifted d L F hδ absorb D.N code D.defn k (D.compare k)
    (D.map k) (D.collapse k) (D.describe k)
  obtain ⟨C,hC,good⟩ := correctness_club w images D.clubs D.dom D.seed law
    (a.sound truth.sound) lift
  obtain ⟨s,_⟩ := setup_exists w full ac (D.club C hC) f hf
  exact s.absolute ac ext law good (fun x hx => truth.name (ground x hx))
    (fun E hE x hx => truth.name (new E hE x hx))

end
end UniversalDet.Search.Code
