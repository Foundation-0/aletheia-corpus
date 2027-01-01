import UniversalDet.SearchTransport

/-!
# Using the stationary-tower seed

The bad family is formed by actual separation, so a tower can be requested
through it if it is stationary in the ground. We transfer its defining
failure on all members to the new support at the seed. The local proof
uses internal target lists, not all external sequences.
-/

namespace UniversalDet.Search.Code
noncomputable section

variable {M N : Z} {S : Z → Prop} {j : Z → Z} {c : Parameters}

/-- The last component of the parameter tuple is the countable-subset
space in the ground. -/
def bad (c : Parameters) : Z :=
  ZFSet.sep (fun a => failure c a true ∨ failure c a false) (c 15)

theorem bad_in (m : ModelsZF M) (hc : InModel M c) : bad c ∈ M := by
  let p : Clause (Option (Fin 16)) :=
    (Syntax.fails some none true).disj (Syntax.fails some none false)
  apply m.chooseSubset (hc 15) (ZFSet.sep_subset) c hc p.form
  intro a ha
  rw [ZFSet.mem_sep, and_iff_right ha]
  have hv : InModel M (bindVar a c) := by
    rintro (_|i)
    · exact m.trans _ (hc 15) ha
    · exact hc i
  exact (p.sat m.trans _ _ hv).trans (or_congr
    (Syntax.fails_sem some none true (bindVar a c))
    (Syntax.fails_sem some none false (bindVar a c)))

def testBad : Clause (Fin 17) :=
  .all 0 (.disj (Syntax.fails (some ∘ Fin.succ) none true)
    (Syntax.fails (some ∘ Fin.succ) none false))

theorem sem_testBad (v : Fin 17 → Z) : testBad.sem v ↔
    ∀ a ∈ v 0, failure (v ∘ Fin.succ) a true ∨ failure (v ∘ Fin.succ) a false := by
  simp only [testBad,Clause.all,Clause.disj,Syntax.fails_sem]
  rfl

theorem failure_transferred (e : Elementary S M N j) (m : ModelsZF M)
    (hn : N.IsTransitive) (hc : InModel M c) {a : Z} (ha : a ∈ j (bad c)) :
    failure (j ∘ c) a true ∨ failure (j ∘ c) a false := by
  let v : Fin 17 → Z := Fin.cases (bad c) c
  have hv : InModel M v := Fin.cases (bad_in m hc) hc
  have eq : v ∘ Fin.succ = c := funext (fun i => by simp [v])
  have h : testBad.sem v := by
    rw [sem_testBad,eq]
    change ∀ z ∈ bad c, failure c z true ∨ failure c z false
    intro z hz
    rw [bad,ZFSet.mem_sep] at hz
    exact hz.2
  have s := (sem_testBad (j ∘ v)).mp ((testBad.transfer e m.trans hn v hv).mp h)
  rw [Function.comp_assoc,eq] at s
  exact s a ha

structure Ground (M : Z) (c : Parameters) : Prop where
  model : ModelsZF M
  inside : InModel M c
  sub : c 1 ⊆ c 0
  num : Numbers c
  inputs : SequenceSet omegaZ (c 1) (c 10)
  orders : SequenceSet omegaZ (c 0) (c 11)
  supports : ∀ a ∈ c 15, a ⊆ c 0

/-- Elementary map on the actual transitive carriers. -/
structure Image (M : Z) where
  target : Z
  trans : target.IsTransitive
  map : Z → Z
  elem : Elementary (fun _ => False) M target map
  nat : ∀ n, map (natZ n) = natZ n
  omega : map omegaZ = omegaZ

abbrev Phi (c : Parameters) := El (c 0) → Set (El (c 0)) → Play (El (c 1)) → Prop

abbrev tbl (w : Ground M c) := tables c w.sub

/-- The precise instance of (2.1) used below, restricted to the recovered
filters. This is an intermediate proposition, not a literature input. -/
def Lifted (w : Ground M c) (i : Image M) (φ : Phi c) : Prop :=
  ∀ r p, conditions (i.map ∘ c) (liftLetter i.elem w.model.trans w.inside 0 ∘ p) →
    Generic (tbl w) r (generated (tbl w) r p) →
    ∀ x, inputs (i.map ∘ c) (liftLetter i.elem w.model.trans w.inside 1 ∘ x) →
    (∃ t, (tbl w).valid r t ∧ ∀ n, ∃ q ∈ generated (tbl w) r p, (tbl w).reads r t q n (x n)) →
    (φ r (generated (tbl w) r p) x ↔
      liftLetter i.elem w.model.trans w.inside 1 ∘ x ∈ payoff (i.map ∘ c))

/-- Stationarity failure at the pointwise support, not at the whole moved
support. The target code may contain additional letters and names. -/
theorem seed_excludes (w : Ground M c) (i : Image M) {φ : Phi c}
    (law : Laws (tbl w)) (hs : Sound (tbl w) φ) (hl : Lifted w i φ) :
    imageSupport i.map (c 0) ∉ i.map (bad c) := by
  intro h
  have hbad := failure_transferred i.elem w.model i.trans w.inside h
  have num : Numbers (i.map ∘ c) := by
    constructor
    · exact (congrArg i.map w.num.omega).trans i.omega
    · exact (congrArg i.map w.num.zero).trans (i.nat 0)
  have hx := transfer_shape i.elem w.model.trans i.trans w.inside 1 10 w.num i.omega w.inputs
  have hp := transfer_shape i.elem w.model.trans i.trans w.inside 0 11 w.num i.omega w.orders
  have sub := transfer_sub i.elem w.model.trans i.trans w.inside w.sub
  have ht := transport i.elem w.model i.trans w.inside w.sub w.num i.nat
  have good : CorrectIn (tables (i.map ∘ c) sub) (payoff (i.map ∘ c)) (inputs (i.map ∘ c))
      (conditions (i.map ∘ c)) (trace (i.map ∘ c) (imageSupport i.map (c 0))) := by
    rw [seed_eq i.elem w.model.trans w.inside]
    intro R t s y q hy hq hlocal
    exact sign_at_seed law ht hs (internal := conditions (i.map ∘ c))
      (allowed := inputs (i.map ∘ c)) hl hlocal hq hy
  have ne := fun {s} (h : failure (i.map ∘ c) (imageSupport i.map (c 0)) s) =>
    bad_of_failure num (image_sub i.elem w.model.trans w.inside) hx hp h good
  exact hbad.elim ne ne

def StationaryIn (clubs : Set Z) (A : Z) := ∀ C ∈ clubs, ∃ z ∈ C, z ∈ A

/-- The usual stationary-tower seed principle for arbitrary stationary subsets
of the countable-subset space. The image family is indexed by tower outcomes. -/
def SeedPrinciple {ι : Type*} (images : ι → Image M) (clubs : Set Z) (c : Parameters) :=
  ∀ A ∈ M, A ⊆ c 15 → StationaryIn clubs A →
    ∃ k, imageSupport (images k).map (c 0) ∈ (images k).map A

theorem correctness_club {ι : Type*} (w : Ground M c) (images : ι → Image M)
    (clubs : Set Z) (dom : ∀ C ∈ clubs, C ⊆ c 15)
    (seed : SeedPrinciple images clubs c) {φ : Phi c}
    (law : Laws (tbl w)) (hs : Sound (tbl w) φ)
    (hl : ∀ k, Lifted w (images k) φ) :
    ∃ C ∈ clubs, ∀ a ∈ C, CorrectIn (tbl w) (payoff c) (inputs c) (conditions c) (trace c a) := by
  classical
  by_contra no
  have stationary : StationaryIn clubs (bad c) := by
    intro C hC
    by_contra noBad
    apply no
    refine ⟨C,hC,fun a ha => ?_⟩
    by_contra badAt
    have m := dom C hC ha
    have fail := failure_of_bad w.num (w.supports a m) badAt
    exact noBad ⟨a,ha,ZFSet.mem_sep.mpr ⟨m,fail⟩⟩
  obtain ⟨k,h⟩ := seed (bad c) (bad_in w.model w.inside) ZFSet.sep_subset stationary
  exact seed_excludes w (images k) law hs (hl k) h

end
end UniversalDet.Search.Code
