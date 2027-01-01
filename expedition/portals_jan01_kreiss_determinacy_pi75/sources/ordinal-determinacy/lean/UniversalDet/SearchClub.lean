import UniversalDet.SearchInternal

/-!
# Choice of countable extensions in the ground

Use a single ground choice function on the nonempty subsets of the
ground set of sequences. Each new entry supplies four points. Four
instances of cofinality extend the last member of the club.
-/
namespace UniversalDet.Search.Code
noncomputable section
variable {M D C Ω : Z} {c : Parameters}

structure FullDomains (M : Z) (c : Parameters) : Prop where
  plays : ∀ x, old M x → inputs c x
  sequences : ∀ p, old M p → conditions c p

def pool (D C : Z) : Set (Set (El D)) := {L | filterZ L ∈ C}
def chain (M : Z) (L : ℕ → Set (El D)) := seqZ (fun n => filterZ (L n)) ∈ M

/-- Only these instances of cofinality and closure will be needed. Closure
is restricted to sequences whose graphs are sets in the ground model. -/
structure ClubIn (M D C : Z) : Prop where
  member : C ∈ M
  domain : ∀ a ∈ C, a ⊆ D
  inhabited : ∃ a ∈ C, ZFSet.Nonempty a
  add : ∀ a ∈ C, ∀ z ∈ D, ∃ b ∈ C, a ⊆ b ∧ z ∈ b
  count : ∀ a ∈ C, ZFSet.Nonempty a → ∃ p : Play (El D), old M p ∧ filterZ (Set.range p) = a
  closed : ∀ L : ℕ → Set (El D), chain M L → (∀ n, L n ∈ pool D C) →
    (∀ n, L n ⊆ L (n+1)) → (⋃ n, L n) ∈ pool D C

theorem range_iff {p : Play (El D)} {y : Z} (hy : y ∈ D) :
    y ∈ filterZ (Set.range p) ↔ ∃ i ∈ omegaZ, ZFSet.pair i y ∈ playZ p := by
  rw [filterZ_mem _ hy]
  constructor
  · rintro ⟨n,e⟩
    exact ⟨_,natZ_in_omega n,(at_nat _ _).mpr (congrArg Subtype.val e)⟩
  · rintro ⟨i,hi,hy'⟩
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    exact ⟨n,Subtype.ext ((at_nat _ _).mp hy')⟩

def Fills (ω D q a : Z) :=
  ∀ y ∈ D, y ∈ a ↔ ∃ i ∈ ω, ZFSet.pair i y ∈ q

theorem fills_iff (p : Play (El D)) {a : Z} (ha : a ⊆ D) :
    Fills omegaZ D (playZ p) a ↔ filterZ (Set.range p) = a := by
  constructor
  · intro h
    ext z
    constructor
    · intro hz
      have hd := ZFSet.sep_subset hz
      exact (h z hd).mpr ((range_iff hd).mp hz)
    · intro hz
      exact (range_iff (ha hz)).mpr ((h z (ha hz)).mp hz)
  · rintro rfl _ hd
    exact range_iff hd

def CanExtend (ω D C q x r t p y : Z) :=
  ∃ b ∈ C, Fills ω D y b ∧ x ∈ b ∧ r ∈ b ∧ t ∈ b ∧ p ∈ b ∧
    ∀ i ∈ ω, ∀ z ∈ D, ZFSet.pair i z ∈ q → z ∈ b

theorem can_extend_iff (h : ClubIn M D C) (q y : Play (El D)) (x r t p : El D) :
    CanExtend omegaZ D C (playZ q) x.val r.val t.val p.val (playZ y) ↔
    Set.range y ∈ pool D C ∧ x ∈ Set.range y ∧ r ∈ Set.range y ∧ t ∈ Set.range y ∧
    p ∈ Set.range y ∧ Set.range q ⊆ Set.range y := by
  constructor
  · rintro ⟨b,hb,hfill,hx,hr,ht,hp,extend⟩
    obtain rfl := (fills_iff y (h.domain b hb)).mp hfill
    refine ⟨hb,(filterZ_mem _ x.property).mp hx,(filterZ_mem _ r.property).mp hr,
      (filterZ_mem _ t.property).mp ht,(filterZ_mem _ p.property).mp hp,?_⟩
    rintro z ⟨n,rfl⟩
    exact (filterZ_mem _ (q n).property).mp (extend _ (natZ_in_omega n) _
      (q n).property ((at_nat _ _).mpr rfl))
  · rintro ⟨hy,hx,hr,ht,hp,extend⟩
    refine ⟨_,hy,(fills_iff y ZFSet.sep_subset).mpr rfl,(filterZ_mem _ x.property).mpr hx,
      (filterZ_mem _ r.property).mpr hr,(filterZ_mem _ t.property).mpr ht,
      (filterZ_mem _ p.property).mpr hp,?_⟩
    intro i hi z hz hentry
    exact (filterZ_mem _ hz).mpr (extend ((filterZ_mem _ hz).mp
      ((range_iff hz).mpr ⟨i,hi,hentry⟩)))

theorem can_extend (h : ClubIn M D C) (q : Play (El D))
    (hq : Set.range q ∈ pool D C) (x r t p : El D) :
    ∃ y : Play (El D), old M y ∧
      CanExtend omegaZ D C (playZ q) x.val r.val t.val p.val (playZ y) := by
  obtain ⟨a,ha,qa,hx⟩ := h.add _ hq _ x.property
  obtain ⟨b,hb,ab,hr⟩ := h.add _ ha _ r.property
  obtain ⟨d,hd,bd,ht⟩ := h.add _ hb _ t.property
  obtain ⟨g,hg,dg,hp⟩ := h.add _ hd _ p.property
  obtain ⟨y,hy,eq⟩ := h.count _ hg ⟨_,hp⟩
  exact ⟨y,hy,g,hg,(fills_iff y (h.domain _ hg)).mpr eq,dg (bd (ab hx)),dg (bd hr),
    dg ht,hp,fun i hi _ hz entry => dg (bd (ab (qa ((range_iff hz).mpr ⟨i,hi,entry⟩))))⟩

def candidates (P D C q x r t p : Z) :=
  ZFSet.sep (CanExtend omegaZ D C q x r t p) P

theorem candidates_in (m : ModelsZF M) {P q : Z}
    (hp : P ∈ M) (hd : D ∈ M) (hc : C ∈ M) (hq : q ∈ M)
    (x r t p : El D) :
    candidates P D C q x.val r.val t.val p.val ∈ M := by
  let v : Fin 8 → Z := ![omegaZ,D,C,q,x.val,r.val,t.val,p.val]
  have hv : InModel M v := by
    intro i
    fin_cases i
    · exact m.omega_mem
    · exact hd
    · exact hc
    · exact hq
    · exact m.trans _ hd x.property
    · exact m.trans _ hd r.property
    · exact m.trans _ hd t.property
    · exact m.trans _ hd p.property
  have ep : Expressible (fun _ (w : Option (Fin 8) → Z) =>
      CanExtend (w (some 0)) (w (some 1)) (w (some 2)) (w (some 3)) (w (some 4))
        (w (some 5)) (w (some 6)) (w (some 7)) (w none)) := by
    unfold CanExtend Fills
    firstOrder
  exact ep.sep m hp v hv

/-- Uniform choices on internal nonempty subsets of P. -/
structure Selection (M P : Z) where
  graph : Z
  member : graph ∈ M
  picks : ∀ a ∈ M, a ⊆ P → ZFSet.Nonempty a →
    ∃ y ∈ a, ZFSet.pair a y ∈ graph ∧ ∀ z, ZFSet.pair a z ∈ graph → z = y

theorem selection_exists (m : ModelsZF M) (ac : ChoiceIn M) {P : Z} (hp : P ∈ M) :
    Nonempty (Selection M P) := by
  let v : Fin 0 → Z := Fin.elim0
  have e : Expressible (fun _ (w : Option (Fin 0) → Z) => ∃ z ∈ w none, z = z) := by
    firstOrder
  let S := (P.powerset ∩ M).sep (fun a => ∃ z ∈ a, z = z)
  have hs : S ∈ M := e.sep m (m.power _ hp) v (fun i => Fin.elim0 i)
  have inhabited (a : Z) (ha : a ∈ S) : ZFSet.Nonempty a := by
    obtain ⟨z,hz,_⟩ := (ZFSet.mem_sep.mp ha).2
    exact ⟨z,hz⟩
  obtain ⟨f,hf,hfun,hchoice⟩ := ac S hs inhabited
  refine ⟨f,hf,?_⟩
  intro a ha hsub ne
  obtain ⟨z,hz⟩ := ne
  have hA : a ∈ S := ZFSet.mem_sep.mpr
    ⟨ZFSet.mem_inter.mpr ⟨ZFSet.mem_powerset.mpr hsub,ha⟩,z,hz,rfl⟩
  obtain ⟨y,hy,uniq⟩ := hfun.2 _ hA
  exact ⟨y,hchoice _ hA _ hy,hy,uniq⟩

end
end UniversalDet.Search.Code
