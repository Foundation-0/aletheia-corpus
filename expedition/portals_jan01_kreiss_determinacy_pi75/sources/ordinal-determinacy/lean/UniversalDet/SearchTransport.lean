import UniversalDet.SearchDecode

/-!
# Pointwise transport of the tables, sequence spaces and seed

Actual elementary embeddings commute with every table lookup on old arguments.
A sequence space is transported by its first-order graph characterization.
-/
namespace UniversalDet.Search.Code
noncomputable section
variable {α : Type}

private def orderedAt (a b r : α) : Clause α where
  sem := fun v => v r = ZFSet.pair (v a) (v b)
  form := Form.ordered a b r
  sat := fun h S v hv => Form.sat_ordered h S v a b r (hv r)

private def uniqueAt (r : α) : Clause α where
  sem := fun v => UniqueValues (v r)
  form := Form.uniqueValues r
  sat := fun h S v hv => Form.sat_unique h S v r (hv r)

private def shapeClause (ω X P : α) : Clause α :=
  .all P (.conj (uniqueAt none) (.conj
    (.all (some ω) (.ex (some (some X)) (.two (some none) none (some (some none)))))
    (.all none (.ex (some (some ω)) (.ex (some (some (some X)))
      (orderedAt (some none) none (some (some none))))))))

private def subsetClause (a b : α) : Clause α := .all a (.mem none (some b))

variable {M N : Z} {S : Z → Prop} {j : Z → Z} {c : Parameters}

theorem transfer_shape (e : Elementary S M N j) (hm : M.IsTransitive)
    (hn : N.IsTransitive) (hc : InModel M c) (a b : Fin 16)
    (num : Numbers c) (fix : j omegaZ = omegaZ)
    (h : SequenceSet omegaZ (c a) (c b)) :
    SequenceSet omegaZ ((j ∘ c) a) ((j ∘ c) b) := by
  have eq : SequenceSet (c 12) (c a) (c b) ↔
      SequenceSet (j (c 12)) (j (c a)) (j (c b)) :=
    Clause.transfer e hm hn (shapeClause 12 a b) c hc
  rw [num.omega,fix] at eq
  exact eq.mp h

theorem transfer_sub (e : Elementary S M N j) (hm : M.IsTransitive)
    (hn : N.IsTransitive) (hc : InModel M c) (sub : c 1 ⊆ c 0) :
    (j ∘ c) 1 ⊆ (j ∘ c) 0 :=
  (Clause.transfer e hm hn (subsetClause 1 0) c hc).mp sub

def liftLetter (e : Elementary S M N j) (hm : M.IsTransitive)
    (hc : InModel M c) (i : Fin 16) (x : El (c i)) : El ((j ∘ c) i) :=
  ⟨j x.val, (e.mem (hm _ (hc i) x.property) (hc i)).mp x.property⟩

def imageSupport (j : Z → Z) (U : Z) := ZFSet.range (fun a : El U => j a.val)

theorem image_sub (e : Elementary S M N j) (hm : M.IsTransitive)
    (hc : InModel M c) : imageSupport j (c 0) ⊆ (j ∘ c) 0 := by
  intro z hz
  obtain ⟨a,rfl⟩ := ZFSet.mem_range.mp hz
  exact (liftLetter e hm hc 0 a).property

theorem seed_eq (e : Elementary S M N j) (hm : M.IsTransitive)
    (hc : InModel M c) :
    trace (j ∘ c) (imageSupport j (c 0)) = Set.range (liftLetter e hm hc 0) := by
  ext z
  constructor
  · intro hz
    obtain ⟨a,ha⟩ := ZFSet.mem_range.mp hz
    exact ⟨a, Subtype.ext ha⟩
  · rintro ⟨a,rfl⟩
    exact ZFSet.mem_range.mpr ⟨a,rfl⟩

private structure Moved (M : Z) (j : Z → Z) (a b : Z) : Prop where
  source : a ∈ M
  image : j a = b

private theorem Moved.join {a b a' b' : Z}
    (e : Elementary S M N j) (m : ModelsZF M) (hn : N.IsTransitive)
    (ha : Moved M j a a') (hb : Moved M j b b') :
    Moved M j (ZFSet.pair a b) (ZFSet.pair a' b') := by
  have hm := m.ordered ha.source hb.source
  refine ⟨hm,?_⟩
  rw [e.ordered m.trans hn ha.source hb.source hm,ha.image,hb.image]

private theorem Moved.lookup {a b v : Z} (e : Elementary S M N j)
    (h : Moved M j a b) (hv : v ∈ M) : b ∈ j v ↔ a ∈ v := by
  rw [←h.image]
  exact (e.mem h.source hv).symm

/-- Pointwise transfer is derived from the pure elementarity assumption, including
the alphabet predicate needed to pull back a moved-but-in-range input letter. -/
theorem transport (e : Elementary S M N j) (m : ModelsZF M) (hn : N.IsTransitive)
    (hc : InModel M c) (sub : c 1 ⊆ c 0) (num : Numbers c)
    (fixNat : ∀ n, j (natZ n) = natZ n) :
    Transport (tables c sub) (tables (j ∘ c) (transfer_sub e m.trans hn hc sub))
      (liftLetter e m.trans hc 0) (liftLetter e m.trans hc 1) := by
  have elem (i : Fin 16) (a : El (c i)) : Moved M j a.val (j a.val) :=
    ⟨m.trans _ (hc i) a.property,rfl⟩
  have nat (n : ℕ) : Moved M j (natZ n) (natZ n) := by
    have hw := hc 12
    rw [num.omega] at hw
    exact ⟨m.trans _ hw (natZ_in_omega n),fixNat n⟩
  have two (a b : El (c 0)) := Moved.join e m hn (elem 0 a) (elem 0 b)
  have three (a b d : El (c 0)) := Moved.join e m hn (two a b) (elem 0 d)
  refine ⟨fun _ _ h => Subtype.ext (congrArg (fun u : El ((j ∘ c) 0) => u.val) h),fun _ => rfl,?_,
    fun r t => (two r t).lookup e (hc 2),fun r p => (two r p).lookup e (hc 3),
    fun r p q => (three r p q).lookup e (hc 4),fun r d => (two r d).lookup e (hc 5),
    fun d p => (two d p).lookup e (hc 6),
    fun r t p s => (three r t p).lookup e (hc (signIndex s)),
    fun r t p n y => (Moved.join e m hn
      (Moved.join e m hn (three r t p) (nat n)) (elem 1 y)).lookup e (hc 9)⟩
  intro a
  constructor
  · rintro ⟨y,hy⟩
    have eq : y.val = j a.val := congrArg Subtype.val hy
    have mem : j a.val ∈ j (c 1) := eq ▸ (show y.val ∈ j (c 1) from y.property)
    exact ⟨⟨a.val,(e.mem (elem 0 a).source (hc 1)).mpr mem⟩,Subtype.ext rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨liftLetter e m.trans hc 1 x,rfl⟩

end
end UniversalDet.Search.Code
