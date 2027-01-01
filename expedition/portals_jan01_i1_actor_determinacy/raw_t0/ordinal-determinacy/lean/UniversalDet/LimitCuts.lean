import UniversalDet.LimitIndexed

/-!
# Simultaneous good cuts

The good-cut predicate is defined without reference to embeddings.
First prove it holds of any sufficiently controlled critical point.
Then add that very predicate to the fixed tags. The tagged maps preserve
goodness at both the critical point and any larger selected good cut.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Order

variable {Ω : Cardinal.{0}} {D : Ord → Z} {a κ η ζ i : Ord} {q : Z → Z}
    {A : ℕ → Ord → Z} {P : Z → Prop} {F R : Ord → Ord}

structure Good (Ω : Cardinal.{0}) (D : Ord → Z) (a : Ord)
    (A : ℕ → Ord → Z) (F : Ord → Ord) (κ : Ord) : Prop where
  upper : κ < Ω.ord
  above : a < κ
  initial : κ.cof.ord = κ
  inaccessible : κ.cof.IsInaccessible
  closed : ∀ i < κ, F i < κ
  prior : ∀ i < a, bound Ω D i < κ
  reflect : ∀ t ≤ a, Elementary (fun _ => False) (rankIn (D t) κ) (D t) id
  direct : ∀ t ≤ a, Iteration.Direct (D t) κ
  chain : OrderTest.Chain κ (A 0 κ) (A 1 κ)

def mark (G : Ord → Prop) (P : Z → Prop) (z : Z) : Prop :=
  (∃ i : Ord, z = pair (natZ 0) i.toZFSet ∧ G i) ∨
    (∃ x : Z, z = pair (natZ 1) x ∧ P x)

variable {G : Ord → Prop}

theorem mark_ord (i : Ord) : mark G P (pair (natZ 0) i.toZFSet) ↔ G i := by
  constructor
  · rintro (⟨_,h,hi⟩|⟨_,h,_⟩)
    · exact (Ordinal.toZFSet_injective (pair_inj.mp h).2).symm ▸ hi
    · exact False.elim (Nat.zero_ne_one (natZ_inj.mp (pair_inj.mp h).1))
  · exact fun hi => Or.inl ⟨i,rfl,hi⟩

theorem mark_pred (x : Z) : mark G P (pair (natZ 1) x) ↔ P x := by
  constructor
  · rintro (⟨_,h,_⟩|⟨_,h,hp⟩)
    · exact False.elim (Nat.one_ne_zero (natZ_inj.mp (pair_inj.mp h).1))
    · exact (pair_inj.mp h).2.symm ▸ hp
  · exact fun h => Or.inr ⟨x,rfl,h⟩

def tag (Ω : Cardinal.{0}) (D : Ord → Z) (a : Ord) (A : ℕ → Ord → Z) (F : Ord → Ord)
    (P : Z → Prop) (R : Ord → Ord) :=
  control R (indexed A (mark (Good Ω D a A F) P))

def Chosen (Ω : Cardinal.{0}) (D : Ord → Z) (a : Ord) (A : ℕ → Ord → Z)
    (F : Ord → Ord) (P : Z → Prop) (κ : Ord) : Prop :=
  Good Ω D a A F κ ∧ ∃ R, Supply Ω D (tag Ω D a A F P R) κ

theorem choose_cut (v : Vopenka Ω) (ready : Ready Ω D a) (ha : a < Ω.ord)
    (pre : Prefix Ω A (Iteration.Direct (D a))) (P : Z → Prop)
    (small : ∀ i < Ω.ord, F i < Ω.ord) {b : Ord} (hb : b < Ω.ord) :
    ∃ κ > b, Chosen Ω D a A F P κ := by
  obtain ⟨κ,hb',p⟩ := ready.points v ha (indexed A (mark (Good Ω D a A F) P)) F small hb
  obtain ⟨R,s⟩ := p.witnesses
  exact ⟨κ,hb',⟨s.1,p.above,s.initial,s.inaccessible,p.closed,p.prior,p.reflect,p.direct,
    pre.chain s (p.direct a le_rfl)⟩,R,s⟩

theorem preserve_good (e : Tagged (vonNeumann Ω.ord) D (tag Ω D a A F P R) κ η ζ q)
    (hi : i < η) : Good Ω D a A F i ↔ Good Ω D a A F (up q i) := by
  have lt := (Ordinal.natCast_lt_omega0 0).trans e.big
  have h : natZ 0 ∈ rankIn (vonNeumann Ω.ord) η := e.ordinal (lt.trans e.src)
  have he := indexed_preserve e (e.pair_mem h (e.ordinal hi))
  rw [e.ordered h (e.ordinal hi),show q (natZ 0) = natZ 0 from e.jump.1 _ lt,
    tagged_ord e hi,mark_ord,mark_ord] at he
  exact he

theorem preserve_pred (e : Tagged (vonNeumann Ω.ord) D (tag Ω D a A F P R) κ η ζ q)
    {x : Z} (hx : x ∈ rankIn (vonNeumann Ω.ord) η) : P x ↔ P (q x) := by
  have lt := (Ordinal.natCast_lt_omega0 1).trans e.big
  have h : natZ 1 ∈ rankIn (vonNeumann Ω.ord) η := e.ordinal (lt.trans e.src)
  have he := indexed_preserve e (e.pair_mem h hx)
  rw [e.ordered h hx,show q (natZ 1) = natZ 1 from e.jump.1 _ lt,mark_pred,mark_pred] at he
  exact he

/-- The stage-rank table may be included at index 2. -/
theorem tagged_stage (e : Tagged (vonNeumann Ω.ord) D (tag Ω D a A F P R) κ η ζ q)
    (hη : η < Ω.ord) (ranks : ∀ b < Ω.ord, A 2 b = rankIn (D a) b)
    (hi : i < η) :
    q (rankIn (D a) i) = rankIn (D a) (up q i) ∧
      Elementary (fun _ => False) (rankIn (D a) i) (rankIn (D a) (up q i)) q := by
  have h : rankIn (D a) i ∈ rankIn (vonNeumann Ω.ord) η := by
    rw [full_cut hη]
    exact mem_vonNeumann.mpr ((rankIn_le _ _).trans_lt hi)
  have h' : A 2 i ∈ rankIn (vonNeumann Ω.ord) η := by
    rw [ranks _ (hi.trans hη)]
    exact h
  have he := indexed_image e 2 hi h'
  have lt : up q i < Ω.ord :=
    mem_vonNeumann.mp (rankIn_iff.mp (e.elem.maps (e.ordinal hi))).1
  rw [ranks _ (hi.trans hη),ranks _ lt] at he
  exact ⟨he,he ▸ Iteration.restriction e.elem e.source e.target h⟩

end
end UniversalDet.Limit
