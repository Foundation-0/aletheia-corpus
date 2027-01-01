import UniversalDet.StageCuts

/-! Conditions are flat sets of pairs (index, triple). A given
coordinate is exactly the corresponding fiber. -/
namespace UniversalDet.Stages
noncomputable section
open ZFSet Iteration Forcing
variable {M H I p q j L x : Z} {S : Series} {i b h : Ord} {α : Type}

def line (j p : Z) := (coords p).sep fun x => pair j x ∈ p

theorem in_line : x ∈ line j p ↔ pair j x ∈ p :=
  ⟨fun h => (mem_sep.mp h).2,fun h => mem_sep.mpr ⟨(components h).2,h⟩⟩

theorem line_mem (m : ModelsZF M) (hj : j ∈ M) (hp : p ∈ M) : line j p ∈ M :=
  (Expressible.link (some 0) none (some 1)).sep m (coords_mem m hp) ![j,p]
    (by intro a; fin_cases a; exact hj; exact hp)

def Fiber (M j p L : Z) := ∀ x ∈ M, x ∈ L ↔ pair j x ∈ p

theorem fiber_iff (m : ModelsZF M) (hp : p ∈ M) (hl : L ∈ M) :
    Fiber M j p L ↔ L = line j p := by
  constructor
  · intro f
    ext x
    rw [in_line]
    exact ⟨fun h => (f _ (m.trans _ hl h)).mp h,
      fun h => (f _ (snd_in m.trans (m.trans _ hp h))).mpr h⟩
  · rintro rfl _ _; exact in_line

def Tidy (I p : Z) := ∀ z ∈ p, ∃ j ∈ I, ∃ x, z = pair j x

theorem tidy_code (i p : α) : Expressible (fun _ v => Tidy (v i) (v p)) := by
  have h : Expressible (fun W (v : α → Z) => ∀ z ∈ v p, ∃ j ∈ v i, ∃ x ∈ W, z = pair j x) := by
    firstOrder
  obtain ⟨φ,r⟩ := h
  refine ⟨φ,fun W m S v hv => (r W m S v hv).trans ?_⟩
  constructor
  · intro a z hz
    obtain ⟨u,hu,x,_,e⟩ := a _ hz
    exact ⟨u,hu,x,e⟩
  · intro a z hz
    obtain ⟨u,hu,x,rfl⟩ := a _ hz
    exact ⟨u,hu,x,snd_in m (m _ (hv p) hz),rfl⟩

theorem Tidy.index (a : Tidy I p) (e : pair j x ∈ p) : j ∈ I := by
  obtain ⟨u,hu,z,h⟩ := a _ e
  exact (pair_inj.mp h).1.symm ▸ hu

theorem Tidy.mono (a : Tidy b.toZFSet p) (le : b ≤ i) : Tidy i.toZFSet p := by
  intro z hz
  obtain ⟨j,hj,x,rfl⟩ := a _ hz
  obtain ⟨k,h,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hj
  exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr (h.trans_le le),x,rfl⟩

theorem Tidy.ext (a : Tidy i.toZFSet p) (b : Tidy i.toZFSet q)
    (h : ∀ j < i, line j.toZFSet p = line j.toZFSet q) : p = q := by
  ext z
  constructor
  · intro hz
    obtain ⟨j,hj,x,rfl⟩ := a _ hz
    obtain ⟨k,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hj
    exact in_line.mp ((h k l) ▸ (in_line.mpr hz : x ∈ line k.toZFSet p))
  · intro hz
    obtain ⟨j,hj,x,rfl⟩ := b _ hz
    obtain ⟨k,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hj
    exact in_line.mp ((h k l).symm ▸ (in_line.mpr hz : x ∈ line k.toZFSet q))

theorem Tidy.missing (a : Tidy b.toZFSet p) (le : b ≤ i) : line i.toZFSet p = ∅ := by
  ext x
  exact ⟨fun h => (le.not_gt (Ordinal.toZFSet_mem_toZFSet_iff.mp (a.index (in_line.mp h)))).elim,
    fun h => (notMem_empty _ h).elim⟩

theorem tidy_take : Tidy I (takeBelow I p) := by
  intro z hz
  unfold takeBelow filterPairs at hz
  obtain ⟨_,j,x,rfl,h⟩ := mem_sep.mp hz
  exact ⟨j,h,x,rfl⟩

theorem line_take (hj : j ∈ I) : line j (takeBelow I p) = line j p := by
  ext x; rw [in_line,in_line,take_pair,and_iff_left hj]

theorem Tidy.fixed (a : Tidy I p) : takeBelow I p = p := by
  ext z
  constructor
  · unfold takeBelow filterPairs
    exact fun h => (mem_sep.mp h).1
  · intro h
    obtain ⟨j,hj,x,rfl⟩ := a _ h
    exact take_pair.mpr ⟨h,hj⟩

theorem twice (le : b ≤ i) :
    takeBelow b.toZFSet (takeBelow i.toZFSet p) = takeBelow b.toZFSet p := by
  apply Tidy.ext tidy_take tidy_take
  intro j hj
  rw [line_take (Ordinal.toZFSet_mem_toZFSet_iff.mpr hj),
    line_take (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hj.trans_le le)),
    line_take (Ordinal.toZFSet_mem_toZFSet_iff.mpr hj)]

def Data.typed (d : Data) (L : Z) := Row.Typed d.P (Row.slot d.γ d.δ) d.U L

def Data.valid (d : Data) (M L : Z) :=
  Row.Canonical M d.P d.R d.γ.toZFSet d.δ.toZFSet d.U L

structure Condition (M : Z) (S : Series) (i : Ord) (p : Z) : Prop where
  mem : p ∈ M
  tidy : Tidy i.toZFSet p
  rows : ∀ j < i, (S j).valid M (line j.toZFSet p)
  fits : Fits M S i p

def ConditionTest (M H I p : Z) :=
  Tidy I p ∧ Limits M H I p ∧ ∀ j ∈ I, Over M H j fun P R K D U =>
    ∃ L ∈ M, Fiber M j p L ∧ Row.Canonical M P R K D U L

theorem condition_code (h i p : α) :
    Expressible (fun W v => ConditionTest W (v h) (v i) (v p)) := by
  unfold ConditionTest
  apply Expressible.conj
  · apply tidy_code
  apply Expressible.conj
  · apply limits_code
  apply Expressible.boundedAll
  openStage
  apply Expressible.bound
  apply Expressible.conj
  · unfold Fiber; firstOrder
  · apply Row.canonical_code

theorem condition_iff (c : Background M S i) (t : Table M S i H) (hp : p ∈ M) :
    ConditionTest M H i.toZFSet p ↔ Condition M S i p := by
  rw [ConditionTest,limits_iff c t hp]
  constructor
  · rintro ⟨a,f,k⟩
    refine ⟨hp,a,?_,f⟩
    intro j hj
    obtain ⟨L,hl,e,r⟩ := (over_iff c t hj _).mp (k _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hj))
    rwa [(fiber_iff c.model hp hl).mp e] at r
  · intro h
    refine ⟨h.tidy,h.fits,?_⟩
    intro j hj
    obtain ⟨k,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hj
    have a := line_mem c.model (c.ordinal l.le) hp
    exact (over_iff c t l _).mpr ⟨_,a,(fiber_iff c.model hp a).mpr rfl,h.rows _ l⟩

end
end UniversalDet.Stages
