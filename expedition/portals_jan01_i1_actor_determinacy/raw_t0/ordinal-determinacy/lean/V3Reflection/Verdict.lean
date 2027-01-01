import V3Reflection.Bound
import V3Main.ClubOps
namespace V3Reflection
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
open CanonicalContinuum CanonicalContinuum.Labels
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "W₀" => omegaZ
local notation "Ω₀" => Ordinal.omega0
local notation "T₀" => Fixed M x

open V3Main

def ChoiceBit (M K D : Z) := filterPairs (prod (space M K) (space M (sequences M K))) fun L A =>
  (L ∈ D ∧ A = sequences M K) ∨ (L ∉ D ∧ A = ∅)

theorem bit_def (m : ModelsZF M) (k : K ∈ M) (o : K.IsOrdinal) (d : OD M D) :
    OD M (ChoiceBit M K D) := by
  have a : Def M (Params {∅}) K := parameter k (.inl o)
  have e : Def M (Params {∅}) ∅ := own m.empty
  have v := words_def m a
  let P := fun (_ : Z) (r : Option (Option (Option (Option Unit))) → Z) =>
    let x := r (some (some (some none)))
    let y := r (some (some (some (some ()))))
    (x ∈ r none ∧ y = r (some none)) ∨ (x ∉ r none ∧ y = r (some (some none)))
  have c : Expressible P := by unfold P;dsimp only;firstOrder
  exact unparam m (Parameters.pairs m (a.power m) (v.power m)
    ((((Pred.of_code m c).fix (plain d)).fix v).fix e))

theorem bit_single : UniqueValues (ChoiceBit M K D) := by
  intro x y z a b
  rcases (pair_filterPairs.mp a).2 with a|a <;> rcases (pair_filterPairs.mp b).2 with b|b
  · exact a.2.trans b.2.symm
  · exact (b.1 a.1).elim
  · exact (a.1 b.1).elim
  exact a.2.trans b.2.symm

theorem side (m : ModelsZF M) (k : ν.toZFSet ∈ M) (o : Ω₀ ≤ ν)
    (g : DeterminedOD M ν.toZFSet) (d : OD M D) :
    Club M ν.toZFSet (fun L => L ∈ D) ∨ Club M ν.toZFSet (fun L => L ∉ D) := by
  obtain ⟨i,h⟩ := assignment m k o g (bit_def m k (isOrdinal_toZFSet _) d) bit_single
  cases i
  · apply Or.inl
    apply h.mono
    intro L b q
    by_contra e
    have a : pair L ∅ ∈ ChoiceBit M ν.toZFSet D :=
      pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨in_space.mpr ⟨b.sub,b.mem⟩,
        in_space.mpr ⟨by simp,m.empty⟩⟩,.inr ⟨e,rfl⟩⟩
    obtain ⟨σ,v,u⟩ := q _ a
    exact notMem_empty _ (u _ (Match.internal m b.mem v v) (against_first _ _))
  apply Or.inr
  apply h.mono
  intro L b q e
  have a : pair L (sequences M ν.toZFSet) ∈ ChoiceBit M ν.toZFSet D :=
    pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨in_space.mpr ⟨b.sub,b.mem⟩,
      in_space.mpr ⟨fun _ h => h,sequences_in m k⟩⟩,.inl ⟨e,rfl⟩⟩
  obtain ⟨σ,v,u⟩ := q _ a
  have j := Match.internal m b.mem v v
  exact u _ j (against_second _ _) (word.mpr
    ⟨j,Companion.widen b.sub (isFunc_iff_play.mpr ⟨_,rfl⟩)⟩)

theorem verdict (m : ModelsZFC M) (k : ν.toZFSet ∈ M) (o : Ω₀ ≤ ν)
    (g : DeterminedOD M ν.toZFSet) (d : OD M D) :
    Club M ν.toZFSet (fun L => L ∈ D) ↔ ¬ Club M ν.toZFSet (fun L => L ∉ D) := by
  refine ⟨?_,fun q => (side m.1 k o g d).resolve_right q⟩
  intro h q
  have w := Ordinal.toZFSet_subset_toZFSet_iff.mpr o
  obtain ⟨_,_,e,b⟩ := (h.meet q m k w).exists m k w
  exact b e

theorem hod_empty (m : ModelsZF M) : Fixed M ∅ = HOD M := by
  ext x
  rw [Fixed,Parameters.hereditary_iff m,HOD,mem_sep]
  constructor
  · rintro ⟨B,j,b,x',c⟩
    exact ⟨m.trans _ j x',_,j,x',b,fun y i => unparam m (c y i)⟩
  rintro ⟨_,B,j,x',b,c⟩
  exact ⟨_,j,b,x',fun y i => plain (c y i)⟩

theorem ord_subset (m : ModelsZF M) (l : L ∈ M) (o : a.IsOrdinal) (s : A ⊆ a) :
    A ∈ Fixed M L ↔ Def M (Params {L}) A := by
  refine ⟨Parameters.definable m,fun d => Parameters.introduce m (m.sing l) d ?_⟩
  exact fun _ h => Parameters.ord_mem m (m.trans _ d.1 h) (o.mem (s h))

def Agrees (M a L : Z) :=
  ∀ A ⊆ a, A ∈ Fixed M L ↔ A ∈ HOD M

def candidates (M a L : Z) := (space M a).sep fun A =>
  Def M (Params {L}) A ∧ ¬ OD M A

theorem agrees (m : ModelsZF M) (l : L ∈ M) (o : a.IsOrdinal) :
    Agrees M a L ↔ ¬ (candidates M a L).Nonempty := by
  constructor
  · rintro d ⟨A,h⟩
    obtain ⟨b,c,t⟩ := mem_sep.mp h
    have s := (in_space.mp b).1
    exact t (HOD.od ((d _ s).mp ((ord_subset m l o s).mpr c)))
  intro h A s
  rw [ord_subset m l o s]
  refine ⟨fun d => ?_,fun t => plain (HOD.od t)⟩
  have a : OD M A := by
    by_contra w
    exact h ⟨A,mem_sep.mpr ⟨in_space.mpr ⟨s,d.1⟩,d,w⟩⟩
  rw [← hod_empty m]
  exact (ord_subset m m.empty o s).mpr (plain a)

def Fresh (M o a L A : Z) :=
  (∀ x ∈ A, x ∈ a) ∧ From M L A ∧ ¬ From M o A

theorem fresh_code (o a l b : ι) :
    Expressible (fun M v => Fresh M (v o) (v a) (v l) (v b)) := by
  unfold Fresh
  apply Expressible.conj (by firstOrder)
  exact (from_code _ _).conj (from_code _ _).neg

theorem fresh (m : ModelsZF M) (l : L ∈ M) (d : A ∈ M) :
    Fresh M ∅ a L A ↔ A ∈ candidates M a L := by
  rw [Fresh,candidates,mem_sep,in_space,from_iff m l d,from_iff m m.empty d]
  exact and_congr ⟨fun h => ⟨fun _ i => h _ i,d⟩,fun h _ i => h.1 i⟩
    (and_congr Iff.rfl (not_congr ⟨unparam m,plain⟩))

theorem candidates_mem (m : ModelsZF M) (u : a ∈ M) (l : L ∈ M) :
    candidates M a L ∈ M := by
  have v := fresh_code (some (0 : Fin 3)) (some 1) (some 2) none
  have e : candidates M a L = (space M a).sep (Fresh M ∅ a L) := by
    ext A
    rw [mem_sep]
    exact ⟨fun h => ⟨(mem_sep.mp h).1,(fresh m l (mem_sep.mp h).2.1.1).mpr h⟩,
      fun h => (fresh m l (in_space.mp h.1).2).mp h.2⟩
  rw [e]
  exact v.sep m (m.power _ u) ![∅,a,L] (by intro j;fin_cases j;exact m.empty;exact u;exact l)

def BitRule (M o a i L : Z) :=
  ∃ Y ∈ M, (∀ A ∈ M, A ∈ Y ↔ Fresh M o a L A) ∧ ∃ A ∈ Y, First M L Y A ∧ i ∈ A

theorem bit_rule_code (o a i l : ι) :
    Expressible (fun M v => BitRule M (v o) (v a) (v i) (v l)) := by
  unfold BitRule
  apply Expressible.bound
  apply Expressible.conj
  · apply Expressible.univ
    apply Expressible.iff (by firstOrder)
    apply fresh_code
  apply Expressible.bounded
  exact (first_code _ _ _).conj (by firstOrder)

def bits (M K a : Z) := filterPairs (prod a (space M K)) (BitRule M ∅ a)

theorem bits_def (m : ModelsZF M) (k : K ∈ M) (o : K.IsOrdinal) (u : a ∈ M) (b : a.IsOrdinal) :
    OD M (bits M K a) := by
  have v : Def M (Params {∅}) a := parameter u (.inl b)
  have g : Def M (Params {∅}) K := parameter k (.inl o)
  exact unparam m (Parameters.pairs m v (g.power m)
    (((Pred.of_code m (bit_rule_code none (some none) (some (some none))
      (some (some (some ()))))).fix (own m.empty)).fix v))

theorem bits_at (m : ModelsZF M) (u : a ∈ M) (v : i ∈ a)
    (l : L ∈ M) (s : L ⊆ K) (p : First M L (candidates M a L) A) :
    pair i L ∈ bits M K a ↔ i ∈ A := by
  rw [bits,pair_filterPairs,and_iff_right (pair_mem_prod.mpr ⟨v,in_space.mpr ⟨s,l⟩⟩)]
  have t := candidates_mem m u l
  constructor
  · rintro ⟨Y,y,g,B,j,d,w⟩
    have e : Y = candidates M a L := by
      ext z
      exact ⟨fun h => (fresh m l (m.trans _ y h)).mp ((g _ (m.trans _ y h)).mp h),
        fun h => (g _ (m.trans _ t h)).mpr ((fresh m l (m.trans _ t h)).mpr h)⟩
    subst Y
    rwa [first_unique m t p d]
  exact fun h => ⟨_,t,fun _ j => (fresh m l j).symm,_,p.1,p,h⟩

end
end V3Reflection
