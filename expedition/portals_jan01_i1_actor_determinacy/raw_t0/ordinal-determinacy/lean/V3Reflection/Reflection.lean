import V3Reflection.Pool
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

open UniversalDet.Boundary (numTable)
local notation "P₀" => Positions M W₀
local notation "B₀" => Book M
local notation "F₀" => rounds Seat.first
local notation "S₀" => rounds Seat.second
local notation "R₀" => reals M

def carrier (o : Bool) (M L x : Z) :=
  if o then observed M L x else lower M x

theorem carrier_ideal (m : ModelsZF M) (l : L ∈ M) (i : x ∈ R₀) (o : Bool) :
    Ideal M (carrier o M L x) := by
  cases o
  · exact lower_ideal m i
  exact observed_ideal m l (word.mp i).1

theorem carrier_self (m : ModelsZF M) (l : L ∈ M) (i : x ∈ R₀) (o : Bool) :
    x ∈ carrier o M L x := by
  cases o
  · exact (lower_iff m i).mpr (Computes.refl i)
  exact in_observed m l i

theorem carrier_stable (m : ModelsZF M) (l : L ∈ M) (i : x ∈ R₀) (o : Bool)
    (a : z ∈ carrier o M L x) (d : Computes z x) :
    carrier o M L x = carrier o M L z := by
  have b := (carrier_ideal m l i o).sub a
  cases o
  · have u := (lower_iff m i).mp a
    change lower M x = lower M z
    ext y
    rw [lower_iff m i,lower_iff m b]
    exact ⟨d.trans,u.trans⟩
  exact observed_stable m l i a d

def Generates (o : Bool) (M w T R L z Y : Z) := if o then Witnesses M w L z Y
  else ∀ y ∈ M, y ∈ Y ↔ y ∈ R ∧ Reduction M w T z y

theorem generates_code (o : Bool) (w t r l z y : ι) :
    Expressible (fun M v => Generates o M (v w) (v t) (v r) (v l) (v z) (v y)) := by
  cases o
  · simp only [Generates,Bool.false_eq_true,ite_false]
    apply Expressible.univ
    apply Expressible.iff (by firstOrder)
    apply Expressible.conj (by firstOrder)
    apply reduction_code
  exact witnesses_code _ _ _ _

theorem generates (m : ModelsZF M) (l : L ∈ M) (i : z ∈ R₀) (a : Y ∈ M) (o : Bool) :
    Generates o M W₀ (numTable M) R₀ L z Y ↔ Y = carrier o M L z := by
  cases o
  · simp only [Generates,carrier,Bool.false_eq_true,ite_false]
    constructor
    · intro q
      ext y
      rw [lower,mem_sep]
      constructor
      · intro h
        obtain ⟨b,e⟩ := (q _ (m.trans _ a h)).mp h
        exact ⟨b,(reduced m i b).mp e⟩
      rintro ⟨b,e⟩
      exact (q _ (word.mp b).1).mpr ⟨b,(reduced m i b).mpr e⟩
    rintro rfl y _
    rw [lower,mem_sep]
    exact and_congr_right fun h => (reduced m i h).symm
  exact (witnesses m l (word.mp i).1 a).trans (and_iff_right i)

def violations (M L Y : Z) := (pool M L Y).sep fun A => ¬ Settled Y A

theorem violations_mem (m : ModelsZF M) (l : L ∈ M) (h : Ideal M Y) :
    violations M L Y ∈ M := by
  have a := h.mem
  have q := pool_def m (left_def m l a) (right_def m l a)
  let v := ![W₀,P₀,B₀,F₀,S₀,Y]
  have e := (decided_code (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) none).neg.sep m q.1 v
    (by intro j;fin_cases j;exact m.omega_mem;exact positions_in m m.omega_mem; exact book_mem m
        exact rounds_mem m _;exact rounds_mem m _;exact a)
  have z : violations M L Y = (pool M L Y).sep fun A => ¬ Decided W₀ P₀ B₀ F₀ S₀ Y A := by
    ext A
    rw [violations,mem_sep,mem_sep,decided m h]
  rw [z]
  exact e

def LocalChoice (o : Bool) (M w T R P B F S L z A : Z) :=
  ∃ Y ∈ M, Generates o M w T R L z Y ∧ ∃ p ∈ M, p = pair L Y ∧ ∃ V ∈ M,
    (∀ a ∈ M, a ∈ V ↔ (∀ u ∈ a, u ∈ Y) ∧ From M p a ∧ ¬ Decided w P B F S Y a) ∧ First M p V A

theorem local_choice_code (o : Bool) (w t r p b f s l z a : ι) :
    Expressible (fun M v =>
      LocalChoice o M (v w) (v t) (v r) (v p) (v b) (v f) (v s) (v l) (v z) (v a)) := by
  unfold LocalChoice
  apply Expressible.bound
  apply Expressible.conj (generates_code _ _ _ _ _ _ _)
  apply Expressible.bound
  apply Expressible.conj (by firstOrder)
  apply Expressible.bound
  apply Expressible.conj _ (first_code _ _ _)
  apply Expressible.univ
  apply Expressible.iff (by firstOrder)
  apply Expressible.conj (by firstOrder)
  exact (from_code _ _).conj (decided_code _ _ _ _ _ _ _).neg

def selected (M L Y A : Z) := First M (pair L Y) (violations M L Y) A

theorem local_choice (m : ModelsZF M) (l : L ∈ M) (i : z ∈ R₀) (o : Bool) :
    LocalChoice o M W₀ (numTable M) R₀ P₀ B₀ F₀ S₀ L z A ↔
      selected M L (carrier o M L z) A := by
  have a := carrier_ideal m l i o
  have v := violations_mem m l a
  let Y := carrier o M L z
  have e (b) (j : b ∈ M) :
      b ∈ violations M L Y ↔
        (∀ u ∈ b, u ∈ Y) ∧ From M (pair L Y) b ∧ ¬ Decided W₀ P₀ B₀ F₀ S₀ Y b := by
    rw [violations,mem_sep,pool_iff,from_iff m (m.ordered l a.mem) j,decided m a]
    exact ⟨fun h => ⟨fun _ k => h.1.1 k,h.1.2,h.2⟩,fun h => ⟨⟨fun _ k => h.1 _ k,h.2.1⟩,h.2.2⟩⟩
  constructor
  · rintro ⟨J,j,t,_,_,rfl,V,u,b,d⟩
    obtain rfl := (generates m l i j o).mp t
    have eq : V = violations M L Y := by
      ext y
      exact ⟨fun h => (e _ (m.trans _ u h)).mpr ((b _ (m.trans _ u h)).mp h),
        fun h => (b _ (m.trans _ v h)).mpr ((e _ (m.trans _ v h)).mp h)⟩
    subst V
    exact d
  exact fun h => ⟨_,a.mem,(generates m l i a.mem o).mpr rfl,_,m.ordered l a.mem,rfl,_,v,e,h⟩

def contest (o : Bool) (M L : Z) := (reals M).sep fun z =>
  ∃ A ∈ M, selected M L (carrier o M L z) A ∧
    ∃ u ∈ reals M, Primary M W₀ (numTable M) z u ∧ u ∈ A

theorem contest_def (m : ModelsZF M) (l : L ∈ M) (o : Bool) :
    Def M (Params {L}) (contest o M L) := by
  let P := fun (M : Z) (v : Option (Fin 8) → Z) =>
    v none ∈ v (some 2) ∧ ∃ A ∈ M, LocalChoice o M (v (some 0)) (v (some 1))
      (v (some 2)) (v (some 3)) (v (some 4)) (v (some 5)) (v (some 6)) (v (some 7)) (v none) A ∧
      ∃ u ∈ v (some 2), Primary M (v (some 0)) (v (some 1)) (v none) u ∧ u ∈ A
  have code : Expressible P := by
    unfold P Primary Triple
    apply Expressible.conj (by firstOrder)
    apply Expressible.bound
    apply Expressible.conj (local_choice_code _ _ _ _ _ _ _ _ _ _ _) (by firstOrder)
  apply Def.subsets m (reals_def m) (show contest o M L ⊆ R₀ from sep_subset)
    code ![W₀,numTable M,R₀,P₀,B₀,F₀,S₀,L]
  · intro i; fin_cases i
    exact omega_def m; exact plain (table_def m); exact reals_def m; exact plain (positions_od m)
    exact plain (book_od m); exact plain (rounds_od m _);exact plain (rounds_od m _);exact own l
  intro z _
  change z ∈ R₀ ∧ (∃ A ∈ M, LocalChoice o M W₀ (numTable M) R₀ P₀ B₀ F₀ S₀ L z A ∧
    ∃ u ∈ R₀, Primary M W₀ (numTable M) z u ∧ u ∈ A) ↔ _
  rw [contest,mem_sep]
  apply and_congr_right
  intro i
  simp only [local_choice m l i]

theorem contest_at (m : ModelsZF M) (l : L ∈ M) {z : Stream} (i : playZ z ∈ R₀)
    {o : Bool} (d : selected M L (carrier o M L (playZ z)) A) :
    playZ z ∈ contest o M L ↔ playZ (ordinary ∘ z) ∈ A := by
  rw [contest,mem_sep,and_iff_right i]
  have a := violations_mem m l (carrier_ideal m l i o)
  constructor
  · rintro ⟨_,_,q,y,h,r,v⟩
    obtain rfl := first_unique m a d q
    obtain ⟨y,_,rfl⟩ := as_play h
    rwa [(primary m _ _).mp r]
  exact fun k => ⟨_,m.trans _ a d.1,d,_,(real_ideal m).down i (ordinary_le z),
    (primary m _ _).mpr rfl,k⟩

theorem reflects (m : ModelsZF M) (l : L ∈ M) (h : DeterminedFrom M L W₀) (o : Bool) :
    Cone M (fun x => FamilyWins M L (carrier o M L x)) := by
  have d := contest_def m l o
  obtain ⟨i,p,b,c⟩ := coded_winner m (h _ (payoff_of_sub m d.1 sep_subset) d)
  refine ⟨_,b,?_⟩
  intro x u w A j
  by_contra k
  have e := carrier_ideal m l u o
  have a : A ∈ violations M L (carrier o M L x) := mem_sep.mpr ⟨j,k⟩
  obtain ⟨B,f⟩ := first_exists m (m.ordered l e.mem) (violations_mem m l e) a (pool_iff.mp j).2
  apply (mem_sep.mp f.1).2
  obtain ⟨r,_,rfl⟩ := as_play u
  have q := carrier_self m l u o
  apply simulate_ideal (i := i) e (e.down q w) q
  intro z s t y
  have v : selected M L (carrier o M L (playZ z)) B := by
    rw [← carrier_stable m l u o s t]
    exact f
  exact (contest_at m l (e.sub s) v).symm.trans (c z (e.sub s) y)

theorem one_cone (m : ModelsZF M) (l : L ∈ M) (h : DeterminedFrom M L W₀) :
    Cone M (fun x => FamilyWins M L (observed M L x) ∧ FamilyWins M L (lower M x)) :=
  (reflects m l h true).and m (reflects m l h false)

end
end V3Reflection
