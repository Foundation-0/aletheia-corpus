import V3Reflection.Verdict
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

def answers (M K a R : Z) := a.sep (ClubTest M W₀ K R)

theorem answers_def (m : ModelsZF M) (k : K ∈ M) (o : K.IsOrdinal)
    (u : a ∈ M) (b : a.IsOrdinal) (r : OD M R) : OD M (answers M K a R) := by
  let P := fun M (v : Option (Fin 4) → Z) =>
    v none ∈ v (some 0) ∧ ClubTest M (v (some 1)) (v (some 2)) (v (some 3)) (v none)
  have e : Expressible P := (Expressible.member _ _).conj (club_code _ _ _ _)
  have p : Def M (Params {∅}) a := parameter u (.inl b)
  apply unparam m
  apply Def.subsets m p (show answers M K a R ⊆ a from sep_subset) e ![a,W₀,K,R]
  · intro j;fin_cases j;exact p;exact omega_def m;exact parameter k (.inl o);exact plain r
  intro z _
  rw [answers,mem_sep]
  rfl

def ballots (M K i R : Z) := (space M K).sep fun L => pair i L ∈ R

theorem ballots_def (m : ModelsZF M) (k : K ∈ M) (o : K.IsOrdinal)
    (u : i ∈ M) (b : i.IsOrdinal) (r : OD M R) : OD M (ballots M K i R) := by
  let P := fun (_ : Z) (v : Option (Fin 3) → Z) =>
    v none ∈ v (some 0) ∧ pair (v (some 1)) (v none) ∈ v (some 2)
  have e : Expressible P := by unfold P; firstOrder
  have p : Def M (Params {∅}) K := parameter k (.inl o)
  apply unparam m
  apply Def.subsets m (p.power m) (show ballots M K i R ⊆ space M K from sep_subset) e ![space M K,i,R]
  · intro j;fin_cases j;exact p.power m;exact parameter u (.inl b);exact plain r
  intro z _
  rw [ballots,mem_sep]
  rfl

def matching (M K a R D : Z) := filterPairs (prod a (space M K))
  (fun i L => pair i L ∈ R ↔ i ∈ D)

theorem matching_mem (m : ModelsZF M) (k : K ∈ M) (a' : a ∈ M)
    (r : R ∈ M) (d : D ∈ M) : matching M K a R D ∈ M := by
  let w := fun j : Fin 2 => some (some (some j))
  let P := fun (_ : Z) (v : Forcing.Three (Fin 2) → Z) =>
    pair (v (some none)) (v none) ∈ v (w 0) ↔ v (some none) ∈ v (w 1)
  have e : Expressible P := by unfold P;firstOrder
  have b : InModel M ![R,D] := by intro j;fin_cases j;exact r;exact d
  unfold matching
  exact Long.filter_in m (m.product a' (m.power _ k)) e b (fun _ _ _ => Iff.rfl)

theorem matching_club (m : ModelsZFC M) (k : ν.toZFSet ∈ M) (o : Ω₀ ≤ ν)
    (g : DeterminedOD M ν.toZFSet) (u : a ∈ M) (b : a.IsOrdinal) (r : OD M R)
    (i' : i ∈ a) :
    Club M ν.toZFSet (fun L =>
      pair i L ∈ matching M ν.toZFSet a R (answers M ν.toZFSet a R)) := by
  have d := ballots_def m.1 k (isOrdinal_toZFSet _) (m.1.trans _ u i') (b.mem i') r
  have e (L) (v : V3Main.Small M ν.toZFSet L) :
      L ∈ ballots M ν.toZFSet i R ↔ pair i L ∈ R := by
    rw [ballots,mem_sep,and_iff_right (in_space.mpr ⟨v.sub,v.mem⟩)]
  have q : i ∈ answers M ν.toZFSet a R ↔ Club M ν.toZFSet (fun L => pair i L ∈ R) := by
    rw [answers,mem_sep,and_iff_right i',club_iff m.1 k]
  have t (L) (v : V3Main.Small M ν.toZFSet L) :
      pair i L ∈ matching M ν.toZFSet a R (answers M ν.toZFSet a R) ↔
        (pair i L ∈ R ↔ i ∈ answers M ν.toZFSet a R) :=
    pair_filterPairs.trans (and_iff_right (pair_mem_prod.mpr ⟨i',in_space.mpr ⟨v.sub,v.mem⟩⟩))
  by_cases h : i ∈ answers M ν.toZFSet a R
  · exact (q.mp h).mono fun L v j => (t L v).mpr (iff_of_true j h)
  have f := (verdict m k o g d).not.mp (fun w => h (q.mpr (w.mono fun L v j => (e L v).mp j)))
  exact (not_not.mp f).mono fun L v j =>
    (t L v).mpr (iff_of_false (fun w => j ((e L v).mpr w)) h)

theorem one_ordinal (m : ModelsZFC M) (k : ν.toZFSet ∈ M) (o : Ω₀ ≤ ν)
    (g : DeterminedOD M ν.toZFSet) (u : a ∈ M) (b : a.IsOrdinal) (j : Lists M W₀ a) :
    Club M ν.toZFSet (Agrees M a) := by
  have r := bits_def m.1 k (isOrdinal_toZFSet _) u b
  have f := answers_def m.1 k (isOrdinal_toZFSet _) u b r
  have t := matching_mem m.1 k u r.1 f.1
  have h := Club.countable m k (Ordinal.toZFSet_subset_toZFSet_iff.mpr o) t u j
    (fun _ i => matching_club m k o g u b r i)
  apply h.mono
  intro L v q
  rw [agrees m.1 v.mem b]
  rintro ⟨A,c⟩
  obtain ⟨Y,d⟩ := first_exists m.1 v.mem (candidates_mem m.1 u v.mem) c (mem_sep.mp c).2.1
  obtain ⟨w,_,n⟩ := mem_sep.mp d.1
  apply n
  have s := (in_space.mp w).1
  have z : Y = answers M ν.toZFSet a (bits M ν.toZFSet a) := by
    ext i
    by_cases p : i ∈ a
    · exact (bits_at m.1 u p v.mem v.sub d).symm.trans (pair_filterPairs.mp (q i p)).2
    exact iff_of_false (fun j => p (s j)) (fun j => p (mem_sep.mp j).1)
  exact z.symm ▸ f

def countables (M K : Z) := K.sep (Lists M W₀)

theorem countables_mem (m : ModelsZF M) (k : K ∈ M) : countables M K ∈ M := by
  let P := fun (M : Z) (v : Option (Fin 1) → Z) => ∃ F ∈ M,
    (∀ x ∈ M, ∀ y ∈ M, ∀ z ∈ M, pair x y ∈ F → pair x z ∈ F → y = z) ∧
      Iteration.Covers (v (some 0)) (v none) F
  have c : Expressible P := by unfold P Iteration.Covers; firstOrder
  have e : countables M K = K.sep fun a => P M (bindVar a ![W₀]) := by
    ext a
    rw [countables,mem_sep,mem_sep]
    apply and_congr Iff.rfl
    constructor
    · exact fun ⟨_,j,u,h⟩ => ⟨_,j,fun _ _ _ _ _ _ v w => u v w,h⟩
    rintro ⟨F,j,u,h⟩
    exact ⟨_,j,fun _ _ _ v w => u _ (fst_in m.trans (m.trans _ j v))
      _ (snd_in m.trans (m.trans _ j v)) _ (snd_in m.trans (m.trans _ j w)) v w,h⟩
  rw [e]
  exact c.sep m k ![W₀] (by intro j;fin_cases j;exact m.omega_mem)

def agreed (M K : Z) := filterPairs (prod K (space M K))
  (fun a L => ¬ ∃ A ∈ M, Fresh M ∅ a L A)

theorem agreed_mem (m : ModelsZF M) (k : K ∈ M) : agreed M K ∈ M := by
  let w := fun j : Fin 1 => some (some (some j))
  let P := fun M (v : Forcing.Three (Fin 1) → Z) =>
    ¬ ∃ A ∈ M, Fresh M (v (w 0)) (v (some none)) (v none) A
  have c : Expressible P := by
    unfold P
    apply Expressible.neg
    apply Expressible.bound
    apply fresh_code
  have v : InModel M ![∅] := by intro j;fin_cases j;exact m.empty
  unfold agreed
  exact Long.filter_in m (m.product k (m.power _ k)) c v (fun _ _ _ => Iff.rfl)

theorem agreed_at (m : ModelsZF M) (o : K.IsOrdinal) (i : a ∈ K) (v : V3Main.Small M K L) :
    pair a L ∈ agreed M K ↔ Agrees M a L := by
  rw [agreed,pair_filterPairs,and_iff_right (pair_mem_prod.mpr ⟨i,in_space.mpr ⟨v.sub,v.mem⟩⟩),
    agrees m v.mem (o.mem i)]
  apply not_congr
  exact ⟨fun ⟨_,j,h⟩ => ⟨_,(fresh m v.mem j).mp h⟩,
    fun ⟨_,h⟩ => ⟨_,(mem_sep.mp h).2.1.1,(fresh m v.mem (mem_sep.mp h).2.1.1).mpr h⟩⟩

def Agreement (M L : Z) := ∀ a ∈ L, Lists M W₀ a → Agrees M a L

theorem simultaneous_agreement (m : ModelsZFC M) (k : ν.toZFSet ∈ M) (o : Ω₀ ≤ ν)
    (g : DeterminedOD M ν.toZFSet) :
    Club M ν.toZFSet (Agreement M) := by
  have s := Ordinal.toZFSet_subset_toZFSet_iff.mpr o
  have t : ∀ i ∈ countables M ν.toZFSet, Club M ν.toZFSet (fun L => pair i L ∈ agreed M ν.toZFSet) := by
    intro i h
    obtain ⟨j,l⟩ := mem_sep.mp h
    exact (one_ordinal m k o g (m.1.trans _ k j) ((isOrdinal_toZFSet _).mem j) l).mono
      fun _ v d => (agreed_at m.1 (isOrdinal_toZFSet _) j v).mpr d
  have q := Club.diagonal m k s (agreed_mem m.1 k) (countables_mem m.1 k) sep_subset t
  exact q.mono fun _ l h _ i v => (agreed_at m.1 (isOrdinal_toZFSet _) (l.sub i) l).mp
    (h _ (mem_sep.mpr ⟨l.sub i,v⟩) i)

end
end V3Reflection
