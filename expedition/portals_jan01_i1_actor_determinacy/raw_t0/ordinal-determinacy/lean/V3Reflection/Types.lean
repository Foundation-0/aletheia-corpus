import V3Reflection.Exact
import V3Reflection.Grounds
import V3Main.Eventual

/- Independent examples at the printed hypotheses. These declarations exercise the
   signatures and the definitions of the stronger bundled conclusions. -/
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

open CanonicalContinuum.Arithmetic
local notation "Λ" => κ.toZFSet
local notation "N₀" => ν.toZFSet
local notation "J₀" => Parameters.hereditary M T
local notation "Pw" => Matrix.space

-- 22.1. The uniform formula precedes even the choice of universe and ground.
example :
    ∃ φ : Form (Fin 3), ∀ V U, Geology.Ground U V →
    ∃ b : UniversalDet.Ord, b.toZFSet ∈ V ∧
    (∃ p ∈ rankIn V b, Validation.candidate V p = U) ∧
    Obstruction.core V (rankIn V b) ⊆ U ∧
    ∀ r : ℕ → Z, seqZ r ∈ V → (∀ i, (r i).IsOrdinal) → seqZ r ∉ U →
    ∃ a : UniversalDet.Ord, a.toZFSet ∈ V ∧ ∀ κ > a, Omega.Big V κ →
      ∃ A, IsPayoff V κ.toZFSet A ∧ OD V A ∧ ¬ WinnerIn V κ.toZFSet A ∧
        (∀ p ∈ V, Holds V φ ![b.toZFSet,κ.toZFSet,p] ↔ p ∈ A) ∧
        ∀ p : Play (Letter κ.toZFSet), playZ p ∈ V →
          (playZ p ∈ A ↔
            (∃ i, turn i = .second ∧ ¬ Obstruction.Good p i ∧ ∀ n < i, Obstruction.Good p n) ∨
            (∀ i j, i < j → (p i).val ∈ (p j).val) ∧
            ∃ q : Play (Letter κ.toZFSet), playZ q ∈ Obstruction.core V (rankIn V b) ∧
              ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ n, q n = p (f n)) :=
  obstruction_formula

example (m : ModelsZF V) (i : J ∈ V) :
    x ∈ Obstruction.core V J ↔ x ∈ V ∧ ∀ p ∈ J,
    Geology.Ground (Validation.candidate V p) V → x ∈ Validation.candidate V p :=
  core_is_intersection m i

-- 22.2. No V-countable ordinal sequence is excluded by a bound on its range.
example (d : ∀ α : UniversalDet.Ord, α.toZFSet ∈ V →
    ∃ κ > α, Omega.Big V κ ∧ ∀ A, IsPayoff V κ.toZFSet A → OD V A → WinnerIn V κ.toZFSet A) :
    (∀ r : ℕ → Z, seqZ r ∈ V → (∀ n, (r n).IsOrdinal) → seqZ r ∈ Obstruction.mantle V) ∧
    Collapse.reals V = Collapse.reals (Obstruction.mantle V) ∧
    ∀ M, Geology.Ground M V →
      (∀ r : ℕ → Z, seqZ r ∈ V → (∀ n, (r n).IsOrdinal) → seqZ r ∈ M) ∧
      OldPlays M V ∧ Collapse.reals V = Collapse.reals M ∧ reals V = reals M :=
  every_ground d

example {Ω : Cardinal.{0}} (w : Integration.Joint Ω D K W) :
    OrdinalLists W (Obstruction.mantle W) ∧
    (∀ U, Geology.Ground U W → OrdinalLists W U ∧ OldPlays U W ∧
        Collapse.reals W = Collapse.reals U ∧ reals W = reals U) ∧
    (∃ r ∈ Obstruction.mantle W, r ⊆ W₀ ∧ r ∉ HOD W) ∧ ¬ Geology.Ground (HOD W) W :=
  restored_grounds w

example (g : Geology.Ground M V) (h : x ∈ V) (s : x ⊆ W₀) (n : x ∉ M) :
    ¬ Obstruction.Often V ∧ ¬ UniversalOD V := of_new_real g h s n

-- 22.3. The lists of parameters are quantified separately for each constituent.
example (m : ModelsZF M) :
    x ∈ J₀ ↔ ∃ B ∈ M, B.IsTransitive ∧ x ∈ B ∧
      ∀ y ∈ B, y ∈ M ∧ ∃ (ι : Type) (_ : Fintype ι) (f : ι → Z) (φ : Form (Unit ⊕ ι)),
        InModel M f ∧ (∀ i, (f i).IsOrdinal ∨ f i ∈ T) ∧
        ∀ v, InModel M v → (Holds M φ (Sum.elim v f) ↔ v () = y) :=
  hereditary_parameters m

example (m : ModelsZF M) (o : OD M T) (k : T ∈ J₀) :
    ModelsZF J₀ ∧ HOD M ⊆ J₀ ∧ J₀ ⊆ M ∧ (∀ x ∈ M, x.IsOrdinal → x ∈ J₀) ∧
    ∀ P R G, Base J₀ P R → Generic J₀ P R G → ModelsZFC (extension J₀ G) →
      Geology.Ground (HOD M) (extension J₀ G) := parameter_reduction m o k

-- 22.4 and the following AD and HOD observations.
example (m : ModelsZFC M) (d : UniversalOD M) :
    (∀ X ∈ M, ∃ a ∈ M, ¬ Def M (fun y => y.IsOrdinal ∨ y ∈ X) a) ∧
    (∀ α : UniversalDet.Ord, α.toZFSet ∈ M →
      ∃ a ∈ M, ¬ Def M (fun y => y.IsOrdinal ∨ y ∈ rankIn M α) a) ∧
    (∃ r ∈ Obstruction.mantle M, r ⊆ W₀ ∧ r ∉ HOD M) ∧ ¬ Geology.Ground (HOD M) M :=
  rank_escape m d

example (m : ModelsZF M) (d : Boundary.AD M) :
    ∃ r ∈ Pw M W₀, ¬ OD M r ∧ r ∉ HOD M := ad_omits m d

example (m : ModelsZF M) (d : Boundary.AD M ∨ UniversalOD M) :
    ∃ r ∈ sequences M W₀, r ∉ HOD M := baire_omits m d

example (m : ModelsZF M) (d : Boundary.AD M) (o : OD M T) (k : T ∈ J₀)
    (r : (∀ x ∈ Pw M W₀, x ∈ J₀) ∨ ∀ x ∈ sequences M W₀, x ∈ J₀) :
    ∀ P R G, Base J₀ P R → Generic J₀ P R G → ModelsZFC (extension J₀ G) →
      Geology.Ground (HOD M) (extension J₀ G) ∧
      (∃ x ∈ extension J₀ G, x ⊆ W₀ ∧ x ∉ HOD M) ∧
      ¬ Obstruction.Often (extension J₀ G) ∧ ¬ UniversalOD (extension J₀ G) :=
  ad_parameters m d o k r

example (m : ModelsZF M) :
    let T := Pw M (Pw M W₀)
    let I := Parameters.hereditary M T
    OD M T ∧ T ∈ I ∧ ModelsZF I ∧ Pw I W₀ = Pw M W₀ ∧ (Boundary.AD M → Blocked M T) :=
  cantor_parameters m

example (m : ModelsZF M) :
    let T := Pw M (sequences M W₀)
    let I := Parameters.hereditary M T
    OD M T ∧ T ∈ I ∧ ModelsZF I ∧ sequences I W₀ = sequences M W₀ ∧
    (Boundary.AD M → Blocked M T) :=
  baire_parameters m

-- 22.5–6. The family and ordinal cutoff are chosen before the model N.
example (m : ModelsZF M) (p : Play (Letter K)) (v : playZ p ∈ M) :
    playZ p ∈ OwnMoves.payoff M K X ↔
    (∃ i, turn i = .second ∧ ¬ Obstruction.Good p i ∧ ∀ n < i, Obstruction.Good p n) ∨
    Obstruction.Increasing p ∧ playZ (fun n => p (2*n)) ∈ X :=
  own_score m p v

example (m : ModelsZFC M) (k : Λ ∈ M) (l : Order.IsSuccLimit κ)
    (c : ¬ Omega.CofOmega M κ) (i : X ∈ M) (x : OwnMoves.MeetsClubs M X κ)
    (d : WinnerIn M Λ (OwnMoves.payoff M Λ X)) :
    Wins M Λ (OwnMoves.payoff M Λ X) .first ∧
    ∃ C, Omega.Club M κ C ∧ ∀ δ < κ, δ.toZFSet ∈ C → Omega.CofOmega M δ →
    ∀ r ∈ sequences M (natZ 2), ∃ G Y f,
      Branches.Copy M Λ G Y f ∧ Branches.AtLevel Λ δ.toZFSet X (support r) Y ∧
      Branches.Compact M Λ Y ∧ Branches.Perfect M Λ Y ∧
      (∀ a b : Play (Letter Λ), playZ a ∈ Y → playZ b ∈ Y → a ≠ b →
        Set.Finite (Set.range (fun n => (a n).val) ∩ Set.range (fun n => (b n).val))) ∧
      ∀ N, ModelsZF N → ∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → a ∈ N → b ∈ N → r ∈ N :=
  perfect m k l c i x d

example (m : ModelsZF M) (a : x ∈ M) (b : y ∈ M) :
    OwnMoves.comparison x y ∈ M ∧ W₀ \ OwnMoves.comparison x y ∈ M ∧
    ∀ r, r ⊆ W₀ → (Branches.SameTail r (OwnMoves.comparison x y) ∨
      Branches.SameTail r (W₀ \ OwnMoves.comparison x y)) → r ∈ M :=
  modified_comparisons m a b

example (m : ModelsZFC M) (d : UniversalOD M) (i : Λ ∈ M) (l : Order.IsSuccLimit κ)
    (c : ¬ Omega.CofOmega M κ) :
    ∃ C, Omega.Club M κ C ∧ ∀ A ∈ HOD M, A ⊆ C → Set.Finite (A : Set Z) :=
  avoid m d i l c

-- 22.7 and 22.8(i). Exactly one cone for ambient reflection and both equalities.
example (m : ModelsZF M) (i : x ∈ reals M) (j : y ∈ reals M) :
    (rows M x = rows M y ↔ x ∈ rows M y ∧ y ∈ rows M x) ∧
    (rows M x = rows M y → Fixed M x = Fixed M y) :=
  ⟨criterion m i j,same m i j⟩

example (m : ModelsZF M) (i : x ∈ reals M) (a : OD T₀ A) :
    Def M (Long.Params {rows M x}) A := od_lift m i a

example (m : ModelsZF M) (d : DeterminedOD M W₀) (h : RowAssignment M F)
    (u : ∀ x ∈ reals M, ∃ A, pair x A ∈ F) :
    ∃ b : Seat, ∃ t ∈ reals M, ∀ x ∈ reals M, Computes x t →
      ∀ A, pair x A ∈ F → Wins (Fixed M x) W₀ A b ∧
        ∃ p : Stream, Computes x (playZ p) ∧ Succeeds (rows M x) A b p :=
  assignment_cone m d h u

example (m : ModelsZFC M) (d : ∀ A, IsPayoff M W₀ A → OD M A → WinnerIn M W₀ A) :
    ∃ t ∈ reals M, ∀ x ∈ reals M, Computes x t →
      (∀ A ⊆ rows M x, Def M (Long.Params {rows M x}) A →
        IsPayoff (Fixed M x) W₀ A ∧ WinnerIn (Fixed M x) W₀ A) ∧
      (∀ F, RowAssignment M F → ∀ A, pair x A ∈ F →
        IsPayoff (Fixed M x) W₀ A ∧ WinnerIn (Fixed M x) W₀ A) ∧
      ModelsZFC (Fixed M x) ∧
      (∃ α β, Next (Fixed M x) Ω₀ α ∧ Next (Fixed M x) α β ∧
        EqualSize (Fixed M x) α.toZFSet (Pw (Fixed M x) W₀) ∧
        EqualSize (Fixed M x) β.toZFSet (Pw (Fixed M x) α.toZFSet)) ∧
      ∀ A, IsPayoff (Fixed M x) W₀ A → OD (Fixed M x) A → WinnerIn (Fixed M x) W₀ A :=
  first_reflection m d

-- General counting and signed comparisons. The relations must belong to T.
example (m : ModelsZF M) (i : x ∈ M) (a : Y ∈ T₀) :
    ((Pw M Y).sep fun A => Def M (Long.Params {Y}) A) ∈ T₀ := family_mem m i a

example (m : ModelsZF M) (i : x ∈ M) (a : Y ∈ T₀) (b : x ∈ Y)
    (w : ∀ u ∈ Y, IsFunc W₀ K u) (j : Interleaves Y) :
    sectionGraph T₀ Y x (family M Y) ∈ T₀ ∧
    Approx.Surjects (family M Y) (Pw T₀ Y) (sectionGraph T₀ Y x (family M Y)) :=
  arbitrary_sections m i a b w j

example (m : ModelsZF M) (i : x ∈ M) (a : Y ∈ T₀) (b : x ∈ Y)
    (w : ∀ u ∈ Y, IsFunc W₀ K u) (j : Interleaves Y) (k : α.toZFSet ∈ T₀)
    (e : EqualSize T₀ α.toZFSet Y) (n : Next T₀ α β)
    (l : Lists T₀ β.toZFSet (family M Y)) :
    EqualSize T₀ β.toZFSet (Pw T₀ α.toZFSet) :=
  arbitrary_counting m i a b w j k e n l

example (m : ModelsZFC T) (a : A ∈ T) (r : R ∈ T) (k : α.toZFSet ∈ T)
    (w : Ω₀ ≤ α) (n : Next T α β) (s : Lists T α.toZFSet R) (e : C ∈ T)
    (u : ∀ y ∈ A, ∀ b ∈ R, ∀ x ∈ A, ∀ z ∈ A,
      pair x (pair b y) ∈ C → pair z (pair b y) ∈ C → x = z)
    (h : ∀ x ∈ A, ∀ y ∈ A,
      (∃ b ∈ R, pair x (pair b y) ∈ C) ∨ ∃ b ∈ R, pair y (pair b x) ∈ C) :
    Lists T β.toZFSet A := V3Main.arrows m a r k w n s e u h

example (m : ModelsZFC M) (i : Ideal M I) (a : A ∈ M) (s : ∀ X ∈ A, X ⊆ I)
    (k : α.toZFSet ∈ M) (w : Ω₀ ≤ α) (n : Next M α β) (l : Lists M α.toZFSet I)
    (d : ∀ X ∈ A, ∀ Y ∈ A, Settled I (duel I X Y)) :
    Lists M β.toZFSet A := compare_bound m i a s k w n l d

-- 22.8(ii). The list of definable reals is in M and indexed by M's first uncountable.
example (m : ModelsZFC M) (k : N₀ ∈ M) (w : Ω₀ ≤ ν)
    (g : DeterminedOD M N₀) (i : z ∈ sequences M N₀) :
    (∃ y ∈ sequences M N₀,
      (∀ n : ℕ, ∀ a, pair (natZ (2*n)) a ∈ y ↔ pair (natZ n) a ∈ z) ∧
       Fixed M z ⊆ Fixed M y ∧ Good (Fixed M y)) ∧
    ∀ α, Next M Ω₀ α →
       Lists M α.toZFSet ((reals M).sep fun r => Def M (Long.Params {z}) r) :=
  ordinal_games m k w g i

example (a : Next T₀ Ω₀ α) (b : Next M Ω₀ β) : α ≤ β := omega1_le a b

-- 22.9. Club quantification, OD(L), one cone for the three conclusions,
-- and simultaneous equality, written without the AlphabetResults abbreviation.
example (m : ModelsZFC M) (k : N₀ ∈ M) (w : Ω₀ ≤ ν)
    (d : ∀ A, IsPayoff M N₀ A → OD M A → WinnerIn M N₀ A) :
    (∃ F ∈ M, IsFunc (prod W₀ (Positions M N₀)) N₀ F ∧
      ∀ L, V3Main.Small M N₀ L → V3Main.Closed M N₀ F L →
        (∀ A, IsPayoff M L A → Def M (Long.Params {L}) A → WinnerIn M L A) ∧
        (∀ A, IsPayoff M W₀ A → Def M (Long.Params {L}) A → WinnerIn M W₀ A) ∧
        (∃ t ∈ reals M, ∀ r ∈ reals M, Computes r t →
          (ModelsZFC (Fixed M (pair L r)) ∧ LocalArithmetic (Fixed M (pair L r)) ∧
            DeterminedOD (Fixed M (pair L r)) W₀) ∧
          ∀ A ∈ pool M L (rows M (pair L r)),
            IsPayoff (Fixed M (pair L r)) W₀ A ∧ WinnerIn (Fixed M (pair L r)) W₀ A) ∧
        (∀ a ∈ L, Lists M W₀ a → ∀ A ⊆ a, A ∈ Fixed M L ↔ A ∈ HOD M) ∧
        reals (Fixed M L) = reals (HOD M)) ∧
    ∀ z ∈ sequences M N₀, Enhanced M N₀ z ∧ ∀ α, Next M Ω₀ α → Lists M α.toZFSet (rows M z) :=
  letters m k w d

example (m : ModelsZF M) (k : N₀ ∈ M) (w : Ω₀ ≤ ν)
    (d : DeterminedOD M N₀) (o : OD M F) (u : UniqueValues F) :
    ∃ b, V3Main.Club M N₀ (fun L => ∀ A, pair L A ∈ F → Wins M L A b) :=
  assignment m k w d o u

example (m : ModelsZF M) (k : N₀ ∈ M) (w : Ω₀ ≤ ν) (d : DeterminedOD M N₀) :
    V3Main.Club M N₀ (fun L => DeterminedFrom M L L ∧ DeterminedFrom M L W₀) :=
  alphabet_determination m k w d

example (m : ModelsZF M) (l : L ∈ M)
    (d : ∀ A, IsPayoff M W₀ A → Def M (Long.Params {L}) A → WinnerIn M W₀ A) :
    Cone M (fun x => Good (Fixed M (pair L x)) ∧
      ∀ A ∈ ((Pw M (rows M (pair L x))).sep
          fun A => Def M (Long.Params {pair L (rows M (pair L x))}) A),
      IsPayoff (Fixed M (pair L x)) W₀ A ∧ WinnerIn (Fixed M (pair L x)) W₀ A) :=
  relative_cone m l d

example (m : ModelsZFC M) (k : N₀ ∈ M) (w : Ω₀ ≤ ν)
    (d : DeterminedOD M N₀) (r : z ∈ sequences M N₀) :
    ∃ L, V3Main.Small M N₀ L ∧ AlphabetResults M L ∧ z ∈ sequences M L ∧
      ∃ E ∈ M, Approx.Surjects W₀ L E ∧ Collapse.One W₀ E ∧
      ∃ x ∈ reals M, ∃ y ∈ sequences M N₀,
        (∀ n : ℕ, ∀ a, pair (natZ (2*n)) a ∈ y ↔ pair (natZ n) a ∈ z) ∧
        (∀ n : ℕ, ∀ a, pair (natZ (4*n+1)) a ∈ y ↔ pair (natZ n) a ∈ E) ∧
        (∀ n : ℕ, ∀ a, pair (natZ (4*n+3)) a ∈ y ↔ pair (natZ n) a ∈ x) ∧
        Fixed M y = Fixed M (pair L x) ∧ Fixed M z ⊆ Fixed M y ∧
        rows M z ⊆ rows M y ∧ Good (Fixed M y) :=
  prescribed m k w d r

example (m : ModelsZFC M) (k : N₀ ∈ M) (w : Ω₀ ≤ ν) (d : DeterminedOD M N₀)
    (o : OD M D) :
    (V3Main.Club M N₀ (fun L => L ∈ D) ↔ ¬ V3Main.Club M N₀ (fun L => L ∉ D)) :=
  verdict m k w d o

example (m : ModelsZFC M) (k : N₀ ∈ M) (w : Ω₀ ≤ ν) (d : DeterminedOD M N₀)
    (i : a ∈ M) (o : a.IsOrdinal) (c : Lists M W₀ a) :
    V3Main.Club M N₀ (fun L => ∀ A ⊆ a, A ∈ Fixed M L ↔ A ∈ HOD M) :=
  one_ordinal m k w d i o c

example (m : ModelsZFC M) (k : N₀ ∈ M) (w : Ω₀ ≤ ν) (d : DeterminedOD M N₀) :
    V3Main.Club M N₀ (fun L => ∀ a ∈ L, Lists M W₀ a → ∀ A ⊆ a, A ∈ Fixed M L ↔ A ∈ HOD M) :=
  simultaneous_agreement m k w d

example (m : ModelsZF M) (i : L ∈ M) (a : ∀ A ⊆ W₀, A ∈ Fixed M L ↔ A ∈ HOD M) :
    sequences (Fixed M L) W₀ = sequences (HOD M) W₀ := reals_agree m i a

-- 22.10. No countability or closure hypothesis beyond the stated Turing ideal.
example (m : ModelsZF M) :
    Ideal M I ↔ I ∈ M ∧ I ⊆ reals M ∧ I.Nonempty ∧
      (∀ x ∈ I, ∀ y ∈ reals M, Computes x y → y ∈ I) ∧
      ∀ p q : Stream, playZ p ∈ I → playZ q ∈ I → playZ (zipped p q) ∈ I :=
  ideal_iff m

example (m : ModelsZFC M) (d : ∀ A, IsPayoff M W₀ A → OD M A → WinnerIn M W₀ A) :
    ∃ t ∈ reals M,
      (∀ I, Ideal M I → t ∈ I →
        (∀ A, IsPayoff M W₀ A → OD M A →
          ∃ i, ∃ p : Stream, playZ p ∈ I ∧
            ∀ z : Stream, playZ (track (other i) z) ∈ I →
              UniversalDet.Follows i (policy p) z → Companion.Outcome i A (playZ z)) ∧
        ∃ α β : UniversalDet.Ord, α.toZFSet ∈ M ∧ Ω₀ ≤ α ∧
          EqualSize M α.toZFSet I ∧ Next M α β ∧
          Lists M β.toZFSet ((Pw M I).sep fun B =>
            ∃ A ∈ M, IsPayoff M W₀ A ∧ OD M A ∧ B = A ∩ I)) ∧
      ∀ F, V3Main.Increasing M F → ∀ u, pair (natZ 0) u ∈ F → Computes u t →
      ∀ A, IsPayoff M W₀ A → OD M A →
        (∀ x ∈ reals M, ∀ y ∈ reals M, Computes x y → Computes y x → (x ∈ A ↔ y ∈ A)) →
        ∃ n : ℕ, ∀ j : ℕ, n ≤ j → ∀ x y,
          pair (natZ n) x ∈ F → pair (natZ j) y ∈ F → (x ∈ A ↔ y ∈ A) :=
  V3Main.ideal_theorem m d

-- 22.11. No external countability of the ground and no designated top.
example (m : ModelsZFC M) (a : X ∈ M) (b : Seat) :
    Weak.Can M X A b ↔ Wins M X A b := referee_winner m a b

example (m : ModelsZFC B) (p : GroundOrder B P R)
    (c : ∀ f : Play (Letter P), playZ f ∈ B →
      (∀ n, relates R (f (n+1)).val (f n).val) → ∃ a ∈ P, ∀ n, relates R a (f n).val)
    (g : Generic B P R G) :
    OldPlays B (extension B G) ∧
    ∀ X ∈ B, X.Nonempty → ∀ A, IsPayoff B X A →
      IsPayoff (extension B G) X A ∧
      (∀ b, ∀ s : Strategy (Letter X), strategyZ s ∈ B →
        (StrategyWins (extension B G) X A b s ↔ StrategyWins B X A b s)) ∧
      (∀ b, Wins (extension B G) X A b ↔ Wins B X A b) ∧
      (WinnerIn (extension B G) X A ↔ WinnerIn B X A) ∧
      (¬ WinnerIn (extension B G) X A ↔ ¬ WinnerIn B X A) ∧
      ¬ (Wins (extension B G) X A .first ∧ Wins (extension B G) X A .second) :=
  closed_games m p c g

-- Supporting 24.3 endpoints. The same subset of the first uncountable survives
-- in every later J, and the single excluded subset at the second works for all A.
example (d : V3Invariant.Situation M) (u : Weak.Universal (V3Invariant.J M))
    (f : Next M Ω₀ δ) (s : Next M δ κ) :
    (∀ S ∈ V3Invariant.J M, S ⊆ δ.toZFSet →
      ∃ A, IsPayoff (V3Invariant.J M) V3Invariant.Two A ∧
        S ∈ V3Invariant.Hod M A ∧ S ∈ V3Invariant.I M A ∧
        ∀ ⦃V⦄, Geology.Ground M V → S ∈ V3Invariant.J V) ∧
    OD (V3Invariant.J M) (slice M κ) ∧
    (∀ C, Omega.Club M κ C → (∃ a ∈ C, a ∈ slice M κ) ∧ ∃ a ∈ C, a ∉ slice M κ) ∧
    ∀ A, IsPayoff (V3Invariant.J M) V3Invariant.Two A → slice M κ ∉ V3Invariant.I M A :=
  first_two d u f s

example (d : V3Invariant.Situation M) (u : Weak.Universal (V3Invariant.J M))
    (b : Omega.Big M κ) (i : Boundary.OmegaOne M δ.toZFSet) (l : δ < κ) :
    OD (V3Invariant.J M) (slice M κ) ∧
    (∀ C, Omega.Club M κ C → (∃ a ∈ C, a ∈ slice M κ) ∧ ∃ a ∈ C, a ∉ slice M κ) ∧
    ∀ A, IsPayoff (V3Invariant.J M) V3Invariant.Two A → slice M κ ∉ V3Invariant.I M A :=
  second d u b i l

example (m : ModelsZFC M) (i : Λ ∈ M) :
    OD M (slice (Obstruction.mantle M) κ) ∧ slice (Obstruction.mantle M) κ ∈ HOD M :=
  ⟨mantle_od m i,mantle_hod m i⟩

example (g : Geology.Ground W V) (k : Λ ∈ W) (s : ∀ U, Geology.Ground U V →
    ∀ p : Play (Letter Λ), playZ p ∈ W → playZ p ∈ U) :
    slice (Obstruction.mantle V) κ = slice W κ :=
  slice_eq g k s

end
end V3Reflection
