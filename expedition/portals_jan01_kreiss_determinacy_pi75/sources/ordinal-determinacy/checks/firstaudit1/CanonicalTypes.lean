import CommonBase.Reflected
import CutRanks.Result
import Relative.Uniform

open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Integration Forcing
open Literature Literature.Pullback Literature.Propagation VerificationMaster
variable {D W I J K L T U V P N G Q H x y : Z}

example (w : ModelsZFC W) (l : IsLR W D) : DC D := Sample.dependent w l

example (m : ModelsZF D) (k : K ∈ D) (j : Emb D K I) (a : CutTree.Available D I) :
    ∃ R ∈ D, ∃ E ∈ D, CutTree.game D K (Cantor D) (powers D K) omegaZ R E :=
  CommonBase.downward m k j a

example (m : ModelsZF D) : CutTree.Available D omegaZ := CutRanks.countable m

example (m : ModelsZF D) (k : K ∈ CountableIn D K) : CutTree.Available D K :=
  SelectionBase.countable m k

example (l : IsLR W D) (ad : AD D) (t : Theta D T) :
    ∃ b ∈ T, ∀ i ∈ T, Initial D i → b ∈ i →
      ∀ a ∈ Sample.tuples D T, ∃ u, IsMeasure D i u ∧ ∃ f ∈ D,
        (∃ A ∈ u, ∀ j ∈ A, ev f j ∈ Sample.tuples D T ∧ left (ev f j) ∈ j) ∧
        ∀ y ∈ Sample.tests D, ∃ A ∈ u, ∀ j ∈ A, Sample.test (ev f j) y ↔ Sample.test a y :=
  Sample.large l ad t

example (w : ModelsZFC W) (l : IsLR W D) (ad : AD D) (t : Theta D T) :
    ∃ b ∈ T, ∀ i ∈ T, Initial D i → b ∈ i →
      ∀ α ∈ T, ∃ u β f, OrdinalPower D i u β f ∧ α ∈ β :=
  Sample.above w l ad t

example (w : ModelsZFC W) (l : IsLR W D) (ad : AD D) (t : Theta D T) :
    ∃! K, K ∈ T ∧ (∀ i ∈ K, CutTree.Available D i) ∧ ¬ CutTree.Available D K :=
  CommonBase.exists_first w l ad t

example (m : ModelsZF D) (ad : AD D) (t : Theta D T) (b : K ∈ T)
    (c : Initial D K) (up : ∀ α ∈ T, ∃ u β f, OrdinalPower D K u β f ∧ α ∈ β) :
    ¬ ImageOf D (Cantor D) (measures D K) :=
  CommonBase.not_real m ad t b c up

example (m : ModelsZF D) (ad : AD D) (l : OmegaOne D L) (k : K ∈ D) (h : Hart D L K) :
    Initial D K ∧ L ∈ K ∧ Emb D K (measures D L) ∧ ¬ Exclusion.SmallOrders D K :=
  CutRanks.omega_two m ad l k h

example (m : ModelsZF D) (dc : DC D) (k : K ∈ D) (o : K.IsOrdinal)
    (c : Initial D K) (d : ComparisonStep.Total D K) :
    (∀ i ∈ K, ∃ J ∈ D, J ⊆ K ∧ ∃ r ∈ D, TA.Index (measures D i) J r ∧
      (∀ j ∈ J, ∃ H ∈ measures D i, ev r H = j) ∧
      ∀ U V, IsMeasure D i U → IsMeasure D i V → (Ketonen D i U V ↔ ev r U ∈ ev r V)) ↔
      ∀ i ∈ K, ¬ Emb D K (measures D i) :=
  CutRanks.small_iff m dc k o c d

example (w : ModelsZFC W) (l : IsLR W D) (ad : AD D)
    (t : Theta D T) (b : K ∈ T) (c : Initial D K)
    (g : ∀ i ∈ K, CutTree.Available D i)
    (f : P ∈ D) (o : J.IsOrdinal) (p : IsFunc (Cantor D) J P)
    (q : K ⊆ im (Cantor D) (ev P))
    (s : ∃ α A, SuslinSelect.Closed D α A ∧ ∀ x ∈ Cantor D, ∀ y ∈ Cantor D,
      ev P x ∈ ev P y ↔ ∃ u ∈ sequences D α, pair x (pair y u) ∈ A) :
    (∀ U V, IsMeasure D K U → IsMeasure D K V → ProductTest D K K U V) ∧ TA.Square.UAAt D K :=
  SelectionBase.base w l ad t b c g f o p q s

example (w : ModelsZFC W) (l : IsLR W D) (ad : AD D)
    (t : Theta D T) (b : K ∈ T) (c : Initial D K)
    (g : ∀ i ∈ K, CutTree.Available D i)
    (f : P ∈ D) (o : J.IsOrdinal) (p : IsFunc (Cantor D) J P)
    (q : K ⊆ im (Cantor D) (ev P)) (s : SuslinSelect.StrictSuslin D P)
    (e : Sample.Fits D T K) :
    ∃ r ∈ D, TA.Index (measures D K) T r ∧ (∀ j ∈ T, ∃ U ∈ measures D K, ev r U = j) ∧
    ∀ U V, IsMeasure D K U → IsMeasure D K V → (Ketonen D K U V ↔ ev r U ∈ ev r V) :=
  CommonBase.ranking w l ad t b c g f o p q s e

example (w : ModelsZFC W) (l : IsLR W D)
    (ad : ∀ A, IsPayoff D omegaZ A → WinnerIn D omegaZ A) :
    ∃ T ∈ D, Theta D T ∧ ∃ K ∈ T, (omegaZ ∈ K ∧ ∀ i ∈ K, ¬ Emb D K i) ∧
      ((∀ i ∈ K, CutTree.Available D i) ∧ ¬ CutTree.Available D K) ∧
      (∀ I ∈ T, CommonBase.First D I → I = K) ∧
      (CommonBase.Presentation D K → (∀ U V, IsMeasure D K U → IsMeasure D K V →
         ProductTest D K K U V) ∧ TA.Square.UAAt D K) ∧
      (CommonBase.Presentation D K → Sample.Fits D T K → Descent.Ranked D K T) ∧
      (CommonBase.Presentation D K → Sample.Fits D T K → (∀ i ∈ K, ¬ Emb D K (measures D i)) →
        (∀ I ∈ D, I.IsOrdinal → ∀ U V, IsMeasure D I U → IsMeasure D I V → ProductTest D I I U V) ∧
         TA.UA D ∧ OrdinalUA D ∧ ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D) :=
  CommonBase.first_cut w l ad

example (w : ModelsZFC W) (l : IsLR W D) (ad : AD D)
    (a : ∀ T, Theta D T → ∀ K ∈ T, CommonBase.First D K →
      ∃ f ∈ D, ∃ J, J.IsOrdinal ∧ IsFunc (Cantor D) J f ∧ K ⊆ im (Cantor D) (ev f) ∧
        SuslinSelect.StrictSuslin D f)
    (b : ∀ T, Theta D T → ∀ K ∈ T, CommonBase.First D K →
      RealTest.Approximates D K (Sample.tuples D T) (Sample.tests D) Sample.test left)
    (c : ∀ T, Theta D T → ∀ K ∈ T, CommonBase.First D K → ∀ i ∈ K, ¬ Emb D K (measures D i)) :
    (∀ I ∈ D, I.IsOrdinal → ∀ U V, IsMeasure D I U → IsMeasure D I V → ProductTest D I I U V) ∧
      TA.UA D ∧ OrdinalUA D ∧ ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D :=
  CommonBase.relative w l ad a b c

example (w : ModelsZFC W) (l : IsLR W N) (ad : AD N) (t : Theta N K)
    {j : Z → Z} (a : Hit D N I U P G j x) (b : Hit D N I V Q H j y) (h : j I ∈ K)
    (u : Uniform D U P) (v : Uniform D V Q) (g : ∀ i ∈ j I, CutTree.Available N i) :
    j U = j V ∨ Ketonen N (j I) (j U) (j V) ∨ Ketonen N (j I) (j V) (j U) :=
  Relative.transfer w l ad t a b h u v g
