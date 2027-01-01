import CommonBase.Omega
import CommonBase.Games

open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Integration
open Literature Literature.Pullback Literature.Propagation Literature.Cuts VerificationMaster
variable {D W I K T P : Z}

example (m : ModelsZF D) (ad : AD D) (k : K ∈ D) (o : K.IsOrdinal)
    (p : P ∈ D) (r : powers D K ⊆ im (Cantor D) (ev P)) (a : Determined D K P) :
    ∃ R ∈ D, ∃ E ∈ D, CutTree.game D K (Cantor D) (powers D K) omegaZ R E :=
  of_determined m ad k o p r a

example (m : ModelsZF D) (ad : AD D) (t : Theta D T)
    (b : I ∈ T) (g : ¬ CutTree.Available D I) :
    (∃ P, CodesCuts D I P) ∧ ∀ P, P ∈ D ∧ IsFunc (Cantor D) (powers D I) P ∧
    powers D I ⊆ im (Cantor D) (ev P) → ¬ Determined D I P :=
  undetermined m ad t b g

example (w : ModelsZFC W) (l : IsLR W D) (a : AD D) :
    ∃ T, Theta D T ∧ ∃ I ∈ T, Initial D I ∧
      ((∀ i ∈ I, CutTree.Available D i) ∧ ¬ CutTree.Available D I) ∧
      (∃ p, CodesCuts D I p) ∧ ∀ p, CodesCuts D I p → ¬ Determined D I p :=
  CommonBase.first_game w l a

example (w : ModelsZFC W) (l : IsLR W D) (a : AD D) (t : Theta D T) (k : K ∈ T)
    (c : Initial D K)
    (g : ∀ i ∈ K, i ∉ CountableIn D K → ∃ p, CodesCuts D i p ∧ Determined D i p)
    (n : CommonBase.Presentation D K) (r : Sample.Fits D T K) (h : CutRanks.Reflect D K) :
    CommonBase.First D K ∧ (∀ i ∈ T, CommonBase.First D i → i = K) ∧
      (∀ I ∈ D, I.IsOrdinal → ∀ U V, IsMeasure D I U → IsMeasure D I V → ProductTest D I I U V) ∧
      TA.UA D ∧ OrdinalUA D ∧ ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D :=
  CommonBase.via_games w l a t k c g n r h

open Literature.Heights

example (m : ModelsZF D) (k : OmegaOne D K) :
    ∃ P ∈ D, ∃ J, J.IsOrdinal ∧ IsFunc (Cantor D) J P ∧ K ⊆ im (Cantor D) (ev P) ∧
      ∃ α A, SuslinSelect.Closed D α A ∧ ∀ x ∈ Cantor D, ∀ y ∈ Cantor D,
        ev P x ∈ ev P y ↔ ∃ t ∈ sequences D α, pair x (pair y t) ∈ A :=
  CommonBase.presented m k

example (w : ModelsZFC W) (l : IsLR W D) (ad : AD D) (k : OmegaOne D K) :
    (∀ U V, IsMeasure D K U → IsMeasure D K V → ProductTest D K K U V) ∧ TA.Square.UAAt D K :=
  CommonBase.omega w l ad k

example (w : ModelsZFC W) (l : IsLR W D) (ad : AD D) (k : OmegaOne D K)
    {J U V : Z} (u : IsMeasure D I U) (v : IsMeasure D J V)
    (x : ∃ A ∈ U, Emb D A K) (y : ∃ B ∈ V, Emb D B K) :
    ProductTest D I J U V ∧ Square D I J U V ∧ Boundary.Internal D I J U V :=
  CommonBase.supported w l ad k u v x y

example (w : ModelsZFC W) (l : IsLR W D) (ad : ∀ A, IsPayoff D omegaZ A → WinnerIn D omegaZ A) :
    ∃ k h, OmegaOne D k ∧ h ∈ D ∧ (h.IsOrdinal ∧ ¬ Emb D h k ∧ ∀ i ∈ h, Emb D i k) ∧
      (∀ i ∈ h, TA.Square.UAAt D i) ∧
      (∀ i ∈ h, ∀ j ∈ h, ∀ U V, IsMeasure D i U → IsMeasure D j V →
        ProductTest D i j U V ∧ Square D i j U V ∧ Boundary.Internal D i j U V) :=
  CommonBase.low_segment w l ad

example (w : ModelsZFC W) (l : IsLR W D) (ad : AD D) (k : OmegaOne D K)
    (t : Theta D T) :
    OrdinalUA D ↔ ∀ i ∈ T, K ∈ i → (omegaZ ∈ i ∧ ∀ b ∈ i, ¬ Emb D i b) → TA.Square.UAAt D i :=
  CommonBase.remaining w l ad k t
