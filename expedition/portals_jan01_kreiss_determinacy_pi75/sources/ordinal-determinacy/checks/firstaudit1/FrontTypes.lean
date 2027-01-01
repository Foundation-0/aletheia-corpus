import VerificationMaster.Carrier
import VerificationMaster.FromSmall
import Standard.Result
import ExteriorHigh.Exterior
import Literature.Club

/- These witnesses are not part of the imported proof modules. -/
namespace MasterTypes
open UniversalDet ZFSet VerificationMaster Foundations TA Boundary Integration
variable {D X M K A : Z} {Ω : Cardinal.{0}} {κ : Ord}

example : Sieve.initial (fun _ : Z => True) ↔ ∃ Ω, Standard.StructureVopenka Ω := initial
example : Sieve.Vopenka World Ω.ord.toZFSet ↔ UniversalDet.Vopenka Ω := predicate
example (m : ModelsZFC M) : Sieve.supercompact (Sieve.inside M) κ.toZFSet ↔
    Ordinal.omega0 < κ ∧ CardinalIn M κ ∧
    ∀ η > κ, η.toZFSet ∈ M → ∀ x ∈ rankIn M η,
      ∃ θ < κ, ∃ i < θ, ∃ y ∈ rankIn M θ, ∃ j : Z → Z,
        graphOn (rankIn M (θ+1)) j ∈ M ∧
        Elementary (fun _ => False) (rankIn M (θ+1)) (rankIn M (η+1)) j ∧
        (∀ α < i, j α.toZFSet = α.toZFSet) ∧ j i.toZFSet = κ.toZFSet ∧ j y = x :=
  SC.equivalence m
example (m : ModelsZF M) (s : SupercompactIn M κ) :
    Sieve.uncountable (Sieve.inside M) κ.toZFSet ∧
    ∀ L, Sieve.ordinal (Sieve.inside M) L → κ.toZFSet = L ∨ κ.toZFSet ∈ L →
      ∃ I U : Z, I ∈ M ∧
        (∀ x : Z, x ∈ I ↔ x ∈ M ∧ (∀ i ∈ x, i ∈ L) ∧
          ∃ β ∈ κ.toZFSet, Sieve.embeds (Sieve.inside M) x β) ∧
        (Sieve.measure (Sieve.inside M) I U ∧
         (∀ x ∈ L, Sieve.large I U (fun y => x ∈ y)) ∧ Sieve.diagonal (Sieve.inside M) L I U) ∧
        ∀ β ∈ κ.toZFSet, Sieve.completeAt (Sieve.inside M) I U β := SC.fromSmall m s

example (m : ModelsZF D) (ad : AD D) : ∀ K, OmegaOne D K →
    IsMeasure D K (clubFilter D K) ∧ RegressiveNormal D K (clubFilter D K) :=
  Literature.solovay D m ad
example (m : ModelsZF D) (ad : AD D) (k : OmegaOne D K) (x : Z) (r : x ∈ Cantor D) :
    ∃ B ∈ D, Club K B ∧ ∀ α ∈ B, ∃ d ∈ degrees D, x ∈ d ∧ ck D K d = α :=
  Literature.cone_club m ad k r
example (m : ModelsZF D) (ad : AD D) (k : OmegaOne D K) :
    Boundary.push D K (Boundary.martin D) (ck D K) = clubFilter D K ∧
    RegressiveNormal D K (clubFilter D K) ∧
    IsMeasure D K (clubFilter D K) ∧ ¬ Principal D K (clubFilter D K) ∧
    IsMeasure D (degrees D) (Boundary.martin D) ∧
    Boundary.Projects D K (degrees D) (clubFilter D K) (Boundary.martin D) (ck D K) ∧
    ¬ Boundary.Square D K (degrees D) (clubFilter D K) (Boundary.martin D) ∧
    ¬ ProductTest D K (degrees D) (clubFilter D K) (Boundary.martin D) ∧
    ImageOf D (Cantor D) (K ∪ degrees D) ∧ Joined D K (degrees D) (clubFilter D K) (Boundary.martin D) ∧
    ∃ h : Fn D (ck D K),
      (∀ a b : Unary D, (Same (clubFilter D K) a b ↔ Same (Boundary.martin D) (pre a h) (pre b h)) ∧
        (Boundary.Belongs (clubFilter D K) a b ↔ Boundary.Belongs (Boundary.martin D) (pre a h) (pre b h))) ∧
      (∀ x (p : x ∈ D), Same (Boundary.martin D) (pre (Unary.ground p) h) (Unary.ground p)) ∧
      ¬ InternalFactor K (degrees D) (clubFilter D K) (Boundary.martin D) h :=
  Literature.clubexample m ad k
example (m : ModelsZF D) (ad : AD D) (k : OmegaOne D K) :
    ImageOf D (Cantor D) (K ∪ degrees D) ∧
    Joined D K (degrees D) (clubFilter D K) (Boundary.martin D) ∧ ¬ RealUA D ∧ ¬ ArbitraryUA D :=
  Literature.joined_club m ad k
example (m : ModelsZFC X) (h : IsLR X D) (ad : AD D) :
    ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D := Literature.relative_negative m h ad
end MasterTypes
