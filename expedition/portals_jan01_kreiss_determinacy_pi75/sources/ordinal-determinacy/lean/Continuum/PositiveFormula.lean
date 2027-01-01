import Continuum.ForceReflection
namespace CanonicalContinuum.Reflection
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Search.Code UniversalDet.Search.Code.Small UniversalDet.Successor
variable {M D V W B F T U P R Q A C I S X Y x f g h i j t : Z}
variable {η α β δ ρ : UniversalDet.Ord}
variable {ι : Type} {κ : Type*}
local notation "E" => η.toZFSet
open CanonicalContinuum.Algebras CanonicalContinuum.Referee
open UniversalDet.Limit.Packing UniversalDet.Foundations
variable {d : Bool} {K y L : Z}
local notation "Λ" => α.toZFSet
open CanonicalContinuum.Positions
open UniversalDet.Foundations.Tower
open CanonicalContinuum.Seeds
variable {s : OrdinaryTower M δ} {e G H p q r u v z a b c L₁ J : Z}
local notation "Θ" => β.toZFSet
local notation "V₁" => extension M G

def Positive (M ω X K G T : Z) :=
  ∀ C ∈ M, ClubCode.Contains M ω X C → ∃ a ∈ C, a ∈ K ∧ ∃ p ∈ G, pair a p ∈ T

theorem positive_code (w x k g t : ι) : Expressible
    (fun M v => Positive M (v w) (v x) (v k) (v g) (v t)) := by
  unfold Positive
  apply Expressible.univ
  apply Expressible.impl (ClubCode.contains_code _ _ _)
  firstOrder

theorem positive_iff (m : ModelsZF M) (x : X ∈ M) :
    Positive M omegaZ X K G T ↔ Meets M X (readBits K G T) := by
  constructor
  · intro h C c
    obtain ⟨a,u,t⟩ := h C c.member ((ClubCode.contains m x).mpr ⟨C,c,fun _ k => k⟩)
    exact ⟨a,u,mem_sep.mpr t⟩
  intro h C _ t
  obtain ⟨D,c,b⟩ := (ClubCode.contains m x).mp t
  obtain ⟨a,u,t⟩ := h _ c
  exact ⟨a,b u,mem_sep.mp t⟩

def Pass (M ω I X K G T U : Z) :=
  ∃ D ∈ M, (∀ i ∈ I, i ∈ D) ∧ (∀ x ∈ D, x ∈ X) ∧ (∃ e ∈ M, Onto I D e) ∧
    Positive M ω D K G T ∧ Positive M ω D K G U

theorem pass_code (w i x k g a b : ι) :
    Expressible (fun M v => Pass M (v w) (v i) (v x) (v k) (v g) (v a) (v b)) := by
  unfold Pass
  apply Expressible.bound
  apply Expressible.conj (by firstOrder)
  apply Expressible.conj (by firstOrder)
  apply Expressible.conj
  · unfold Onto
    firstOrder
  exact Expressible.conj (positive_code _ _ _ _ _) (positive_code _ _ _ _ _)

theorem pass_iff (m : ModelsZF M) : Pass M omegaZ I X K G T U ↔
    Success M I X (readBits K G T) (readBits K G U) := by
  unfold Pass Success
  refine exists_congr fun d => and_congr_right fun l => ?_
  rw [positive_iff m l,positive_iff m l]
  exact and_congr ⟨fun u _ => u _,fun u _ h => u h⟩
    (and_congr ⟨fun u _ => u _,fun u _ h => u h⟩ Iff.rfl)

def Bad (M G : Z) (v : Fin 6 → Z) :=
  Positive M (v 0) (v 2) (v 3) G (v 4) ∧ Positive M (v 0) (v 2) (v 3) G (v 5) ∧
    ¬ Pass M (v 0) (v 1) (v 2) (v 3) G (v 4) (v 5)

theorem bad_iff (m : ModelsZF M) (x : X ∈ M) : Bad M G ![omegaZ,I,X,K,T,U] ↔
    Meets M X (readBits K G T) ∧ Meets M X (readBits K G U) ∧
      ¬ Success M I X (readBits K G T) (readBits K G U) :=
  and_congr (positive_iff m x) (and_congr (positive_iff m x) (not_congr (pass_iff m)))

end
end CanonicalContinuum.Reflection
