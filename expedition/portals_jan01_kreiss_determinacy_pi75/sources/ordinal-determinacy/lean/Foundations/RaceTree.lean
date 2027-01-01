import Foundations.ProgramMachine
import Foundations.AuxiliarySplit

/-! A first-order specification of the responses required on the tree.
The relation A in a response decodes requests from the small support.
After a shift its image decodes requests from the full new support. -/
namespace UniversalDet.Foundations.Race
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
variable {α' β' : Type}
open Program Auxiliary

def AtNode (M ω K D t u : Z) :=
  ∃ U ∈ M, IsRow K D t U ∧ Codes M ω K u U

def Decodes (M ω K T E D t A : Z) :=
  ∀ x ∈ K, ∀ u ∈ K, pair x u ∈ A →
    ∃ s ∈ T, Edge M E t x s ∧ AtNode M ω K D s u

def Reply (M ω K T E D R t u H I A w : Z) :=
  I ∈ K ∧ A ∈ K ∧ w ∈ K ∧ w = pair I A ∧ H ∈ I ∧ pair u w ∈ R ∧
    (∃ W ∈ M, Codes M ω K w W) ∧ Decodes M ω K T E D t A

def Live (M ω K T E D R : Z) :=
  ∀ t ∈ T, ∀ u ∈ K, AtNode M ω K D t u →
    ∀ H ∈ K, ∃ I ∈ K, ∃ A ∈ K, ∃ w ∈ K, Reply M ω K T E D R t u H I A w

theorem at_code (o k d t u : ι) :
    Expressible (fun M v => AtNode M (v o) (v k) (v d) (v t) (v u)) := by
  unfold AtNode
  apply Expressible.bound
  apply Expressible.conj (by unfold IsRow; firstOrder)
  apply codes_code

theorem decodes_code (o k t e d i a : ι) :
    Expressible (fun M v => Decodes M (v o) (v k) (v t) (v e) (v d) (v i) (v a)) := by
  unfold Decodes
  iterate 2 apply Expressible.boundedAll
  apply Expressible.impl (by firstOrder)
  apply Expressible.bounded
  apply Expressible.conj (by unfold Edge; firstOrder)
  apply at_code

theorem reply_code (o k t e d r l u h i a w : ι) :
    Expressible (fun M v => Reply M (v o) (v k) (v t) (v e) (v d) (v r)
      (v l) (v u) (v h) (v i) (v a) (v w)) := by
  unfold Reply
  iterate 6 apply Expressible.conj (by firstOrder)
  apply Expressible.conj
  · apply Expressible.bound
    apply codes_code
  apply decodes_code

theorem live_code (o k t e d r : ι) :
    Expressible (fun M v => Live M (v o) (v k) (v t) (v e) (v d) (v r)) := by
  unfold Live
  iterate 2 apply Expressible.boundedAll
  apply Expressible.impl (at_code _ _ _ _ _)
  apply Expressible.boundedAll
  iterate 3 apply Expressible.bounded
  apply reply_code

def Access (K R : Z) := ∀ u ∈ K, ∀ z ∈ K, pair u z ∈ R → Stretch.Presents K omegaZ u z

theorem access (K : Z) : Access K (moves K) :=
  fun _ _ _ _ i => (pair_filterPairs.mp i).2

def Reads (p : Form (Fin 3)) (ω K R : Z) :=
  ∀ u ∈ K, ∀ z ∈ K, pair u z ∈ R → Holds K p ![ω,u,z]

theorem reads_code (p : Form (Fin 3)) (o k r : ι) :
    Expressible (fun _ v => Reads p (v o) (v k) (v r)) := by
  unfold Reads
  iterate 2 apply Expressible.boundedAll
  apply Expressible.impl (by firstOrder)
  apply Block.change (Copy.relative (some (some k)) ![some (some o),some none,none] p)
  intro M v
  rw [show v ∘ ![some (some o),some none,none] =
    ![v (some (some o)),v (some none),v none] by funext n; fin_cases n <;> rfl]
  rfl

theorem Access.image (h : Access K R) (m : ModelsZF M) (q : ModelsZF Q)
    (e : Elementary (fun _ => False) M Q j) (k : K ∈ M) (r : R ∈ M)
    (l : ModelsZF K) (s : ModelsZF (j K)) : Access (j K) (j R) := by
  obtain ⟨p,g⟩ := presents_code (0 : Fin 3) 1 2
  have y {B F : Z} (a : ModelsZF B) : Access B F ↔ Reads p omegaZ B F := by
    unfold Access Reads
    exact forall_congr' fun u => forall_congr' fun i => forall_congr' fun z =>
      forall_congr' fun b => forall_congr' fun _ =>
        (g B a.trans (fun _ => False) ![omegaZ,u,z]
          (by intro n; fin_cases n; exact a.omega_mem; exact i; exact b)).symm
  have z : Reads p (j omegaZ) (j K) (j R) :=
    ((reads_code p (0 : Fin 3) 1 2).transfer e m.trans q.trans ![omegaZ,K,R]
      (by intro n; fin_cases n; exact m.omega_mem; exact k; exact r)).mp ((y l).mp h)
  rw [Copy.omega e m q.trans] at z
  exact (y s).mpr z

end
end UniversalDet.Foundations.Race
