import Foundations.AuxiliaryTotal

/-! The open objective is to leave the first player without a
response. A derivation chooses the next challenge. All replies
and all first-player letters must lead to lower positions, whereas
a second-player letter may be chosen after seeing the reply. -/
namespace UniversalDet.Foundations.Auxiliary
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion
variable {M I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}

def Sends (M ω K p v w x P : Z) :=
  ∃ z ∈ K, Record K v w x z ∧ ∃ q ∈ P, Arena.Extend M ω K p z q

def Forces (M ω K X L O p P : Z) :=
  ∃ v ∈ K, pair p v ∈ L ∧ ∀ w ∈ K, Response K v w →
    ((p ∈ O → ∀ x ∈ X, Sends M ω K p v w x P) ∧
      (p ∉ O → ∃ x ∈ X, Sends M ω K p v w x P))

def rule : Forcing.Binary (Fin 5) := fun M v p P =>
  Forces M (v 0) (v 1) (v 2) (v 3) (v 4) p P

theorem rule_code : Forcing.Definable Auxiliary.rule := by
  intro β i p q
  unfold Auxiliary.rule Forces Response Sends Record Arena.Extend Succ
  firstOrder

def rules (M K X U : Z) := Tower.relation Auxiliary.rule M
  ![omegaZ,K,X,legal M K X U,Arena.owner M K .first]
  (Positions M K) (ambient M (Positions M K))

theorem rules_mem (m : ModelsZF M) (d : ModelsZF K) (h : K ∈ M) (x : X ∈ M) (u : U ∈ M) :
    Auxiliary.rules M K X U ∈ M := by
  have i := positions_in m h
  exact relation_mem m Auxiliary.rule_code (by
    intro n; fin_cases n; exact m.omega_mem; exact h; exact x; exact legal_mem m d h x u
    exact Arena.owner_mem m h .first) i (m.power _ i)

def openSet (M K X U : Z) := Inference.facts M (Positions M K) (Auxiliary.rules M K X U)

structure Game (M K X U F : Z) : Prop where
  model : ModelsZFC M
  large : K ∈ M
  cut : ModelsZF K
  alphabet : X ∈ K
  ne : X.Nonempty
  label : U ∈ M
  total : ∀ p ∈ Positions M K, ∃ v ∈ K, pair p v ∈ legal M K X U
  rank : F ∈ M
  deriv : Inference.Derivations M (Positions M K) (Auxiliary.rules M K X U) F

theorem game (m : ModelsZFC M) (unb : UnboundedSupercompacts M) (sc : SupercompactIn M δ)
    (x : X ∈ rankIn M δ) (ne : X.Nonempty) (u : U ∈ M) (s : U ⊆ rankIn M δ) :
    ∃ F, Game M (rankIn M δ) X U F := by
  have k := m.1.rank_mem sc.2.1.1
  have d := Magidor.cut m.1 sc
  obtain ⟨_,r,f⟩ := Inference.exists_ranks m.1 (positions_in m.1 k)
    (Auxiliary.rules_mem m.1 d k (Preserve.low x) u)
  exact ⟨_,m,k,d,x,ne,u,fun _ t => total m.1 unb sc x u s t,r,f⟩

namespace Game
variable (d : Game M K X U F)
include d

theorem visible : X ∈ M := d.model.1.trans _ d.large d.alphabet
theorem sub : X ⊆ K := fun _ i => d.cut.trans _ d.alphabet i
theorem board : Positions M K ∈ M := positions_in d.model.1 d.large
theorem relation : legal M K X U ∈ M := legal_mem d.model.1 d.cut d.large d.visible d.label
theorem owner : Arena.owner M K .first ∈ M := Arena.owner_mem d.model.1 d.large _
theorem opened : openSet M K X U ∈ M :=
  Inference.facts_mem d.model.1 d.board
    (Auxiliary.rules_mem d.model.1 d.cut d.large d.visible d.label)

theorem outside (i : p ∈ Positions M K) (s : p ∉ openSet M K X U) :
    ¬ Forces M omegaZ K X (legal M K X U) (Arena.owner M K .first) p (openSet M K X U) := by
  have a : openSet M K X U ∈ ambient M (Positions M K) := small_mem d.opened
    (show openSet M K X U ⊆ Positions M K from by unfold openSet Inference.facts; exact sep_subset)
  exact fun h => s (Inference.closed d.model.1 d.board d.rank d.deriv i a
    (relation_iff.mpr ⟨i,a,h⟩) (fun _ j => j))

theorem inside (i : p ∈ Positions M K) (k : pair (pair (Positions M K) p) a ∈ F) :
    a.IsOrdinal ∧ ∃ P ∈ ambient M (Positions M K),
      Forces M omegaZ K X (legal M K X U) (Arena.owner M K .first) p P ∧
      ∀ q ∈ P, Arena.Lower a F (pair (Positions M K) q) := by
  obtain ⟨o,_,j,r,s⟩ := Inference.below d.model.1 d.board d.deriv i k
  exact ⟨o,_,j,(relation_iff.mp r).2.2,s⟩

end Game
end
end UniversalDet.Foundations.Auxiliary
