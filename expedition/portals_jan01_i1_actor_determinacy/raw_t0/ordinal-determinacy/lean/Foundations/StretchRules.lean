import Foundations.StretchMoves
import Foundations.InferenceRanks

/-! Inductive rules on a labelled tree. A conclusion (t,w) uses a set
P of premises. Its witness W must account for every child of t and
every code of that child's section of P. -/
namespace UniversalDet.Foundations.Stretch
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower
variable {M I J K L U V W D X Y A B C F G R S T a b x y z : Z}
variable {α β κ δ η ζ : Ord} {j : Z → Z} {ι : Type}
variable {P w u v p q t s r E H O N : Z}

def row (K P t : Z) := K.sep fun u => pair t u ∈ P

theorem row_mem (m : ModelsZF M) (k : K ∈ M) (p : P ∈ M) (i : t ∈ M) :
    row K P t ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 2) → Z) => pair (v (some 0)) (v none) ∈ v (some 1)) :=
    by firstOrder
  exact c.sep m k ![t,P] (by intro j; fin_cases j; exact i; exact p)

def IsRow (K P t U : Z) :=
  (∀ u ∈ U, u ∈ K) ∧ ∀ u ∈ K, u ∈ U ↔ pair t u ∈ P

theorem row_iff : IsRow K P t U ↔ U = row K P t := by
  constructor
  · rintro ⟨l,r⟩
    ext u
    exact ⟨fun h => mem_sep.mpr ⟨l _ h,(r _ (l _ h)).mp h⟩,
      fun h => (r _ (mem_sep.mp h).1).mpr (mem_sep.mp h).2⟩
  rintro rfl
  exact ⟨fun _ h => (mem_sep.mp h).1,fun _ h => mem_sep.trans (and_iff_right h)⟩

def Edge (M E t x s : Z) := ∃ y ∈ M, y = pair x s ∧ pair t y ∈ E

def Covers (M w K T E t P W : Z) :=
  ∀ s ∈ T, ∀ x ∈ K, Edge M E t x s →
    ∃ U ∈ M, IsRow K P s U ∧ ∀ u ∈ K, Codes M w K u U → pair x u ∈ W

theorem covers_code (w k t e i p a : ι) :
    Expressible (fun M v => Covers M (v w) (v k) (v t) (v e) (v i) (v p) (v a)) := by
  unfold Covers
  iterate 2 apply Expressible.boundedAll
  apply Expressible.impl (by unfold Edge; firstOrder)
  apply Expressible.bound
  apply Expressible.conj (by unfold IsRow; firstOrder)
  apply Expressible.boundedAll
  apply Expressible.impl (codes_code _ _ _ _)
  firstOrder

def Supports (M w K T E t v P : Z) :=
  ∃ W ∈ M, Codes M w K v W ∧ Covers M w K T E t P W

def rule : Forcing.Binary (Fin 4) := fun M v z P =>
  ∃ t ∈ v 2, ∃ a ∈ v 1, z = pair t a ∧ Supports M (v 0) (v 1) (v 2) (v 3) t a P

theorem rule_code : Forcing.Definable rule := by
  intro α v z p
  unfold rule Supports
  iterate 2 apply Expressible.bounded
  apply Expressible.conj (by firstOrder)
  apply Expressible.bound
  apply Expressible.conj (codes_code _ _ _ _)
  apply covers_code

def rules (M K T E : Z) := Tower.relation rule M ![omegaZ,K,T,E]
  (prod T K) (ambient M (prod T K))

theorem rules_mem (m : ModelsZF M) (k : K ∈ M) (t : T ∈ M) (e : E ∈ M) :
    rules M K T E ∈ M := by
  exact relation_mem m rule_code
    (by intro j; fin_cases j; exact m.omega_mem; exact k; exact t; exact e)
    (m.product t k) (m.power _ (m.product t k))

theorem rules_iff : pair (pair t v) P ∈ rules M K T E ↔
    t ∈ T ∧ v ∈ K ∧ P ∈ ambient M (prod T K) ∧ Supports M omegaZ K T E t v P := by
  rw [rules,relation_iff,pair_mem_prod]
  constructor
  · rintro ⟨⟨h,l⟩,p,_,_,_,_,e,r⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨h,l,p,r⟩
  exact fun ⟨h,l,p,r⟩ => ⟨⟨h,l⟩,p,_,h,_,l,rfl,r⟩

end
end UniversalDet.Foundations.Stretch
