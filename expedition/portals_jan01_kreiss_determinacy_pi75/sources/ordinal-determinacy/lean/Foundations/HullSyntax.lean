import Foundations.HullCountable

/-! Internal countable terms. Their codes fit in the support, including
the code of any internal sequence of terms. -/
namespace UniversalDet.Foundations.Hull
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {i d e g f : Z}

def Compute (ω J W R N F d x : Z) :=
  ∃ n ∈ ω, ∃ h ∈ R, pair n h ∈ N ∧ ∃ p ∈ J, d = pair n p ∧
    ∃ u ∈ J, ∃ v ∈ J, p = pair u v ∧
      ∃ a ∈ W, ∃ b ∈ W, pair u a ∈ F ∧ pair v b ∈ F ∧ Tower.Link h a b x

def Collect (ω J W F f x : Z) :=
  IsFunc ω J f ∧ IsFunc ω W x ∧ ∀ n ∈ ω, ∃ u ∈ J, ∃ a ∈ W,
    pair n u ∈ f ∧ pair n a ∈ x ∧ pair u a ∈ F

def Process (ω z o t s J W A R N F i x : Z) :=
  (i = pair z x ∧ x ∈ J) ∨ (i = pair o z ∧ x = A) ∨
    (∃ d ∈ J, i = pair t d ∧ Compute ω J W R N F d x) ∨
    (∃ f ∈ J, i = pair s f ∧ Collect ω J W F f x)

abbrev Eval := Process omegaZ (natZ 0) (natZ 1) (natZ 2) (natZ 3)

def Valid (ω z o t s J W A R N F : Z) :=
  ∀ p ∈ F, ∃ i ∈ J, ∃ x ∈ W, p = pair i x ∧ Process ω z o t s J W A R N F i x

abbrev Sound := Valid omegaZ (natZ 0) (natZ 1) (natZ 2) (natZ 3)

def graph (M J W A R N : Z) := (prod J W).sep fun p =>
  ∃ F ∈ M, Sound J W A R N F ∧ p ∈ F

theorem compute_code (ω j w r n f d x : ι) :
    Expressible (fun _ v => Compute (v ω) (v j) (v w) (v r) (v n) (v f) (v d) (v x)) := by
  unfold Compute
  iterate 2 apply Expressible.bounded
  apply Expressible.conj (by firstOrder)
  apply Expressible.bounded
  apply Expressible.conj (by firstOrder)
  iterate 2 apply Expressible.bounded
  apply Expressible.conj (by firstOrder)
  iterate 2 apply Expressible.bounded
  iterate 2 apply Expressible.conj (by firstOrder)
  exact Tower.link_code _ _ _ _

theorem read_code (ω z o t s j w a r n f i x : ι) :
    Expressible (fun _ v =>
      Process (v ω) (v z) (v o) (v t) (v s) (v j) (v w) (v a) (v r) (v n) (v f) (v i) (v x)) := by
  unfold Process Collect
  iterate 2 apply Expressible.disj (by firstOrder)
  apply Expressible.disj
  · apply Expressible.bounded
    apply Expressible.conj (by firstOrder)
    exact compute_code _ _ _ _ _ _ _ _
  firstOrder

theorem graph_mem (m : ModelsZF M) (j : J ∈ M) (w : W ∈ M) (a : A ∈ M) (r : R ∈ M)
    (n : N ∈ M) : graph M J W A R N ∈ M := by
  have c : Expressible (fun M (v : Option (Fin 10) → Z) =>
      ∃ F ∈ M, Valid (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3)) (v (some 4))
        (v (some 5)) (v (some 6)) (v (some 7)) (v (some 8)) (v (some 9)) F ∧ v none ∈ F) := by
    unfold Valid
    apply Expressible.bound
    apply Expressible.conj
    · apply Expressible.boundedAll
      iterate 2 apply Expressible.bounded
      apply Expressible.conj (by firstOrder)
      exact read_code _ _ _ _ _ _ _ _ _ _ _ _ _
    firstOrder
  exact c.sep m (m.product j w) ![omegaZ,natZ 0,natZ 1,natZ 2,natZ 3,J,W,A,R,N] (by
    intro i
    fin_cases i
    · exact m.omega_mem
    · exact natZ_mem m 0
    · exact natZ_mem m 1
    · exact natZ_mem m 2
    · exact natZ_mem m 3
    · exact j
    · exact w
    · exact a
    · exact r
    · exact n)

end
end UniversalDet.Foundations.Hull
