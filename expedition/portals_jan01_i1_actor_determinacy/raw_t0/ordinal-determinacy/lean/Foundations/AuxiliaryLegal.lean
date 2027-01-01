import Foundations.AuxiliaryRecord

/-! Root challenges code the upper label. Later challenges may
refer to any earlier response, using the visible letter indexed
by that challenge's depth. -/
namespace UniversalDet.Foundations.Auxiliary
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion
variable {M I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}

def FollowsEdge (K ω R p i k u : Z) :=
  ∃ j ∈ ω, ∃ l ∈ ω, Succ j i ∧ Succ l k ∧ (j ∈ l ∨ j = l) ∧
    ∃ v ∈ K, ∃ w ∈ K, ∃ y ∈ K, Entry K p l v w y ∧
      (∃ n ∈ ω, ∃ q ∈ K, Tag K j n q v) ∧
      ∃ b ∈ K, ∃ c ∈ K, ∃ x ∈ K, Entry K p j b c x ∧
        ∃ z ∈ K, z = pair x u ∧ pair w z ∈ R

def Legal (M ω zero K X R U p v : Z) :=
  ∃ i ∈ ω, ∃ k ∈ ω, ∃ I ∈ K, ∃ A ∈ K, ∃ u ∈ K,
    u = pair I A ∧ Tag K i k u v ∧ Level ω I ∧ X ∈ I ∧
    (∀ a ∈ A, a ∈ I) ∧ (∀ a ∈ p, a ∈ I) ∧
    ((i = zero ∧ k = zero ∧ Codes M ω K u U) ∨ FollowsEdge K ω R p i k u)

theorem follows_code (k w r p i l u : ι) :
    Expressible (fun _ v => FollowsEdge (v k) (v w) (v r) (v p) (v i) (v l) (v u)) := by
  unfold FollowsEdge Entry Tag Record Succ
  firstOrder

theorem legal_code (w z k x r b p v : ι) :
    Expressible (fun M j => Legal M (j w) (j z) (j k) (j x) (j r) (j b) (j p) (j v)) := by
  unfold Legal
  iterate 5 apply Expressible.bounded
  apply Expressible.conj (by firstOrder)
  apply Expressible.conj (by unfold Tag; firstOrder)
  apply Expressible.conj (level_code _ _)
  iterate 3 apply Expressible.conj (by firstOrder)
  apply Expressible.disj
  · iterate 2 apply Expressible.conj (by firstOrder)
    apply codes_code
  apply follows_code

def admissible : Forcing.Binary (Fin 6) := fun M v p z =>
  Legal M (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) p z

def legal (M K X U : Z) := Tower.relation admissible M ![omegaZ,natZ 0,K,X,moves K,U]
  (Positions M K) K

theorem legal_mem (m : ModelsZF M) (d : ModelsZF K) (h : K ∈ M) (x : X ∈ M) (b : U ∈ M) :
    legal M K X U ∈ M := by
  have e : Forcing.Definable admissible := by
    intro β i p z
    exact legal_code (i 0) (i 1) (i 2) (i 3) (i 4) (i 5) p z
  exact relation_mem m e (by
    intro j; fin_cases j; exact m.omega_mem; exact natZ_mem m _; exact h; exact x
    exact moves_mem m d h; exact b) (positions_in m h) h

theorem legal_iff :
    pair p v ∈ legal M K X U ↔
      p ∈ Positions M K ∧ v ∈ K ∧ Legal M omegaZ (natZ 0) K X (moves K) U p v :=
  relation_iff

theorem shape (d : ModelsZF K) (h : pair p v ∈ legal M K X U) :
    ∃ i k I A, I ∈ K ∧ A ∈ K ∧ v = proposal i k I A ∧
      Level omegaZ I ∧ X ∈ I ∧ A ⊆ I ∧ p ⊆ I ∧
      ((i = 0 ∧ k = 0 ∧ Codes M omegaZ K (pair I A) U) ∨
        FollowsEdge K omegaZ (moves K) p (natZ i) (natZ k) (pair I A)) := by
  obtain ⟨_,_,i,a,k,b,I,r,A,s,_,_,rfl,t,l,y,w,z,c⟩ := legal_iff.mp h
  obtain ⟨n,rfl⟩ := omegaZ_cases a
  obtain ⟨m,rfl⟩ := omegaZ_cases b
  exact ⟨_,_,_,_,r,s,(tag_iff d).mp t,l,y,fun _ h => w _ h,fun _ h => z _ h,
    c.imp_left (fun q => ⟨natZ_inj.mp q.1,natZ_inj.mp q.2.1,q.2.2⟩)⟩

end
end UniversalDet.Foundations.Auxiliary
