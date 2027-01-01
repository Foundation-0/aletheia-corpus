import Goldberg.RawTests

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}
open OrdinalDefinition
variable {U₀ : Operation}
variable {ι : Type} {i' j' r' k' s' : ℕ}

open Literature.Game Literature.CodesAD
variable {v₆ : Fin 6 → Z} {p₆ : Form (Option (Fin 6))} {E₀ : Z → Prop}

variable {uₙ vₙ : Fin n → Z} {Fₙ : Fin n → Text}

open SuslinSelect
variable {ψ : Form (Fin 2)} {ε : Bool}

open Companion Stronger.Cone Boundary.ChoiceGame Literature.Propagation
variable {r₀ : Seat} {σ : Strat}

variable {f g : Z → Z}
variable {E : Z}

open Search.Code.Listing
variable {τ : Form (Option (Fin n))} {mask : Fin n → Bool}

def askFive (U w o X L F G H z : Z) :=
  ∃ j ∈ X, columnAt 0 U z j ∧ ∃ r ∈ X, columnAt 1 U z r ∧ ∃ t ∈ X, columnAt 2 U z t ∧
    ∃ a ∈ X, columnAt 0 U r a ∧ ∃ b ∈ X, columnAt 1 U r b ∧ ∃ c ∈ X, columnAt 2 U r c ∧
    ∃ i ∈ L, rawEval U F a i ∧ ∃ k ∈ L, rawEval U F b k ∧ five U w o X L G H j a b c t i k

theorem askFive_code (w o x l f g h z : α) :
    Expressible (fun U v => askFive U (v w) (v o) (v x) (v l) (v f) (v g) (v h) (v z)) := by
  unfold askFive
  iterate 6
    apply Expressible.bounded
    apply Expressible.conj (column_code _ _ _)
  iterate 2
    apply Expressible.bounded
    apply Expressible.conj (rawEval_code _ _ _)
  exact five_code _ _ _ _ _ _ _ _ _ _ _ _ _

theorem Window.pickEval (d : Window D U) (f : F ∈ U) (l : L ∈ U) (a : ev F r ∈ L)
    {p : Z → Prop} : (∃ i ∈ L, rawEval U F r i ∧ p i) ↔ p (ev F r) := by
  constructor
  · rintro ⟨_,i,k,y⟩
    rwa [← (rawEval_iff d.trans f (d.trans _ l i)).mp k]
  exact fun y => ⟨_,a,(rawEval_iff d.trans f (d.trans _ l a)).mpr rfl,y⟩

theorem Window.askFive_iff (d : Window D U) (l : L ∈ U) (f : F ∈ U) (g : G ∈ U) (h : H ∈ U)
    (p : ∀ a ∈ Cantor D, ev F a ∈ L) (b : z ∈ Cantor D) :
    askFive U omegaZ ∅ (Cantor D) L F G H z ↔
      Sample.test (Sample.pack L F G H) (ev (queryGraph D) z) := by
  have r := col_mem d.model 1 b
  rw [askFive,d.onCol b,d.onCol b,d.onCol b,d.onCol r,d.onCol r,d.onCol r,
      d.pickEval f l (p _ (col_mem d.model 0 r)),d.pickEval f l (p _ (col_mem d.model 1 r)),
      d.five_iff g h (col_mem d.model 2 b),queryGraph,ev_graph b]
  simp only [Sample.test,queryAt,left_pair,right_pair]

def agreesOnBatch (U w o X L F G H s t : Z) :=
  ∀ z ∈ X, listHas U w o X s z → (askFive U w o X L F G H z ↔ listHas U w o X t z)

theorem agreesOnBatch_code (w o x l f g h s t : α) :
    Expressible (fun U v => agreesOnBatch U (v w) (v o) (v x) (v l) (v f) (v g) (v h) (v s) (v t)) := by
  unfold agreesOnBatch
  apply Expressible.boundedAll
  exact (listHas_code _ _ _ _ _).impl ((askFive_code _ _ _ _ _ _ _ _).iff (listHas_code _ _ _ _ _))

theorem Window.agreesOnBatch_iff (d : Window D U) (l : L ∈ U) (f : F ∈ U) (g : G ∈ U) (h : H ∈ U)
    (p : ∀ a ∈ Cantor D, ev F a ∈ L) (b : s ∈ Cantor D) (c : t ∈ Cantor D) :
    agreesOnBatch U omegaZ ∅ (Cantor D) L F G H s t ↔
      ∀ z ∈ listValue D s, Sample.test (Sample.pack L F G H) (ev (queryGraph D) z) ↔
        z ∈ listValue D t := by
  constructor
  · intro k z y
    have a := (countable_parts (list_small d.model b)).2 y
    rw [←d.askFive_iff l f g h p a,←d.listHas_iff c a]
    exact k _ a ((d.listHas_iff b a).mpr y)
  intro k z a r
  rw [d.askFive_iff l f g h p a,d.listHas_iff c a]
  exact k _ ((d.listHas_iff b a).mp r)

end
end VerificationMaster.Goldberg
