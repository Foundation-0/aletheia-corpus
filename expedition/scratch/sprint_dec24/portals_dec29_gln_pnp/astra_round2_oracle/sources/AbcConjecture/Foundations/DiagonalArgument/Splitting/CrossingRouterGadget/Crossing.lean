module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.CrossingRouterGadget.RowCut

@[expose] public section

namespace AbcFoundations.Diagonal.Splitting
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D j l s : ℕ} {p : UseSizes}

def partyBits (e : Fin (2 ^ l) ≃ Bits l) (a : PartyVariable → BitWord l) :
    Fin (2 ^ l) ⊕ Ln 4 (2 ^ l) ⊕ Bool × Ln (4 + 1) (2 ^ l) → F :=
  Sum.elim (fun k => a none (e k))
    (Sum.elim (fun q => a (some (.inl q.1)) (e q.2)) fun q => a (some (.inr (q.1, q.2.1))) (e q.2.2))

lemma sum_word (e : Fin (2 ^ l) ≃ Bits l) (f : (Fin (2 ^ l) → F) → WeightRing) :
    ∑ θ, f θ = ∑ θ : BitWord l, f fun k => θ (e k) :=
  ((e.arrowCongr (Equiv.refl F)).symm.sum_comp f).symm
lemma sum_lanes (e : Fin (2 ^ l) ≃ Bits l) (f : (Fin 4 → Ln (4 + 1) (2 ^ l) → F) → WeightRing) :
    ∑ u, f u = ∑ u : Fin 4 → Fin 5 → BitWord l, f fun v q => u v q.1 (e q.2) :=
  Fintype.sum_equiv ⟨fun u v q k => u v (q, e.symm k), fun u v q => u v q.1 (e q.2), fun _ => by simp,
    fun _ => by simp⟩ _ _ fun _ => by simp

variable [Val]

lemma quad_words (h : Quad D j p 4 (2 ^ l) s) :
    ∃ (A : Fin 5 → Fin 4 → (PartyVariable → BitWord l) → WeightRing) (G : Bool → (Fin 4 → Fin 4 → BitWord l) → WeightRing),
      (∀ c v, IsWordNet D j s (A c v)) ∧ (∀ b, IsWordNet D j s fun a : Fin 4 × Fin 4 → BitWord l => G b fun v t => a (v, t)) ∧
      (∀ c c' v v' y y', A c v y ≠ 0 → A c' v' y' ≠ 0 → y none = y' none → c = c') ∧
      (∀ c v y, A c v y ≠ 0 → ∀ b (q : Fin 5), (q.1 < c.1 ↔ b = true) → y (some (.inr (b, q))) = 0) ∧
      ∀ x, Tri D j p (x 0 = x 2 ∧ x 1 = x 3) fun st => st.elim (∑ c, square (A c) x) fun b => G b x := by
  obtain ⟨A, G, hA, hG, nA, nG, cls, zero, tri⟩ := h
  let e : Fin (2 ^ l) ≃ Bits l := Fintype.equivOfCardEq (by simp)
  let X : (Fin 4 → Fin 4 → BitWord l) → Fin 4 × Ln 4 (2 ^ l) → F := fun x q => x q.1 q.2.1 (e q.2.2)
  refine ⟨fun c v a => A c v (partyBits e a), fun b x => G b (X x), fun c v => ⟨?_, fun a => nA ..⟩,
    fun b => ⟨plainNet_rename (hG b) fun q => ((q.1, q.2.1), e q.2.2), fun a => ⟨(tri _).ep (some b), nG ..⟩⟩,
    fun c c' v v' y y' k k' hy => cls _ _ _ _ _ _ k k' fun i => congrFun hy _,
    fun c v y k b q hq => funext fun i => ?_, fun x => ?_⟩
  · exact (hA c v).comp (g := fun x => partyBits e fun i k => x (i, k)) (by rintro (_ | _ | _) <;> exact Lit.var _)
  · simpa [partyBits] using zero c v _ k b (q, e.symm i) hq
  · convert tri (X x) using 1
    · simp only [X, funext_iff, Prod.forall, e.surjective.forall]
    · funext st
      rcases st with _ | b
      · simp only [fourWordCrossingParts, Option.elim_none, square, sum_word e, sum_lanes e]
        refine sum_congr rfl fun c _ => sum_congr rfl fun θ _ => sum_congr rfl fun u _ =>
          prod_congr rfl fun v _ => congrArg _ ?_
        ext (_ | _ | _) <;> rfl
      · rfl

def car (hi : Bool) (q : Fin 5) : Prop := if hi then q.1 < 3 else q.1 = 4
omit [Val] in
lemma card_car_eq_crossingWordCount (hi : Bool) :
    card {o : Option (Bool × Fin 5) // ∀ p ∈ o, car hi p.2} = card (Fin (crossingWordCount hi (.inl hi))) := by
  unfold car
  cases hi
  · convert (by decide : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, p.2.1 = 4} = 3) <;> simp [crossingWordCount]
  · convert (by decide : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, p.2.1 < 3} = 7) <;> simp [crossingWordCount]

lemma quad_halves (h : Quad D j p 4 (2 ^ l) s) :
    ∃ (B : Bool → Fin 4 → (PartyVariable → BitWord l) → WeightRing) (G : Bool → (Fin 4 → Fin 4 → BitWord l) → WeightRing),
      (∀ hi v, IsWordNet D j (132 + 40 * s) (B hi v)) ∧
      (∀ b, IsWordNet D j s fun a : Fin 4 × Fin 4 → BitWord l => G b fun v t => a (v, t)) ∧
      (∀ hi v y, B hi v y ≠ 0 → ∀ q, ¬ car hi q → y (some (.inr (!hi, q))) = 0) ∧
      ∀ x, Tri D j p (x 0 = x 2 ∧ x 1 = x 3) fun st =>
        st.elim (square (B false) x + square (B true) x) fun b => G b x := by
  obtain ⟨A, G, hA, hG, cls, zero, tri⟩ := quad_words h
  refine ⟨fun hi v y => cond hi (∑ c : Fin 4, A c.castSucc v y) (A (Fin.last 4) v y), G, ?_, hG, ?_, fun x => ?_⟩
  · rintro (_ | _) v
    · exact (hA _ v).mono (by omega)
    · exact (IsWordNet.add fun c : Fin 4 => hA c.castSucc v).mono (by simp; omega)
  · rintro (_ | _) v y k q hq <;> simp only [car, Bool.false_eq_true, ite_true, ite_false] at hq
    · exact zero _ v y k _ q (by simp; omega)
    · obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero k
      exact zero _ v y hc _ q (by simp; omega)
  · have low : square (fun v y => ∑ c : Fin 4, A c.castSucc v y) x = ∑ c : Fin 4, square (A c.castSucc) x := by
      simp only [square]
      rw [sum_comm (s := univ (α := Fin 4))]
      refine sum_congr rfl fun θ _ => ?_
      rw [sum_comm (s := univ (α := Fin 4))]
      exact sum_congr rfl fun u _ => prod_sum_diag _ fun c c' v v' k k' =>
        Fin.castSucc_injective _ (cls _ _ _ _ _ _ k k' rfl)
    convert tri x using 3
    rw [Fin.sum_univ_castSucc, ← low, add_comm]
    rfl

theorem cross_words (h : Quad D j p 4 (2 ^ l) s) :
    ∃ A : CrossingTable (BitWord l), XId D j p A ∧ ∀ row st side, IsWordNet D j (1000 * (s + 2 ^ l)) (A row st side) := by
  obtain ⟨B, G, hB, hG, zero, tri⟩ := quad_halves h
  have hw : 0 < 2 ^ l := by positivity
  have good := fun hi => Row.cut (hB hi) (car hi) (zero hi) (card_car_eq_crossingWordCount hi)
  have rows : ∀ row st, Row D j (1000 * (s + 2 ^ l)) row (Fin (crossingWordCount row st))
      (Sum.elim (fun hi => square (B hi)) G st) := by
    rintro row (hi | b)
    · by_cases e : row = hi
      · subst e
        exact (good row).mono (by omega)
      · have : crossingWordCount hi (.inl hi) * 2 ^ l ≤ 7 * 2 ^ l := Nat.mul_le_mul_right _ (by cases hi <;> decide)
        exact (Row.send (good hi).net (by simp [crossingWordCount, e])).mono (by rw [Fintype.card_fin]; omega)
    · exact (Row.send (hG b) (by simp [crossingWordCount])).mono (by omega)
  choose A h1 h2 using rows
  exact ⟨A, ⟨Sum.elim (fun hi => square (B hi)) G, tri, h2⟩, h1⟩

end
end AbcFoundations.Diagonal.Splitting
