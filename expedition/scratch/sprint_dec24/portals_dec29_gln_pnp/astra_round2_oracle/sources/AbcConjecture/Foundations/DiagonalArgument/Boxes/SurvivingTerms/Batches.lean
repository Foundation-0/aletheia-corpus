module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.Defs
public import AbcConjecture.Foundations.DiagonalArgument.Boxes.SurvivingTerms.PermutedElements

@[expose] public section

namespace AbcFoundations.Diagonal.SurvivingTermBatches
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.nil

lemma rc_elim {T s : ℕ} {ι B : Type} [Fintype B] {p : (Bits T → ι ⊕ B → F) → Prop} {q : (Bits T → ι → F) → Prop}
    (h : HasCoverNet s fun x => ind (p x)) (f : (Bits T → ι → F) → Bits T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : HasCoverNet (card B + s) fun x => ind (q x) :=
  rc_congr (rc_sum h) le_rfl fun x => (Diagonal.NetAux.sum_ind _ (e x)).symm

lemma cred_graph {T s a : ℕ} {ι κ A : Type} [Fintype A] {f : (Bits T → ι → F) → WeightRing} {g : (Bits T → κ → F) → WeightRing}
    {P : (Bits T → ι → F) → Prop} (U : (Bits T → ι → F) → Bits T → A → F) (hA : card A ≤ a)
    (hL : IsSingleAdviceNet s 0 fun x : Bits T → ι ⊕ A → F =>
      ind (P (fun h i => x h (.inl i)) ∧ (fun h i => x h (.inr i)) = U fun h i => x h (.inl i)))
    (r : (ι ⊕ A → F) → κ → F) (hr : ∀ k, Lit (r · k)) (e : ∀ x, P x → f x = g fun h => r (Sum.elim (x h) (U x h))) :
    CRed s 0 a (fun x => ind (P x) * f x) g := by
  refine ⟨A, inferInstance, _, r, hA, hL, fun _ => IsSignOrZero.ind _, hr, fun x => ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, ind_and, mul_assoc, ← mul_sum]
  rw [sum_ind' (U x) fun u => g fun h => r (Sum.elim (x h) (u h))]
  by_cases h : P x
  · rw [e x h]
  · rw [ind_neg h, zero_mul, zero_mul]

lemma batch_size {c d j W a t k T P q n : ℕ} (hq : q ≤ W) (hn : n ≤ c * (j + 1) * P * a) (hT : T ≤ a * (t + 1))
    (a0 : 0 < a) (P0 : 0 < P) :
    q * (1 + n * (2 + t)) + (q * (c * (j + 1) ^ 2 * P * a * (t + k + 1)) +
      d * (j + 1) ^ 4 * W * (n * (2 + t) + T + 1)) ≤
      (d + 1) * (3 * c + 2) * (j + 1) ^ 5 * P * W * a * (t + k + 1) := by
  obtain ⟨u, hu⟩ : ∃ u, u = P * a * (t + k + 1) := ⟨_, rfl⟩
  have u1 : a * (t + 1) ≤ u := by
    rw [hu, mul_assoc]; exact le_trans (by gcongr; omega) (Nat.le_mul_of_pos_left _ P0)
  have u0 : 0 < a * (t + 1) := by positivity
  have h1 : n * (2 + t) ≤ 2 * c * (j + 1) * u :=
    (Nat.mul_le_mul hn (show 2 + t ≤ 2 * (t + k + 1) by omega)).trans_eq (by rw [hu]; ring)
  have h2 : u ≤ (j + 1) * u := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : n * (2 + t) + T + 1 ≤ (2 * c + 2) * ((j + 1) * u) := by linarith
  have p4 : ∀ e ≤ 4, (j + 1) ^ e ≤ (j + 1) ^ 4 := fun e h => Nat.pow_le_pow_right (by omega) h
  have h4 : q * (1 + n * (2 + t)) ≤ W * ((j + 1) ^ 4 * ((2 * c + 2) * ((j + 1) * u))) :=
    Nat.mul_le_mul hq (le_trans (by omega) (h3.trans (Nat.le_mul_of_pos_left _ (by positivity))))
  have h5 : q * (c * (j + 1) ^ 2 * P * a * (t + k + 1)) ≤ W * (c * ((j + 1) ^ 4 * ((j + 1) * u))) :=
    Nat.mul_le_mul hq (le_trans (le_of_eq (by rw [hu]; ring))
      (Nat.mul_le_mul_left c (Nat.mul_le_mul_right ((j + 1) * u) (p4 1 (by omega)))))
  have h6 := Nat.mul_le_mul_left (d * (j + 1) ^ 4 * W) h3
  rw [show (d + 1) * (3 * c + 2) * (j + 1) ^ 5 * P * W * a * (t + k + 1) =
    (d + 1) * (3 * c + 2) * (W * ((j + 1) ^ 4 * ((j + 1) * u))) by rw [hu]; ring]
  have : 0 ≤ d * c * (W * ((j + 1) ^ 4 * ((j + 1) * u))) := Nat.zero_le _
  linarith

lemma batch : ∃ c, ∀ (T W a j k κ : ℕ) (Q J Kt Kv : Type) [Fintype Q] [Fintype J] [Fintype Kt] [Fintype Kv],
    card Q ≤ W → card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 0 < a → κ ≤ j → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T →
    T ≤ a * (card Kt + card Kv + 1) →
    ∃ (Q₁ J₁ : Type) (_ : Fintype Q₁) (_ : Fintype J₁) (Good : (Bits T × Q × J → F) → Prop)
      (Z : (Bits T → Q × J × Fld Kt Kv → F) → Bits T → Q₁ × J₁ × Fld Kt Kv → F),
      2 ^ κ * card Q₁ ≤ c * (j + 1) ^ 3 * W ∧ card J₁ ≤ c * (j + 1) * 2 ^ κ * a ∧
      (∀ S, wt S ≤ a * W * 2 ^ T → Good S) ∧
      (∀ x, Good (fun p => x p.1 (p.2.1, p.2.2, act)) → PrT (Z x) =
        ∏ g, ∏ q, if Cls a κ (wt fun i => x g (q, i, act)) then PairCheckIndicator fun p => x g (q, p) else 1) ∧
      HasCoverNet (c * (j + 1) ^ 5 * 2 ^ j * W * a * (card Kt + card Kv + k + 1))
        fun x : Bits T → Q × J × Fld Kt Kv ⊕ Q₁ × J₁ × Fld Kt Kv → F =>
          ind (Good (fun p => x p.1 (.inl (p.2.1, p.2.2, act))) ∧
            (fun g p => x g (.inr p)) = Z fun g p => x g (.inl p)) := by
  obtain ⟨c, H⟩ := inst_pack
  obtain ⟨d, D⟩ := deal
  refine ⟨(d + 1) * (3 * c + 2), fun T W a j k κ Q J Kt Kv _ _ _ _ hQ hJ hk a0 hκ hW hW' hT => ?_⟩
  obtain ⟨J₁, _, Y, y1, y2, y3⟩ := H a j k κ J Kt Kv hJ hk a0 hκ
  obtain ⟨Q₁, _, Gd, ν, d1, d2, d3, d4⟩ := D T W j κ Q (J₁ × Fld Kt Kv) hQ hκ hW hW'
  let fl : (Bits T × Q × J → F) → Bits T × Q → F := fun S p => ind (Cls a κ (wt fun i => S (p.1, p.2, i)))
  let fx : (Bits T → Q × J × Fld Kt Kv → F) → Bits T × Q → F := fun x => fl fun p => x p.1 (p.2.1, p.2.2, act)
  refine ⟨Q₁, J₁, inferInstance, inferInstance, fun S => Gd (fl S),
    fun x g p => moved (fx x) (ν (fx x)) (fun r => Y (fun s => x r.1 (r.2, s)) p.2) (g, p.1),
    d1.trans (by gcongr; nlinarith), y1.trans (by gcongr; nlinarith), fun S h => d2 _ ?_, fun x h => ?_, ?_⟩
  · rw [mul_assoc] at h ⊢
    exact markov a0 (by simpa [mul_comm] using hQ) S h
  · rw [PrT, ← Fintype.prod_prod_type', ← Fintype.prod_prod_type']
    refine (prod_moved (d3 _ h) (fun r => Y fun s => x r.1 (r.2, s)) PairCheckIndicator (pairCheckIndicator_eq_one_of_inactive fun _ => zero_ne_one)).trans
      (prod_congr rfl fun r _ => ?_)
    by_cases q : Cls a κ (wt fun i => x r.1 (r.2, i, act))
    · rw [ite_eq_left q, ite_eq_left (ind_pos q), y2 _ q]
    · rw [ite_eq_right q, ite_eq_right fun o => q (ind_eq_one.1 o)]
  refine rc.mono (rc_elim (B := Q × (Unit ⊕ J₁ × Fld Kt Kv)) (rc_congr (rc_mul (rc.loc (isPlainNet_forall fun q : Q =>
    plainNet_rename y3 (Sum.elim (fun s => .inl (.inl (q, s))) fun s => .inr (q, s))))
    (rc_comp (f := fun x => Sum.elim (fun q => x (.inr (q, .inl ()))) fun p =>
      p.1.elim (fun q => x (.inr (q, .inr p.2))) fun q => x (.inl (.inr (q, p.2)))) d4 ?_)) le_rfl
      fun x => by rw [prod_ind, ind_mul])
    (fun x g p => Sum.elim (fun _ => fx (fun g s => x g (.inl s)) (g, p.1)) (Y fun s => x g (.inl (p.1, s))) p.2)
    fun x b => ?_) ?_
  · rintro (q | ⟨q | q, p⟩) <;> exact .var _
  · simp only [Sum.elim_inl, Sum.elim_inr]
    refine (and_congr_left' ⟨fun h => funext₂ fun g p => congrFun (h g p.1) p.2, fun h g q => h ▸ rfl⟩).trans
      (and_congr_right ?_)
    rintro rfl
    exact and_congr_right' ⟨fun h => funext₂ fun g p => h g p.1 p.2, fun h g q p => congrFun₂ h g (q, p)⟩
  · have e : card (Fld Kt Kv) = 2 + (card Kt + card Kv) := by simp [add_assoc]
    simp only [Fintype.card_prod, e, Fintype.card_sum (α := Unit), Fintype.card_unit]
    exact batch_size hQ (y1.trans (by gcongr)) hT a0 (Nat.two_pow_pos j)

end
end AbcFoundations.Diagonal.SurvivingTermBatches
