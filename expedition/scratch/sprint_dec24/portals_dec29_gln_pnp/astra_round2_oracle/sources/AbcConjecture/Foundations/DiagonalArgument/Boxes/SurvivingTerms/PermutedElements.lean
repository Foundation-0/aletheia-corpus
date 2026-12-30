module

public import AbcConjecture.Foundations.DiagonalArgument.Rearrangement.Dealing
public import AbcConjecture.Foundations.DiagonalArgument.Boxes.SurvivingTerms.Classes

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

abbrev Fld (Kt Kv : Type) := (Bool ⊕ Kt) ⊕ Kv
abbrev act {Kt Kv : Type} : Fld Kt Kv := .inl (.inl true)

section
variable {J P V Kt Kv : Type} [Fintype J] {S : J → F} {ν : J → P}

lemma moved_at (h : Set.InjOn ν {i | S i = 1}) {i : J} (hi : S i = 1) (v : J → F) : moved S ν v (ν i) = v i := by
  rw [moved, Fintype.sum_eq_single i fun j n => mul_eq_zero_of_left (ind_neg fun o => n (h o.1 hi o.2)) _,
    ind_pos ⟨hi, rfl⟩, one_mul]

lemma moved_empty {p : P} (h : ¬ ∃ i, S i = 1 ∧ ν i = p) (v : J → F) : moved S ν v p = 0 :=
  sum_eq_zero fun i _ => mul_eq_zero_of_left (ind_neg fun o => h ⟨i, o⟩) _

lemma pairCheckIndicator_eq_one_of_inactive {x : P × Fld Kt Kv → F} (h : ∀ i, x (i, act) ≠ 1) : PairCheckIndicator x = 1 :=
  ind_pos ⟨fun i m => absurd m (h i), fun i _ m => absurd m.1 (h i)⟩

lemma pairCheckIndicator_moved (x : J × Fld Kt Kv → F) (hS : ∀ i, S i = x (i, act)) (h : Set.InjOn ν {i | S i = 1}) :
    PairCheckIndicator (fun p : P × Fld Kt Kv => moved S ν (fun i => x (i, p.2)) p.1) = PairCheckIndicator x := by
  have q : ∀ i, x (i, act) = 1 → ∀ c, moved S ν (fun i => x (i, c)) (ν i) = x (i, c) :=
    fun i m c => moved_at h ((hS i).trans m) _
  refine (pairCheckIndicator_eq_prod_of_cover (K := Unit) (fun _ => x) _ (fun _ => ν) (fun p m => ?_) fun _ i m => ⟨fun _ => q i m _,
    fun _ => q i m _, fun _ _ _ => rfl, fun j m' => ⟨fun o => h ((hS i).trans m) ((hS j).trans m') o,
    by simp only [q i m, q j m']⟩⟩).trans (Fintype.prod_unique _)
  by_contra n
  refine zero_ne_one ((moved_empty (fun ⟨i, a, b⟩ => n ⟨(), i, (hS i).symm.trans a, b⟩) _).symm.trans m)

lemma prod_moved [Fintype P] (h : Set.InjOn ν {i | S i = 1}) (Y : J → V → F) (Φ : (V → F) → WeightRing) (h0 : Φ 0 = 1) :
    ∏ p, Φ (fun c => moved S ν (Y · c) p) = ∏ i, if S i = 1 then Φ (Y i) else 1 := by
  rw [← prod_filter]
  refine (prod_of_injOn ν (by simpa using h) (by simp) (fun p _ n => ?_) fun i m => ?_).symm
  · rw [← h0]
    exact congrArg Φ (funext fun c => moved_empty (by simpa using n) _)
  · exact congrArg Φ (funext fun c => (moved_at h (mem_filter.1 m).2 (Y · c)).symm)
end

lemma inst_pack : ∃ c, ∀ (a j k κ : ℕ) (J Kt Kv : Type) [Fintype J] [Fintype Kt] [Fintype Kv],
    card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 0 < a → κ ≤ j →
    ∃ (J₁ : Type) (_ : Fintype J₁) (Y : (J × Fld Kt Kv → F) → J₁ × Fld Kt Kv → F), card J₁ ≤ c * (j + 1) * 2 ^ κ * a ∧
      (∀ x, Cls a κ (wt fun i => x (i, act)) → PairCheckIndicator (Y x) = PairCheckIndicator x) ∧
      Fn (c * (j + 1) ^ 2 * 2 ^ j * a * (card Kt + card Kv + k + 1))
        fun x => Sum.elim (fun _ : Unit => ind (Cls a κ (wt fun i => x (i, act)))) (Y x) := by
  obtain ⟨c, H⟩ := con
  refine ⟨60 * c + 300, fun a j k κ J Kt Kv _ _ _ hJ hk a0 hκ => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hκ
  obtain ⟨J₁, _, ν, c1, c2, c3⟩ := H J (Fld Kt Kv) i (2 ^ κ * a) (κ + k) (hJ.trans_eq (by ring))
    (by rw [pow_add]; exact Nat.mul_le_mul_left _ hk)
  refine ⟨J₁, inferInstance, fun x p => if Cls a κ (wt fun i => x (i, act)) then
    moved (fun i => x (i, act)) (ν fun i => x (i, act)) (fun i => x (i, p.2)) p.1 else 0,
    c1.trans (by rw [mul_assoc (_ * _)]; gcongr <;> omega), fun x h => ?_, ?_⟩
  · simp only [h, ite_true]
    exact pairCheckIndicator_moved x (fun _ => rfl) (c2 _ h.le)
  have fl : Lit fun x : J × Fld Kt Kv ⊕ Unit ⊕ J₁ × Fld Kt Kv → F => x (.inr (.inl ())) := .var _
  refine ((pc_ind_class_flag (act := fun x i => x (.inl (i, act))) (fun _ => .var _) fl hJ hk hκ).mul (plainNet_ite fl
    (plainNet_rename c3 (Sum.elim (fun i => .inl (i, act)) fun p =>
      p.1.elim (fun i => .inl (i, p.2)) fun i => .inr (.inr (i, p.2))))
    (isPlainNet_eq (f := fun x p => x (.inr (.inr p))) (g := fun _ _ => 0) (fun _ => .var _) fun _ => .const _))).mono
    ?_ fun x => ?_
  · have e : card (Fld Kt Kv) = 2 + card Kt + card Kv := by simp
    rw [Fintype.card_prod, e]
    have hN : 0 < 2 ^ (κ + i) * a := by positivity
    have c1' : card J₁ ≤ c * (κ + i + 1) * (2 ^ (κ + i) * a) := c1.trans (by gcongr; omega)
    rw [show 2 ^ i * (2 ^ κ * a) = 2 ^ (κ + i) * a by ring, mul_assoc _ (2 ^ _) a]
    generalize 2 ^ (κ + i) * a = N at *
    obtain ⟨M, hM⟩ : ∃ M, M = (κ + i + 1) * (card Kt + card Kv + k + 1) := ⟨_, rfl⟩
    have hM' : 2 + card Kt + card Kv + (κ + k) + i + 1 ≤ 3 * M := by
      rw [hM]; nlinarith [Nat.zero_le ((κ + i) * (card Kt + card Kv + k))]
    have h1 : 50 * (card J + 1) * (κ + i + k + 2) ≤ 50 * (2 * N) * (3 * M) := by gcongr <;> omega
    have h2 : c * (i + 1) * N * (2 + card Kt + card Kv + (κ + k) + i + 1) ≤ c * (κ + i + 1) * N * (3 * M) := by
      gcongr; omega
    have h3 : card J₁ * (2 + card Kt + card Kv) ≤ c * (κ + i + 1) * N * (3 * M) := Nat.mul_le_mul c1' (by omega)
    have h4 : N * M ≤ (κ + i + 1) * (N * M) := Nat.le_mul_of_pos_left _ (by omega)
    rw [show (60 * c + 300) * (κ + i + 1) ^ 2 * N * (card Kt + card Kv + k + 1) =
      (60 * c + 300) * (κ + i + 1) * N * M by rw [hM]; ring]
    linarith
  · rw [ite_ind_eq_ind_and, ind_mul]
    refine ind_congr ?_
    simp only [funext_iff, Sum.forall, Unique.forall_iff, Sum.elim_inl, Sum.elim_inr, Prod.forall (α := J₁)]
    refine and_congr_right fun h => ?_
    rw [h, ind_eq_one]
    by_cases q : Cls a κ (wt fun i => x (.inl (i, act)))
    · simp only [q, q.le, ite_true, true_and, not_true, false_imp_iff, and_true, true_imp_iff, moved]
    · simp only [q, ite_false, false_imp_iff, true_and, not_false_iff, true_imp_iff]

end
end AbcFoundations.Diagonal.SurvivingTermBatches
