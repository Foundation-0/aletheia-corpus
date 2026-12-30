module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.InstanceStep.FirstExpansion

@[expose] public section

namespace AbcFoundations.Diagonal.InstanceStep
open Finset SortingNetworks Classical
open W (F)
open Comp (Lit)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w D i s u m : ℕ} {p : UseSizes} {J Kt T : Type} [Fintype J] [Fintype Kt] [Fintype T]
  (A : RemovalHostPair x w) (Lc : Trs J Kt T x w) (et : Kt ↪ T) (em : MaskIndex x ↪ Fin w) (c : J → Bool ⊕ Kt → F)
  (y : J → Ln x w → F) (t : J → Bool × Ln x w → F)

def Phi (u : J → MaskAndAuxiliaryIndex x w → F) (σ : J → HalfAxisShareIndex x w → F) : WeightRing := ∏ j, phi A (c j) (u j) (σ j) (y j) (t j)
def Net (u : J → MaskAndAuxiliaryIndex x w → F) (σ : J → HalfAxisShareIndex x w → F) (Y : TransferKind₂ x → TransferAuxiliaryIndex J T x w → F) : WeightRing :=
  Phi A c y t u σ * ∏ κ, tr Lc c (fun j k => u j (.inl k)) σ κ (Y κ)
def AuxiliaryPairCheckWeight (u : J → MaskAndAuxiliaryIndex x w → F) (Y : TransferKind₂ x → TransferAuxiliaryIndex J T x w → F) : WeightRing := (∏ o, PairCheckIndicator (ar et em c u o)) * ∏ κ, PairCheckIndicator (Y κ)
def TrExp (D i : ℕ) (p : UseSizes) (u m : ℕ) : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ Kt) → F),
  IsValidPairControl (fun j k => c (j, k)) → Exp D i p u m
    (fun z : J × Ln κ w → F => ind (∀ a b, Mate (fun j k => c (j, k)) a b → ∀ k, z (a, k) = z (b, k)))
    (fun z y => Lc κ (Sum.elim (Sum.elim c z) y) * PairCheckIndicator y) fun _ y => trN y

variable {A c y t}
lemma Phi_supp (h1 : Supp A) {u σ} (h : Phi A c y t u σ ≠ 0) (j : J) :
    IsAdmissibleMask (c j (.inl true)) (fun k => u j (.inl k)) ∧ (∀ r i, u j (.inl (.inl r)) = 0 → u j (.inr (r, i)) = 0) ∧
    ∀ h c i, u j (.inl (.inr (h, c))) = 0 → σ j (h, ⟨c, i⟩) = 0 :=
  supp h1 (prod_ne_zero_iff.1 h j (mem_univ _))

lemma net_mul_eq_ind_mul_prod_transfer (h1 : Supp A) (u σ Y) : Net A Lc c y t u σ Y * AuxiliaryPairCheckWeight et em c u Y =
    ind (IsValidPairControl c ∧ ∀ j, u j = u (mate c j)) * Phi A c y t u σ *
      ∏ κ, tr Lc c (fun j k => u j (.inl k)) σ κ (Y κ) * PairCheckIndicator (Y κ) := by
  by_cases z : Phi A c y t u σ = 0
  · simp [Net, z]
  rw [Net, AuxiliaryPairCheckWeight, prod_pairCheckIndicator_eq_valid_mate et em fun j => ⟨(Phi_supp h1 z j).1, (Phi_supp h1 z j).2.1⟩, prod_mul_distrib]
  ring

lemma nrm_mul_ind {a : WeightRing} {r : ℝ} (h : nrm D a ≤ r) (q : Prop) : nrm D (a * ind q) ≤ r :=
  nrm_mul_le.trans ((mul_le_of_le_one_right (nrm_nonneg ..) (nrm_ind_le q)).trans h)
lemma nrm_prod_pow {I : Type} [Fintype I] {f : I → WeightRing} {n : ℕ} (h : ∀ j, nrm D (f j) ≤ 2 ^ n) :
    nrm D (∏ j, f j) ≤ 2 ^ (card I * n) :=
  (nrm_prod_le ..).trans ((prod_le_prod₀ (fun _ _ => nrm_nonneg ..) fun j _ => h j).trans_eq (by
    rw [prod_const, card_univ, ← pow_mul, mul_comm]))

lemma Phi_size (hA : ∀ b y, VariablesInRange i (i + 1) (A b y) ∧ nrm D (A b y) ≤ 2 ^ (2 * s)) (u σ) :
    VariablesInRange i (i + 1) (Phi A c y t u σ) ∧ nrm D (Phi A c y t u σ) ≤ 2 ^ (card J * (2 * s)) := by
  refine ⟨VariablesInRange.prod fun j _ => ?_, nrm_prod_pow fun j => ?_⟩ <;> unfold phi FacesEqualIndicator <;> split_ifs
  exacts [(hA ..).1, (hA ..).1.mul (IsSignOrZero.ind _).ep, (IsSignOrZero.ind _).ep.mul (IsSignOrZero.ind _).ep, (hA ..).2,
    nrm_mul_ind (hA ..).2 _, nrm_mul_ind ((nrm_ind_le _).trans (one_le_pow₀ one_le_two)) _]

lemma expansion_prod_transfer_tests (h1 : Supp A) (hA : ∀ b y, VariablesInRange i (i + 1) (A b y) ∧ nrm D (A b y) ≤ 2 ^ (2 * s))
    (h3 : TrExp Lc D (i + 1) p u m) (U : J → MaskAndAuxiliaryIndex x w → F) (σ : J → HalfAxisShareIndex x w → F) :
    Exp D (i + 1) p (card (TransferKind₂ x) * u) (card J * (2 * s) + card (TransferKind₂ x) * m)
      (fun _ : Unit => ind (IsValidPairControl c ∧ ∀ j, U j = U (mate c j)) * Phi A c y t U σ * ind (∀ j, σ j = σ (mate c j)))
      (fun _ (Y : TransferKind₂ x → TransferAuxiliaryIndex J T x w → F) => ind (IsValidPairControl c ∧ ∀ j, U j = U (mate c j)) * Phi A c y t U σ *
        ∏ κ, tr Lc c (fun j k => U j (.inl k)) σ κ (Y κ) * PairCheckIndicator (Y κ)) fun _ Y b => ∑ κ, trN (Y κ) b := by
  by_cases z : ind (IsValidPairControl c ∧ ∀ j, U j = U (mate c j)) * Phi A c y t U σ = 0
  · exact exp_zero (fun _ => by rw [z, zero_mul]) fun _ _ => by rw [z, zero_mul]
  obtain ⟨hv, e⟩ := ind_ne (left_ne_zero_of_mul z)
  have z := Phi_supp h1 (right_ne_zero_of_mul z)
  have h := mate_inv c hv
  have e' : ∀ j, (fun k => U j (.inl k)) = fun k => U (mate c j) (.inl k) := fun j => by rw [← e j]
  have k := Exp.prod fun κ : TransferKind₂ x => exp_at
    (h3 κ.2 _ (ck_mate_iff_of_mask (L := Unit) h (fun j => (z j).1) e' κ).1) fun q => σ q.1 (κ.1, ⟨κ.2, q.2⟩)
  refine (exp_mul k (fun _ => ind (IsValidPairControl c ∧ ∀ j, U j = U (mate c j)) * Phi A c y t U σ)
    (fun _ => (IsSignOrZero.ind _).ep.mul ((Phi_size hA U σ).1.mono i.zero_le le_rfl))
    fun _ => mul_comm (Phi A c y t U σ) _ ▸ nrm_mul_ind (Phi_size hA U σ).2 _).congr (fun _ => ?_) fun _ _ => rfl
  rw [prod_ind, prod_test h (fun j => (z j).1) (fun j => (z j).2.2) e']

lemma exp_two (h1 : Supp A) (hA : ∀ b y, VariablesInRange i (i + 1) (A b y) ∧ nrm D (A b y) ≤ 2 ^ (2 * s))
    (h3 : TrExp Lc D (i + 1) p u m) (v : J → MaskAndAuxiliaryIndex x w ⊕ HalfAxisShareIndex x w → F) :
    Exp D (i + 1) p (card (TransferKind₂ x) * u) (card J * (2 * s) + card (TransferKind₂ x) * m) (fun _ : Unit => F1 A c y t v)
      (fun _ Y => Net A Lc c y t (fun j k => v j (.inl k)) (fun j k => v j (.inr k)) Y *
        AuxiliaryPairCheckWeight et em c (fun j k => v j (.inl k)) Y) fun _ Y b => ∑ κ, trN (Y κ) b := by
  have e : F1 A c y t v = ind (IsValidPairControl c ∧ ∀ j, (fun k => v j (.inl k)) = fun k => v (mate c j) (.inl k)) *
      Phi A c y t (fun j k => v j (.inl k)) (fun j k => v j (.inr k)) *
      ind (∀ j, (fun k => v j (.inr k)) = fun k => v (mate c j) (.inr k)) := by
    rw [mul_right_comm, ind_mul, F1, ← mul_assoc, ind_mul]
    refine congrArg (· * _) (ind_congr ?_)
    simp only [funext_iff, Sum.forall (α := MaskAndAuxiliaryIndex x w), forall_and, and_assoc]
  simp only [e, net_mul_eq_ind_mul_prod_transfer Lc et em h1]
  exact expansion_prod_transfer_tests Lc h1 hA h3 (fun j k => v j (.inl k)) fun j k => v j (.inr k)

end
end AbcFoundations.Diagonal.InstanceStep
