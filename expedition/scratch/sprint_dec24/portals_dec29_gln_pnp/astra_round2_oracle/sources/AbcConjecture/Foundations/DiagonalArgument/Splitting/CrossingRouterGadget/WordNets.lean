module

public import AbcConjecture.Foundations.DiagonalArgument.Nets.Size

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

variable [Val] {ι κ : Type} {D j l s s' : ℕ}

def IsWordNet (D j s : ℕ) (f : (ι → BitWord l) → WeightRing) : Prop :=
  HasWordNet s f ∧ ∀ a, VariablesInRange j (j + 1) (f a) ∧ nrm D (f a) ≤ 2 ^ (2 * s)

def IsWordLiteral (g : (ι → BitWord l) → BitWord l) : Prop := ∃ r : Option ι, ∀ x, g x = r.elim 0 x

omit [Val] in
lemma IsWordLiteral.var (i : ι) : IsWordLiteral fun x : ι → BitWord l => x i := ⟨some i, fun _ => rfl⟩
omit [Val] in
lemma IsWordLiteral.opt (o : Option κ) (r : κ → ι) : IsWordLiteral fun x : ι → BitWord l => o.elim 0 fun k => x (r k) :=
  ⟨o.map r, fun _ => by cases o <;> rfl⟩

lemma pc_sum_oneHot {J : Type} [Fintype J] {Φ : J → (ι → F) → WeightRing} (h : ∀ c, IsPlainNet s (Φ c)) :
    IsPlainNet (card J + (8 * 2 ^ card J + card J * (10 * s))) fun x => ∑ c, Φ c x := by
  have hot := plainNet_rename (isPlainNet_of_isSignOrZero J fun b => ind (∃ c, b = Pi.single c 1)) (Sum.inr : J → ι ⊕ J)
  have gate := isPlainNet_prod fun c => ite_plainNet _ _ _ _ (Lit.var (Sum.inr c : ι ⊕ J)) (plainNet_rename (h c) Sum.inl)
  refine plainNet_congr (isPlainNet_sum (hot.mul gate)) fun x => ?_
  refine Fintype.sum_of_injective (fun c => Pi.single c (1 : F)) (fun c c' e => ?_) _ _ (fun b hb => ?_) fun c => ?_
  · by_contra hne
    simpa [hne] using congrFun e c
  · exact mul_eq_zero_of_left (ind_neg fun ⟨c, e⟩ => hb ⟨c, e.symm⟩) _
  · rw [ind_pos ⟨c, rfl⟩, one_mul, Fintype.prod_eq_single c fun c' hc => by simp [hc]]
    simp

namespace IsWordNet
variable {f g : (ι → BitWord l) → WeightRing}

lemma mono (h : IsWordNet D j s f) (hs : s ≤ s') : IsWordNet D j s' f :=
  ⟨isPlainNet_mono h.1 hs, fun a => ⟨(h.2 a).1, (h.2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩

lemma congr (h : IsWordNet D j s f) (e : ∀ a, g a = f a) : IsWordNet D j s g := by rwa [funext e]

lemma comp [Nonempty κ] (h : IsWordNet D j s f) {t : (κ → BitWord l) → ι → BitWord l} (ht : ∀ i, IsWordLiteral (t · i)) :
    IsWordNet D j s fun x => f (t x) := by
  refine ⟨IsPlainNet.comp h.1 (g := fun x q => t (fun k p => x (k, p)) q.1 q.2) fun q => ?_, fun a => h.2 _⟩
  obtain ⟨r, hr⟩ := ht q.1
  simp only [hr]
  cases r with
  | none => exact Lit.const 0
  | some k => exact Lit.var (k, q.2)

lemma prod {J : Type} [Fintype J] {f : J → (ι → BitWord l) → WeightRing} (h : ∀ c, IsWordNet D j s (f c)) :
    IsWordNet D j (card J * s) fun x => ∏ c, f c x := by
  refine ⟨isPlainNet_prod fun c => (h c).1, fun a => ⟨VariablesInRange.prod fun c _ => ((h c).2 a).1, (nrm_prod_le ..).trans ?_⟩⟩
  refine (prod_le_prod₀ (fun c _ => nrm_nonneg ..) fun c _ => ((h c).2 a).2).trans_eq ?_
  rw [prod_const, ← pow_mul, card_univ]
  congr 1; ring

private lemma nrm_sum_pow {J : Type} [Fintype J] {w : J → WeightRing} {n : ℕ} (hJ : card J ≤ 2 ^ n)
    (h : ∀ c, nrm D (w c) ≤ 2 ^ (2 * s)) (hs : n + 2 * s ≤ 2 * s') : nrm D (∑ c, w c) ≤ 2 ^ (2 * s') := by
  refine (nrm_sum_le ..).trans ((sum_le_card_nsmul _ _ _ fun c _ => h c).trans ?_)
  have hJ' : (card J : ℝ) ≤ 2 ^ n := by exact_mod_cast hJ
  rw [card_univ, nsmul_eq_mul]
  calc _ ≤ (2 : ℝ) ^ n * 2 ^ (2 * s) := by gcongr
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ one_le_two hs

lemma sum {B : Type} [Fintype B] {f : (ι ⊕ B → BitWord l) → WeightRing} (h : IsWordNet D j s f) :
    IsWordNet D j (card B * 2 ^ l + s) fun x => ∑ b : B → BitWord l, f (Sum.elim x b) := by
  refine ⟨?_, fun a => ⟨VariablesInRange.sum fun b _ => (h.2 _).1,
    nrm_sum_pow (n := card B * 2 ^ l) (by simp [← pow_mul, mul_comm]) (fun b => (h.2 _).2) (by omega)⟩⟩
  refine plainNet_congr (isPlainNet_mono (isPlainNet_sum (B := B × Bits l) (plainNet_rename h.1
    fun y => y.1.elim (fun i => .inl (i, y.2)) fun b => .inr (b, y.2))) (by simp)) fun x => ?_
  refine ((Equiv.curry B (Bits l) F).sum_comp _).symm.trans (sum_congr rfl fun u _ => congrArg _ ?_)
  ext (i | i) <;> rfl

lemma add {J : Type} [Fintype J] {f : J → (ι → BitWord l) → WeightRing} (h : ∀ c, IsWordNet D j s (f c)) :
    IsWordNet D j (card J + (8 * 2 ^ card J + card J * (10 * s))) fun x => ∑ c, f c x := by
  refine ⟨pc_sum_oneHot fun c => (h c).1, fun a => ⟨VariablesInRange.sum fun c _ => ((h c).2 a).1, ?_⟩⟩
  rcases isEmpty_or_nonempty J with _ | _
  · simp
  have := Nat.mul_le_mul_right (10 * s) (Fintype.card_pos (α := J))
  exact nrm_sum_pow Nat.lt_two_pow_self.le (fun c => ((h c).2 a).2) (by omega)

lemma eq {J : Type} [Fintype J] (a b : J → ι) :
    IsWordNet D j (card J * 2 ^ l) fun x : ι → BitWord l => ind (∀ c, x (a c) = x (b c)) := by
  refine ⟨?_, fun x => ⟨(IsSignOrZero.ind _).ep, (nrm_ind_le _).trans (one_le_pow₀ one_le_two)⟩⟩
  refine plainNet_congr (isPlainNet_mono (isPlainNet_forall fun c => isPlainNet_forall fun p : Bits l => isPlainNet_one_ind (Lit.var (a c, p)) (Lit.var (b c, p))
    (Lit.var (a c, p)) fun u v _ => u = v) (by simp)) fun x => ind_congr ?_
  simp only [funext_iff]

end IsWordNet

end
end AbcFoundations.Diagonal.Splitting
