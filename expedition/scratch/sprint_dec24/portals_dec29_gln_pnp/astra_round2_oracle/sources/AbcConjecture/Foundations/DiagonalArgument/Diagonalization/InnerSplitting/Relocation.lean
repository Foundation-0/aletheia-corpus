module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.InnerSplitting.RelocationNets

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace CoverRelocation
open Splitting

section vars
variable (Q B R X Kt Ja Jb Wn : Type)
abbrev Aux := Q × R ⊕ Q × (Bool ⊕ Kt) ⊕ B × (Bool ⊕ Kt) ⊕ B × (R ⊕ X) ⊕ Q × Ja × Wn ⊕ B × Jb × Wn
abbrev Var := Q × X ⊕ Aux Q B R X Kt Ja Jb Wn
variable {Q B R X Kt Ja Jb Wn}
def vP (q : Q) : R ⊕ X → Var Q B R X Kt Ja Jb Wn := Sum.elim (fun r => .inr (.inl (q, r))) fun i => .inl (q, i)
def vC (q : Q) (t : Bool ⊕ Kt) : Var Q B R X Kt Ja Jb Wn := .inr (.inr (.inl (q, t)))
def vC' (b : B) (t : Bool ⊕ Kt) : Var Q B R X Kt Ja Jb Wn := .inr (.inr (.inr (.inl (b, t))))
def slotContentVar (b : B) (i : R ⊕ X) : Var Q B R X Kt Ja Jb Wn := .inr (.inr (.inr (.inr (.inl (b, i)))))
def vW (q : Q) (i : Ja × Wn) : Var Q B R X Kt Ja Jb Wn := .inr (.inr (.inr (.inr (.inr (.inl (q, i))))))
def vW' (b : B) (i : Jb × Wn) : Var Q B R X Kt Ja Jb Wn := .inr (.inr (.inr (.inr (.inr (.inr (b, i))))))
def rd {T : ℕ} {I Λ ι : Type} (v : I → Λ → ι) (z : Bits T → ι → F) (j : Bits T × I) (l : Λ) : F := z j.1 (v j.2 l)
end vars

variable {Q B R X Kt Ja Jb Wn N : Type} {T : ℕ}

def zeroPaddedContent (e : R ↪ N) (p : R ⊕ X → F) : N ⊕ X → F :=
  Sum.elim (Function.extend e (fun r => p (.inl r)) 0) fun i => p (.inr i)
lemma zeroPaddedContent_injective [Val] (e : R ↪ N) : (zeroPaddedContent (X := X) e).Injective := fun p p' h => by
  have h1 := (ext_eq e (fun r => p (.inl r)) fun r => p' (.inl r)).1 fun n => congrFun h (.inl n)
  funext i
  cases i with
  | inl r => exact h1 r
  | inr i => exact congrFun h (.inr i)
lemma literal_zeroPaddedContent [Val] {ι : Type} [Nonempty ι] (e : R ↪ N) (v : R ⊕ X → ι) (n : N ⊕ X) :
    Lit fun z : ι → F => zeroPaddedContent e (fun i => z (v i)) n := by
  cases n with
  | inl n => exact lit_extend₂ e (fun r => v (.inl r)) n
  | inr i => exact Lit.var _

def out (e : R ↪ N) (z : Var Q B R X Kt Ja Jb Wn → F) :
    (Q ⊕ B) × ((Bool ⊕ Kt) ⊕ N ⊕ X) ⊕ (Q × Ja ⊕ B × Jb) × Wn → F :=
  Sum.elim (fun p => p.1.elim (fun q => Sum.elim (fun t => z (vC q t)) (zeroPaddedContent e fun i => z (vP q i)) p.2)
      fun b => Sum.elim (fun t => z (vC' b t)) (zeroPaddedContent e fun i => z (slotContentVar b i)) p.2)
    fun p => p.1.elim (fun q => z (vW q.1 (q.2, p.2))) fun b => z (vW' b.1 (b.2, p.2))
lemma literal_out [Val] (e : R ↪ N) (k) : Lit fun z : Var Q B R X Kt Ja Jb Wn → F => out e z k := by
  rcases k with ⟨q | b, t | n⟩ | ⟨q | b, i⟩
  · exact Lit.var _
  · exact haveI : Nonempty (Var Q B R X Kt Ja Jb Wn) := ⟨vC q (.inl true)⟩; literal_zeroPaddedContent e (vP q) n
  · exact Lit.var _
  · exact haveI : Nonempty (Var Q B R X Kt Ja Jb Wn) := ⟨vC' b (.inl true)⟩; literal_zeroPaddedContent e (slotContentVar b) n
  · exact Lit.var _
  · exact Lit.var _

variable [Val] [Fintype Q] [Fintype B] [Fintype R] [Fintype X] [Fintype Kt] [Fintype Ja] [Fintype Jb] [Fintype Wn]

def wins {Ja : Type} [Fintype Ja] (E : (Wn → F) → WeightRing) (w : Ja × Wn → F) : WeightRing := ∏ j, E fun i => w (j, i)

lemma out_val (e : R ↪ N) (E : (Wn → F) → WeightRing) (z : Bits T → Var Q B R X Kt Ja Jb Wn → F) :
    both PrX (allW E) (fun g => out e (z g)) =
      ind (PrC (rd vC z) (rd vC' z) (fun j => zeroPaddedContent e (rd vP z j)) fun j => zeroPaddedContent e (rd slotContentVar z j)) *
        ((∏ j, wins E (rd vW z j)) * ∏ j, wins E (rd vW' z j)) := by
  unfold both
  congr 1
  · let ε := (Equiv.prodSumDistrib (Bits T) Q B).symm
    rw [PrX, pairCheckIndicator_eq, pairCheck_iff_forall_cover (I := fun _ : Unit => Bits T × Q ⊕ Bits T × B) (fun _ => ε) (fun _ => ε.injective)
      (fun j _ => ⟨(), ε.surjective j⟩) fun _ _ _ _ _ => rfl, Unique.forall_iff, PrC]
    congr 2 <;> funext i <;> rcases i with ⟨g, q⟩ | ⟨g, b⟩ <;> rfl
  · simp only [allW, Fintype.prod_sum_type, Fintype.prod_prod_type, prod_mul_distrib]
    rfl

def full (cd : ℕ → Kt → F) (lab : R → Option (ℕ × Bool)) (σ σ₁ : ℕ) (R₀ : ((R ⊕ X) ⊕ Ja × Wn → F) → WeightRing)
    (R₁ : ((R ⊕ X) ⊕ Jb × Wn → F) → WeightRing) (z : Bits T → Var Q B R X Kt Ja Jb Wn → F) : WeightRing :=
  ind (∀ j, ∑ q, cnt lab (fun r => rd vP z q (.inl r)) j ≤ σ) *
    net cd R₀ R₁ (fun q => ¬ Good σ₁ lab fun r => rd vP z q (.inl r)) (rd vP z) (rd vC z) (rd vC' z) (rd slotContentVar z)
      (rd vW z) (rd vW' z)

variable {cd : ℕ → Kt → F} {lab : R → Option (ℕ × Bool)} {σ σ₁ k i₀ : ℕ} {R₀ : ((R ⊕ X) ⊕ Ja × Wn → F) → WeightRing}
  {R₁ : ((R ⊕ X) ⊕ Jb × Wn → F) → WeightRing}

lemma isSignOrZero_full (h₀ : ∀ x, IsSignOrZero (R₀ x)) (h₁ : ∀ x, IsSignOrZero (R₁ x)) (z : Bits T → Var Q B R X Kt Ja Jb Wn → F) :
    IsSignOrZero (full cd lab σ σ₁ R₀ R₁ z) :=
  (IsSignOrZero.ind _).mul ((IsSignOrZero.ind _).mul ((IsSignOrZero.prod fun _ => (IsSignOrZero.ind _).mul ((IsSignOrZero.ind _).ite (h₀ _))).mul
    (IsSignOrZero.prod fun _ => (h₁ _).ite (IsSignOrZero.ind _))))

lemma sum_step {G S Λ A : Type} [Fintype G] [Fintype S] [Fintype Λ] [Fintype A] (f : (G → S × Λ ⊕ A → F) → WeightRing) :
    ∑ u, f u = ∑ a : G × S → Λ → F, ∑ b : G → A → F, f fun g => Sum.elim (fun l => a (g, l.1) l.2) (b g) := by
  rw [sum_sum_fun, sum_cells]

theorem full_sum (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hσ : 2 * k * σ ≤ σ₁ * card (Bits T × B))
    (hcd : ∀ a < card (Bits T × B), ∀ b < card (Bits T × B), cd a = cd b → a = b) (e : R ↪ N)
    {E : (Wn → F) → WeightRing} (hE : E 0 = 1) {V : (R → F) → (X → F) → WeightRing}
    (h₀ : ∀ κ, Good σ₁ lab κ → ∀ x, V κ x = ∑ w, R₀ (Sum.elim (Sum.elim κ x) w) * wins E w)
    (h₁ : ∀ κ x, V κ x = ∑ w, R₁ (Sum.elim (Sum.elim κ x) w) * wins E w) (x : Bits T → Q × X → F) :
    ∑ u : Bits T → Aux Q B R X Kt Ja Jb Wn → F, full cd lab σ σ₁ R₀ R₁ (fun g => Sum.elim (x g) (u g)) *
        both PrX (allW E) (fun g => out e (Sum.elim (x g) (u g))) =
      ∑ κ : Bits T × Q → R → F, ind (∀ j, ∑ q, cnt lab (κ q) j ≤ σ) * ∏ q, V (κ q) fun i => x q.1 (q.2, i) := by
  have w0 : ∀ (Ja : Type) [Fintype Ja], wins E (0 : Ja × Wn → F) = 1 := fun Ja _ => prod_eq_one fun _ _ => hE
  simp only [out_val, sum_step, sum_cells (X := Bits T) (S := B) (Λ := Jb × Wn)]
  refine sum_congr rfl fun κ _ => ?_
  have hp : ∀ u : Bits T → _ → F, rd vP (fun g => Sum.elim (x g) (Sum.elim (fun l => κ (g, l.1) l.2) (u g)) :
      Bits T → Var Q B R X Kt Ja Jb Wn → F) = fun q => Sum.elim (κ q) fun i => x q.1 (q.2, i) := fun u => by
    funext q i
    cases i <;> rfl
  simp only [full, hp, Sum.elim_inl, mul_assoc, ← mul_sum]
  by_cases hκ : ∀ j, ∑ q, cnt lab (κ q) j ≤ σ
  swap
  · simp only [ind_neg hκ, zero_mul]
  congr 1
  refine (net_sum (cn_not_good_le hl hσ hκ) hcd R₀ R₁ (w0 Ja) (w0 Jb) (zeroPaddedContent_injective e) _).trans (prod_congr rfl fun q _ => ?_)
  split_ifs with a
  exacts [(h₀ _ a _).symm, (h₁ ..).symm]

theorem full_coverNet_size {w x s₀ s₁ : ℕ} (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (e : Kt ≃ Fin w)
    (h₀ : IsTableFreeNet s₀ R₀) (h₁ : IsTableFreeNet s₁ R₁) (hT : 10 ^ 8 ≤ T) (hw : w = T + T) (hR : card Q * card R ≤ 2 ^ T)
    (h3 : (card Q + card B + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    IsSingleAdviceNet (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2) + (x * T ^ 4 +
      (card Q * (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (Ja × Wn) + 10 * s₀)) +
        card B * (10 * s₁ + 10 * (card (R ⊕ X) + card (Jb × Wn)))))) (x * T ^ 2)
      (full (T := T) (Q := Q) (B := B) (code e) lab σ σ₁ R₀ R₁) := by
  have hw' : card Kt = T + T := by rw [Fintype.card_congr e, Fintype.card_fin, hw]
  have T5 : 100 * T ≤ T ^ 5 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ ((by omega : 100 ≤ T).trans (Nat.le_self_pow (by simp) T))
  have hx : (card Q + card B + 1) * (100 * T) ≤ x := (Nat.mul_le_mul_left _ T5).trans h3
  have hq : card Q + card B + 1 ≤ 2 ^ T := (Nat.le_mul_of_pos_right _ (by omega)).trans (hx.trans h4)
  have p0 := Nat.two_pow_pos T
  have cb : ∀ (I : Type) [Fintype I], card (Bits T × I) = 2 ^ T * card I := fun I _ => by simp
  have c0 : IsTableFreeNet (x * 2 ^ T) fun y : Bits T × ((Q ⊕ B) × (Bool ⊕ Kt)) → F =>
      ind (ControlsMatchActiveBits (code e) (fun (j : Bits T × Q) t => y (j.1, .inl j.2, t))
        fun (j : Bits T × B) t => y (j.1, .inr j.2, t)) := by
    let := Val.nil
    rcases isEmpty_or_nonempty (Q ⊕ B) with h | h
    · have : IsEmpty Q := ⟨fun q => h.elim (.inl q)⟩
      have : IsEmpty B := ⟨fun q => h.elim (.inr q)⟩
      exact plainNet_congr plainNet_one fun y => ind_pos ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    refine isPlainNet_mono (isPlainNet_controlsMatchActiveBits e ?_ ?_ (fun _ _ => Lit.var _) fun _ _ => Lit.var _) ?_
    · rw [cb, hw, pow_add]
      exact Nat.mul_lt_mul_of_pos_left (by omega) p0
    · rw [cb, hw, pow_add]
      exact Nat.mul_le_mul_left _ (by omega)
    · rw [cb, cb, hw]
      calc _ ≤ 10 * (2 ^ T * (card Q + card B + 1)) * (10 * T) := by gcongr <;> [nlinarith; omega]
        _ = (card Q + card B + 1) * (100 * T) * 2 ^ T := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hx
  have c1 := (HasAdviceCoverNet.plain (I := Unit) hT (fun _ => c0) (by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, hw']
    nlinarith) h4).adviceCoverNet_rename (κ := Var Q B R X Kt Ja Jb Wn) fun p => p.1.elim vC vC' p.2
  have c2 : IsPlainNet (card Q * (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (Ja × Wn) + 10 * s₀)))
      fun z : Var Q B R X Kt Ja Jb Wn → F => ∏ q, ind (z (vC q (.inl true)) = 1 ↔
        ¬ Good σ₁ lab fun r => z (vP q (.inl r))) *
        normalItemFactor R₀ (z (vC q (.inl true))) (fun i => z (vP q i)) fun i => z (vW q i) := isPlainNet_prod fun q => by
    have : Nonempty (Var Q B R X Kt Ja Jb Wn) := ⟨vC q (.inl true)⟩
    have : card R ≤ card Q * card R := Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.2 ⟨q⟩)
    exact (plainNet_not_good hl (by rw [pow_succ]; omega) (fun _ => Lit.var _) (Lit.var _)).mul
      (plainNet_nrmF h₀ (Lit.var _) (fun _ => Lit.var _) fun _ => Lit.var _)
  have c3 : IsPlainNet (card B * (10 * s₁ + 10 * (card (R ⊕ X) + card (Jb × Wn))))
      fun z : Var Q B R X Kt Ja Jb Wn → F => ∏ b,
        bigF R₁ (z (vC' b (.inl true))) (fun i => z (slotContentVar b i)) fun i => z (vW' b i) := isPlainNet_prod fun b => by
    have : Nonempty (Var Q B R X Kt Ja Jb Wn) := ⟨vC' b (.inl true)⟩
    exact plainNet_bigF h₁ (Lit.var _) (fun _ => Lit.var _) fun _ => Lit.var _
  refine ((HasAdviceCoverNet.of (coverNet_sum_cnt_le (σ := σ) hl hR (κ := fun (z : Var Q B R X Kt Ja Jb Wn → F) q r => z (vP q (.inl r)))
    fun _ _ => Lit.var _)).mul (c1.mul (HasAdviceCoverNet.loc (c2.mul c3)))).mono le_rfl (by simp) fun _ z => ?_
  simp only [full, net, Fintype.prod_prod_type, prod_mul_distrib (s := (univ : Finset (Bits T)))]
  rfl

end CoverRelocation

open Splitting CoverRelocation in
theorem relocate_of_split [Val] {P : SplittingParameters} {k σ₁ nR T Wb x : ℕ} {nw sz : Bool → ℕ} {X Wn Q R : Type} [Fintype X] [Fintype Wn]
    [Fintype Q] [Fintype R] {E : (Wn → F) → WeightRing} {f : (X → F) → WeightRing} {lab : R → Option (ℕ × Bool)}
    {V : (R → F) → (X → F) → WeightRing} (hV : Ref P k f lab V) (hR : card R ≤ nR)
    (h : ∀ big, ∃ Rn : ((R ⊕ X) ⊕ Fin (nw big) × Wn → F) → WeightRing, IsTableFreeNet (sz big) Rn ∧ (∀ x, IsSignOrZero (Rn x)) ∧
      ∀ κ, big = true ∨ Good σ₁ lab κ → ∀ x,
        V κ x = ∑ w, Rn (Sum.elim (Sum.elim κ x) w) * ∏ j, E fun i => w (j, i)) (h0 : E 0 = 1)
    (hT : 10 ^ 8 ≤ T) (h1 : card Q * 2 ^ T ≤ P.Q) (h2 : 2 * k * P.σ ≤ σ₁ * (Wb * 2 ^ T))
    (h3 : (card Q + Wb + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) (h5 : card Q * nR ≤ 2 ^ T) :
    Pre P.Fr P.i₀ P.c ⟨k, 0, 10 ^ 6 * (card Q * (sz false + nw false * card Wn + nR + (k + 1) * T) +
        Wb * (sz true + nw true * card Wn + nR + card X) + (k + 1) * T ^ 2) + 2 * x * T ^ 4, x * T ^ 2,
        card Q * (nR + nw false * card Wn + 3 * T) + Wb * (nR + card X + nw true * card Wn + 3 * T)⟩
      (allW (T := T) (J := Q) f) (both (PrX (J := Q ⊕ Fin Wb) (Kt := Fin T ⊕ Fin T) (Kv := Fin nR ⊕ X))
        (allW (J := Q × Fin (nw false) ⊕ Fin Wb × Fin (nw true)) E)) := by
  obtain ⟨R₀, n₀, s₀, v₀⟩ := h false
  obtain ⟨R₁, n₁, s₁, v₁⟩ := h true
  obtain ⟨e⟩ : Nonempty (R ↪ Fin nR) := Function.Embedding.nonempty_of_card_le (by simpa using hR)
  have hQ := Nat.mul_le_mul_left (card Q) hR
  have hB := Nat.mul_le_mul_left Wb hR
  have cb : card (Bits T × Fin Wb) = Wb * 2 ^ T := by simp [mul_comm]
  have hW : Wb ≤ 2 ^ T := by
    have : 0 < T ^ 5 := Nat.pow_pos (by omega)
    nlinarith [Nat.zero_le (card Q * T ^ 5)]
  refine ⟨Aux Q (Fin Wb) R X (Fin T ⊕ Fin T) (Fin (nw false)) (Fin (nw true)) Wn, inferInstance,
    full (code finSumFinEquiv) lab P.σ σ₁ R₀ R₁, out e, ?_,
    (full_coverNet_size hV.1 finSumFinEquiv n₀ n₁ hT rfl (hQ.trans h5) (by simpa using h3) h4).mono ?_ le_rfl fun _ _ => rfl,
    fun z => ⟨by simpa using (isSignOrZero_full s₀ s₁ z).nrm_le, (isSignOrZero_full s₀ s₁ z).ep⟩, literal_out e, fun h => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_left (card Q) (by omega : 2 ≤ T), Nat.mul_le_mul_left Wb (by omega : 2 ≤ T)]
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have a1 : 2 * k * (T + 1) ^ 2 ≤ 10 * ((k + 1) * T ^ 2) := by
      have : (T + 1) ^ 2 ≤ 4 * T ^ 2 := by nlinarith
      nlinarith [Nat.mul_le_mul_left k this]
    have a2 : card Q * ((k + 1) * (T + 1 + 1)) ≤ card Q * (2 * ((k + 1) * T)) :=
      Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_left (k + 1) (by omega : 2 ≤ T)])
    generalize (k + 1) * (T + 1 + 1) = a, (k + 1) * T = b, (k + 1) * T ^ 2 = c, 2 * k * (T + 1) ^ 2 = d,
      nw false * card Wn = u, nw true * card Wn = v at *
    simp only [mul_add, mul_left_comm (card Q), mul_left_comm Wb, mul_assoc 2] at *
    omega
  · refine (hV.rw (h := h) (c := P.c) (m := 0) (Y := Unit) (Q := Bits T × Q) (by simpa [mul_comm] using h1)
      (fun (_ : Bits T → Q × X → F) (_ _ : Unit) _ => 1) (fun z _ _ _ q i => z q.1 (q.2, i))
      (fun _ _ _ _ => IsSignOrZero.one.ep) (by simp) le_rfl).congr (fun z _ _ => ?_) fun z _ _ => ?_
    · simp [allW, Fintype.prod_prod_type]
    · rw [full_sum hV.1 (cb ▸ h2) (code_inj _ ?_) e h0 (fun κ a => v₀ κ (.inr a)) fun κ => v₁ κ (.inl rfl)]
      · simp
      · rw [cb, pow_add]
        exact Nat.mul_le_mul_right _ hW

end
end AbcFoundations.Diagonal
