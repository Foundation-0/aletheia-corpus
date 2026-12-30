module

public import AbcConjecture.Foundations.DiagonalArgument.Nets.Arithmetic
public import AbcConjecture.Foundations.DiagonalArgument.WeightAlgebraDigits
import AbcConjecture.Foundations.DiagonalArgument.Nets.Size.ButterflySum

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
variable [V : Val]
variable {ι κ I : Type} {s s' α α' T D lo hi x : ℕ}

lemma Fac.nrm_le (f : Fac) (hV : V.IsBoundedValues D lo hi) (v) : nrm D (f.ev v) ≤ 2 := by
  rcases f with f | c
  · exact (IsSignOrZero.coe _).nrm_le.trans one_le_two
  · simp only [Fac.ev, Sum.elim_inr]
    split_ifs
    exacts [nrm_mono ((hV _).2.2 _), by simp]
lemma Fac.ep (f : Fac) (hV : V.IsBoundedValues D lo hi) (v) : VariablesInRange lo hi (f.ev v) := by
  rcases f with f | c
  · exact (IsSignOrZero.coe _).ep
  · simp only [Fac.ev, Sum.elim_inr]
    split_ifs
    exacts [epochs_mono _ (hV _).1 (hV _).2.1, IsSignOrZero.one.ep]

lemma IsPlainNet.nrm_le {Φ : (ι → F) → WeightRing} (h : IsPlainNet s Φ) (hV : V.IsBoundedValues D lo hi) (x) : nrm D (Φ x) ≤ 2 ^ (2 * s) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  have term : ∀ a : A → F, nrm D (∏ c, (rel c).ev fun t => Sum.elim x a (arg c t)) ≤ 2 ^ s := fun a =>
    calc _ ≤ _ := nrm_prod_le ..
      _ ≤ ∏ _c : C, (2 : ℝ) := prod_le_prod₀ (fun _ _ => nrm_nonneg ..) fun c _ => (rel c).nrm_le hV _
      _ ≤ 2 ^ s := by rw [prod_const, card_univ]; exact pow_le_pow_right₀ one_le_two h2
  rw [h3]
  calc _ ≤ _ := nrm_sum_le ..
    _ ≤ ∑ _a : A → F, (2 : ℝ) ^ s := sum_le_sum fun a _ => term a
    _ = 2 ^ card A * 2 ^ s := by simp
    _ ≤ 2 ^ s * 2 ^ s := by gcongr; exact one_le_two
    _ = _ := by rw [← pow_add, two_mul]
lemma IsPlainNet.ep {Φ : (ι → F) → WeightRing} (h : IsPlainNet s Φ) (hV : V.IsBoundedValues D lo hi) (x) : VariablesInRange lo hi (Φ x) := by
  obtain ⟨A, C, _, _, arg, rel, -, -, h3⟩ := h
  rw [h3]
  exact VariablesInRange.sum fun a _ => VariablesInRange.prod fun c _ => (rel c).ep hV _
omit V in
lemma Val.nil_isBoundedValues : Val.nil.IsBoundedValues D lo hi := fun t => t.elim

lemma plainNet_nv_eq_wt [Nonempty ι] {J : Type} [Fintype J] {w : ℕ} {a : (ι → F) → J → F} {o : (ι → F) → Fin w → F}
    (ha : ∀ j, Lit (a · j)) (ho : ∀ i, Lit (o · i)) :
    IsPlainNet (1000 * (card J + w + 1)) fun x => ind (nv (o x) = wt (a x)) :=
  isPlainNet_mono (Size.count ha ho) (by omega)
lemma plainNet_adder_tree_sum [Nonempty ι] {J : Type} [Fintype J] {v w : ℕ} {a : (ι → F) → J → Fin v → F}
    {o : (ι → F) → Fin w → F} (ha : ∀ j i, Lit (a · j i)) (ho : ∀ i, Lit (o · i)) :
    IsPlainNet (1000 * (card J * (v + 1) + w + 1)) fun x => ind (nv (o x) = ∑ j, nv (a x j)) :=
  isPlainNet_mono (Size.sum_tree ha ho) (by omega)
lemma budget_coverNet_sum_wt_le {J : Type} [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, Lit (a · j)) (σ : ℕ)
    (hJ : card J ≤ 2 ^ T) : HasCoverNet (10 ^ 5 * (card J + (T + 1) ^ 2)) fun x : Bits T → ι → F =>
      ind (∑ g, wt (a (x g)) ≤ σ) := rc.mono (Size.budget_coverNet_indicator_sum_weight_le ha σ hJ) (by omega)
lemma plainNet_thermometer_code [Nonempty ι] {n w : ℕ} {a : (ι → F) → Fin w → F} {o : (ι → F) → Fin n → F} (ha : ∀ i, Lit (a · i))
    (ho : ∀ i, Lit (o · i)) : IsPlainNet (1000 * (n + w + 1)) fun x => ind (∀ j, o x j = ind (j.1 < nv (a x))) :=
  isPlainNet_mono (Size.thermometerCode_net ha ho) (by omega)

namespace HasAdviceCoverNet
variable {Φ Ψ : I → (Bits T → ι → F) → WeightRing}
lemma of {Θ : (Bits T → ι → F) → WeightRing} (h : HasCoverNet s Θ) : HasAdviceCoverNet s 0 fun _ : I => Θ :=
  ⟨Empty, inferInstance, _, 0, by simp, rc.comp (f := fun x i => x (.inr i)) h fun _ => .var _, fun _ _ => rfl⟩
lemma loc {f : (ι → F) → WeightRing} (h : IsPlainNet s f) : HasAdviceCoverNet s 0 fun (_ : I) (x : Bits T → ι → F) => ∏ g, f (x g) := of (rc.loc h)
lemma mono (h : HasAdviceCoverNet s α Φ) (a : s ≤ s') (b : α ≤ α') (e : ∀ i x, Φ i x = Ψ i x) : HasAdviceCoverNet s' α' Ψ :=
  let ⟨D, i, Θ, d, p, q, r⟩ := h
  ⟨D, i, Θ, d, p.trans b, rc.mono q a, fun i x => (r i x).trans (e i x)⟩
lemma fam {I' : Type} (h : HasAdviceCoverNet s α Φ) (r : I' → I) : HasAdviceCoverNet s α fun i => Φ (r i) :=
  let ⟨D, i, Θ, d, p, q, e⟩ := h
  ⟨D, i, Θ, fun i => d (r i), p, q, fun i => e (r i)⟩
lemma comp (h : HasAdviceCoverNet s α Φ) (f : (κ → F) → ι → F) (hf : ∀ i, Lit (f · i)) :
    HasAdviceCoverNet s α fun i x => Φ i fun g => f (x g) :=
  let ⟨D, i, _, d, p, q, r⟩ := h
  ⟨D, i, _, d, p, rc.comp (f := fun x => Sum.elim (fun i => x (.inl i)) (f fun i => x (.inr i))) q
    (by rintro (i | i); exacts [.var _, (hf i).ren _]), fun _ _ => by exact r _ _⟩
lemma adviceCoverNet_rename (h : HasAdviceCoverNet s α Φ) (r : ι → κ) : HasAdviceCoverNet s α fun i x => Φ i fun g j => x g (r j) := h.comp _ fun _ => .var _
lemma mul (h : HasAdviceCoverNet s α Φ) (h' : HasAdviceCoverNet s' α' Ψ) : HasAdviceCoverNet (s + s') (α + α') fun i x => Φ i x * Ψ i x :=
  let ⟨D, _, _, d, p, q, r⟩ := h
  let ⟨D', _, _, d', p', q', r'⟩ := h'
  ⟨D ⊕ D', inferInstance, _, fun i g => Sum.elim (d i g) (d' i g), by simp; omega, rc.mul
    (rc.comp (f := fun x => Sum.elim (fun i => x (.inl (.inl i))) fun i => x (.inr i)) q
      (by rintro (_ | _) <;> exact .var _))
    (rc.comp (f := fun x => Sum.elim (fun i => x (.inl (.inr i))) fun i => x (.inr i)) q'
      (by rintro (_ | _) <;> exact .var _)),
    fun i x => by exact congrArg₂ (· * ·) (r i x) (r' i x)⟩
lemma prod {J : Type} [Fintype J] {Φ : J → I → (Bits T → ι → F) → WeightRing} (h : ∀ j, HasAdviceCoverNet s α (Φ j)) :
    HasAdviceCoverNet (card J * s) (card J * α) fun i x => ∏ j, Φ j i x := by
  have key : ∀ S : Finset J, HasAdviceCoverNet (#S * s) (#S * α) fun i x => ∏ j ∈ S, Φ j i x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact (loc (s := 0) plainNet_one).mono (by simp) (by simp) fun _ _ => by simp
    | insert j S hj ih =>
      exact ((h j).mul ih).mono (by rw [card_insert_of_notMem hj]; linarith)
        (by rw [card_insert_of_notMem hj]; linarith) fun _ _ => by rw [prod_insert hj]
  exact key univ
lemma sum [Fintype κ] {Φ : I → (Bits T → ι ⊕ κ → F) → WeightRing} (h : HasAdviceCoverNet s α Φ) :
    HasAdviceCoverNet (card κ + s) α fun i x => ∑ b : Bits T → κ → F, Φ i fun g => Sum.elim (x g) (b g) :=
  let ⟨D, i, _, d, p, q, r⟩ := h
  ⟨D, i, _, d, p, rc.sum (rc.comp (f := fun x => Sum.elim (fun i => x (.inl (.inl i))) (Sum.elim
    (fun i => x (.inl (.inr i))) fun i => x (.inr i))) q (by rintro (_ | _ | _) <;> exact .var _)),
    fun _ _ => sum_congr rfl fun _ _ => by exact r _ _⟩
lemma pin [Fintype κ] {Φ : I → (Bits T → ι ⊕ κ → F) → WeightRing} (h : HasAdviceCoverNet s α Φ) (c : I → Bits T → κ → F) :
    HasAdviceCoverNet s (α + card κ) fun i x => Φ i fun g => Sum.elim (x g) (c i g) :=
  let ⟨D, _, _, d, p, q, r⟩ := h
  ⟨D ⊕ κ, inferInstance, _, fun i g => Sum.elim (d i g) (c i g), by simpa,
    rc.comp (f := fun x => Sum.elim (fun i => x (.inl (.inl i)))
      (Sum.elim (fun i => x (.inr i)) fun i => x (.inl (.inr i)))) q (by rintro (_ | _ | _) <;> exact .var _),
    fun _ _ => by exact r _ _⟩
omit V in
lemma lift' {V V' : Val} (h : V.ValuesSubset V') (H : @HasAdviceCoverNet V _ _ _ s α Φ) : @HasAdviceCoverNet V' _ _ _ s α Φ :=
  let ⟨D, i, Θ, d, p, q, r⟩ := H
  ⟨D, i, Θ, d, p, @HasCoverNet.lift' V _ _ _ V V' h Θ q, r⟩
lemma plain [Fintype κ] (T0 : 10 ^ 8 ≤ T) {f : I → (Bits T × κ → F) → WeightRing} (h : ∀ i, IsTableFreeNet (x * 2 ^ T) (f i))
    (h1 : card κ < x) (h2 : x ≤ 2 ^ T) :
    HasAdviceCoverNet (x * T ^ 4) (x * T ^ 2) fun i (y : Bits T → κ → F) => f i fun p => y p.1 p.2 := by
  obtain ⟨D, i, Θ, a, b, c⟩ := univ_rc κ T x (T + 2)
    (by have := @Nat.lt_two_pow_self T; rw [pow_add]; omega) (by omega)
  choose d hd using fun i => c (f i) (h i)
  refine ⟨D, i, Θ, d, a.trans ?_, rc.mono b ?_, hd⟩
  · calc _ ≤ 100 * (2 * x) * (3 * T) := by gcongr <;> omega
      _ ≤ _ := by linarith [Nat.zero_le (x * T), Nat.mul_le_mul_left (x * T) T0]
  · calc _ ≤ 10 ^ 6 * (2 * x) * (3 * T) ^ 3 := by gcongr <;> omega
      _ ≤ _ := by linarith [Nat.zero_le (x * T ^ 3), Nat.mul_le_mul_left (x * T ^ 3) T0]
lemma fn [Fintype κ] (T0 : 10 ^ 8 ≤ T) {μ : Type} [Fintype μ] {Φ : I → (Bits T → ι ⊕ κ → F) → WeightRing} (H : HasAdviceCoverNet s α Φ)
    (r : μ → ι) (G : I → (Bits T × μ → F) → Bits T × κ → F) (h : ∀ i, Fn (x * 2 ^ T) (G i))
    (h1 : card μ + card κ < x) (h2 : x ≤ 2 ^ T) : HasAdviceCoverNet (x + (x * T ^ 4 + s)) (x * T ^ 2 + α)
      fun i y => Φ i fun g => Sum.elim (y g) fun k => G i (fun p => y p.1 (r p.2)) (g, k) :=
  (((plain T0 (fun i => @plainNet_rename Val.nil _ _ _ _ (h i) (Equiv.prodSumDistrib _ μ κ).symm) (by simpa) h2).adviceCoverNet_rename
    (Sum.map r id)).mul H).sum.mono (by omega) le_rfl fun i y =>
    (sum_congr rfl fun b _ => congrArg (· * _) (ind_congr (by simp [funext_iff]))).trans
      (sum_ind' (fun g k => G i (fun p => y p.1 (r p.2)) (g, k)) _)
end HasAdviceCoverNet

end
end AbcFoundations.Diagonal
