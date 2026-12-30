module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.InnerSplitting.LookupDigits

@[expose] public section

namespace AbcFoundations.Diagonal.Look
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
noncomputable section

def sgn (a b : F) : SignType := if a = 1 then (if b = 1 then -1 else 1) else 0
def code (s : SignType) : Fin 2 → F := ![if s = 0 then 0 else 1, if s = -1 then 1 else 0]

lemma sgn_code (s : SignType) : sgn (code s 0) (code s 1) = s := by cases s <;> simp [sgn, code]

section roles
variable {J Tg Q N : Type}

structure Roles (role : Q × N → J ⊕ Tg) : Prop where
  win : ∀ j, ∃ p, role p = .inl j
  tab : ∀ q t, ∃ n, role (q, n) = .inr t

lemma exists_roles [Fintype J] [Fintype Tg] [Fintype Q] [Fintype N] [Nonempty Tg] {n : ℕ}
    (h1 : card J ≤ card Q * n) (h2 : card Tg + n ≤ card N) : ∃ role : Q × N → J ⊕ Tg, Roles role := by
  obtain ⟨e⟩ : Nonempty (J ↪ Q × Fin n) := Function.Embedding.nonempty_of_card_le (by simpa using h1)
  obtain ⟨f⟩ : Nonempty (Tg ⊕ Fin n ↪ N) := Function.Embedding.nonempty_of_card_le (by simpa using h2)
  obtain ⟨t₀⟩ := ‹Nonempty Tg›
  let slot : Q × Fin n → J ⊕ Tg := Function.extend e .inl fun _ => .inr t₀
  let item (q : Q) : N → J ⊕ Tg := Function.extend f (Sum.elim .inr fun a => slot (q, a)) fun _ => .inr t₀
  refine ⟨fun p => item p.1 p.2, fun j => ⟨((e j).1, f (.inr (e j).2)), ?_⟩, fun q t => ⟨f (.inl t), ?_⟩⟩
  · simp only [item, f.injective.extend_apply, Sum.elim_inr, slot, Prod.mk.eta, e.injective.extend_apply]
  · simp only [item, f.injective.extend_apply, Sum.elim_inl]

variable {Kt Kv : Type} {role : Q × N → J ⊕ (Kt → F)}

def item (role : Q × N → J ⊕ (Kt → F)) (tb : (Kt → F) → Kv → F) (tag : J → Kt → F) (val : J → Kv → F)
    (p : Q × N × (Kt ⊕ Kv)) : F :=
  (role (p.1, p.2.1)).elim (fun j => Sum.elim (tag j) (val j) p.2.2) fun t => Sum.elim t (tb t) p.2.2

lemma consistent_items_iff_table_values [Fintype J] [Fintype Q] (h : Roles role) (tb : (Kt → F) → Kv → F) (tag : J → Kt → F)
    (val : J → Kv → F) : ∏ q, Cons (fun p => item role tb tag val (q, p)) = ∏ j, ind (val j = tb (tag j)) := by
  simp only [Cons, prod_ind]
  refine ind_congr ⟨fun H j => ?_, fun H q a b e k => ?_⟩
  · obtain ⟨⟨q, a⟩, ha⟩ := h.win j
    obtain ⟨b, hb⟩ := h.tab q (tag j)
    funext k
    simpa [item, ha, hb] using H q a b (fun k => by simp [item, ha, hb]) k
  · have key : ∀ a, item role tb tag val (q, a, .inr k) = tb (fun k => item role tb tag val (q, a, .inl k)) k := by
      intro a
      simp only [item]
      cases role (q, a) <;> simp [H]
    rw [key, key, funext e]

lemma literal_lookup_item {ι : Type} [Nonempty ι] (tb : (Kt → F) → Kv → F) {tag : (ι → F) → J → Kt → F}
    {val : (ι → F) → J → Kv → F} (h1 : ∀ j k, Lit (tag · j k)) (h2 : ∀ j k, Lit (val · j k)) (p : Q × N × (Kt ⊕ Kv)) :
    Lit fun x => item role tb (tag x) (val x) p := by
  obtain ⟨q, n, k⟩ := p
  simp only [item]
  cases role (q, n) with
  | inl j => cases k with
    | inl k => exact h1 j k
    | inr k => exact h2 j k
  | inr t => exact Lit.const _
end roles

section net
variable {J Wn Kt : Type} [Fintype J] {i d : ℕ}

abbrev New (J : Type) (i d : ℕ) := Unit ⊕ J × (Fld i d ⊕ Fin 2)

def windowWeight (u : Fld i d ⊕ Fin 2 → F) : WeightRing := fw (fun a => u (.inl a)) * (sgn (u (.inr 0)) (u (.inr 1)) : WeightRing)

def net (y : (J × Wn) ⊕ New J i d → F) : WeightRing :=
  ind (y (.inr (.inl ())) = 0) * ∏ j, windowWeight fun a => y (.inr (.inr (j, a)))

lemma isPlainNet_net [V : Val] (hV : ∀ j ≤ i, V.Has j (bin d)) :
    IsPlainNet (1 + card J * ((i + 1) * 1 + 1)) (net (J := J) (Wn := Wn) (i := i) (d := d)) := by
  have hv : ∀ a : (J × Wn) ⊕ New J i d, Lit fun y : (J × Wn) ⊕ New J i d → F => y a := Lit.var
  refine (IsPlainNet.one (hv (.inr (.inl ()))) (hv (.inr (.inl ()))) (hv (.inr (.inl ()))) fun a _ _ => a = 0).mul
    (isPlainNet_prod fun j => IsPlainNet.mul ?_ ?_)
  · exact isPlainNet_mono (isPlainNet_prod fun l : Fin (i + 1) => IsPlainNet.tab (hV l (Nat.lt_succ_iff.1 l.2))
      fun t => hv (.inr (.inr (j, .inl (l, t))))) (by simp)
  · exact IsPlainNet.val (hv (.inr (.inr (j, .inr 0)))) (hv (.inr (.inr (j, .inr 1)))) (hv (.inr (.inl ())))
      fun a b _ => (sgn a b : WeightRing)

lemma nrm_wgt_le_two_pow {D : ℕ} (hD : 2 ^ d ≤ D) (u : Fld i d ⊕ Fin 2 → F) : nrm D (windowWeight u) ≤ 2 ^ (i + 1) :=
  calc _ ≤ _ := nrm_mul_le
    _ ≤ (2 : ℝ) ^ (i + 1) * 1 := mul_le_mul (nrm_fw_le hD _) (IsSignOrZero.coe _).nrm_le (nrm_nonneg _ _) (by positivity)
    _ = _ := mul_one _

lemma nrm_net {D : ℕ} (hD : 2 ^ d ≤ D) (y : (J × Wn) ⊕ New J i d → F) :
    nrm D (net y) ≤ 2 ^ (card J * (i + 1)) :=
  calc _ ≤ _ := nrm_mul_le
    _ ≤ 1 * ∏ _j : J, (2 : ℝ) ^ (i + 1) := mul_le_mul (nrm_ind_le _) ((nrm_prod_le _ _).trans
        (prod_le_prod₀ (fun _ _ => nrm_nonneg _ _) fun _ _ => nrm_wgt_le_two_pow hD _)) (nrm_nonneg _ _) zero_le_one
    _ = _ := by rw [one_mul, prod_const, card_univ, ← pow_mul, mul_comm]

lemma epochs_lookup_net (y : (J × Wn) ⊕ New J i d → F) : VariablesInRange 0 (i + 1) (net y) :=
  (IsSignOrZero.ind _).ep.mul (VariablesInRange.prod fun _ _ => (epochs_fw _).mul (IsSignOrZero.coe _).ep)

def tag (e : Wn ⊕ Fld i d ↪ Kt) (y : (J × Wn) ⊕ New J i d → F) (j : J) : Kt → F :=
  Function.extend e (Sum.elim (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) 0

def table (e : Wn ⊕ Fld i d ↪ Kt) (β : (Wn → F) → (Fld i d → F) → SignType) (t : Kt → F) : Fin 2 → F :=
  code (β (fun k => t (e (.inl k))) fun a => t (e (.inr a)))

omit [Fintype J] in
lemma literal_tag (e : Wn ⊕ Fld i d ↪ Kt) (j : J) (k : Kt) : Lit (tag e · j k) := by
  by_cases h : ∃ a, e a = k
  · obtain ⟨a, rfl⟩ := h
    simp only [tag, e.injective.extend_apply]
    cases a <;> exact Lit.var _
  · simp only [tag, Function.extend_apply' _ _ _ h]
    exact Lit.const _

omit [Fintype J] in
lemma table_tag (e : Wn ⊕ Fld i d ↪ Kt) (β : (Wn → F) → (Fld i d → F) → SignType)
    (y : (J × Wn) ⊕ New J i d → F) (j : J) :
    table e β (tag e y j) = code (β (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) := by
  simp only [table, tag, e.injective.extend_apply, Sum.elim_inl, Sum.elim_inr]

lemma sum_wgt_eq_sum_fw_mul (β : (Fld i d → F) → SignType) :
    ∑ u : Fld i d ⊕ Fin 2 → F, windowWeight u * ind ((fun k => u (.inr k)) = code (β fun a => u (.inl a))) =
      ∑ φ, fw φ * (β φ : WeightRing) := by
  rw [sum_sum_pi]
  refine sum_congr rfl fun φ _ => ?_
  simp only [windowWeight, Sum.elim_inl, Sum.elim_inr, mul_comm _ (ind _)]
  rw [sum_ind' (code (β φ)) fun v => fw φ * (sgn (v 0) (v 1) : WeightRing), sgn_code]

variable {Q N : Type} [Fintype Q] {role : Q × N → J ⊕ (Kt → F)}

def items (role : Q × N → J ⊕ (Kt → F)) (e : Wn ⊕ Fld i d ↪ Kt) (β : (Wn → F) → (Fld i d → F) → SignType)
    (y : (J × Wn) ⊕ New J i d → F) : Q × N × (Kt ⊕ Fin 2) → F :=
  item role (table e β) (tag e y) fun j k => y (.inr (.inr (j, .inr k)))

lemma sum_net (h : Roles role) (e : Wn ⊕ Fld i d ↪ Kt) (β : (Wn → F) → (Fld i d → F) → SignType) (x : J × Wn → F) :
    ∑ u : New J i d → F, net (Sum.elim x u) * ∏ q, Cons (fun p => items role e β (Sum.elim x u) (q, p)) =
      ∏ j, ∑ φ, fw φ * (β (fun k => x (j, k)) φ : WeightRing) := by
  simp only [items, consistent_items_iff_table_values h, table_tag, net, Sum.elim_inl, Sum.elim_inr, mul_assoc, ← prod_mul_distrib,
    ← sum_wgt_eq_sum_fw_mul]
  rw [sum_sum_pi, ← sum_pi_prod, ← sum_curry]
  simp only [Sum.elim_inl, Sum.elim_inr, ← mul_sum, ← sum_mul]
  rw [sum_ind_uniq (Q := fun a : Unit → F => a () = 0) (p := True) (fun _ _ => trivial)
    fun _ => ⟨0, rfl, fun a ha => funext fun _ => ha⟩, ind_true, one_mul]
end net

lemma nrm_copies {T D n : ℕ} {f : Bits T → WeightRing} (h : ∀ g, nrm D (f g) ≤ 2 ^ n) : nrm D (∏ g, f g) ≤ 2 ^ (n * 2 ^ T) :=
  calc _ ≤ _ := nrm_prod_le _ _
    _ ≤ ∏ _g : Bits T, (2 : ℝ) ^ n := prod_le_prod₀ (fun _ _ => nrm_nonneg _ _) fun g _ => h g
    _ = _ := by simp [← pow_mul]

lemma room {k n W : ℕ} (hk : 3 ≤ k) (h : 2 * n ≤ W * 2 ^ (2 * k)) :
    n ≤ W * 2 ^ (2 * k - 1) ∧ 2 ^ (k - 2) + 2 ^ (2 * k - 1) ≤ 2 ^ (2 * k) := by
  have e : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by rw [← pow_succ']; congr 1; omega
  have l : 2 ^ (k - 2) ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right two_pos (by omega)
  rw [e, mul_left_comm] at h
  omega

theorem pre [V : Val] {Fr : Frame} {T i c h D₁ m d k W : ℕ} {J Wn : Type} [Fintype J] [Fintype Wn]
    {E : (Wn → F) → WeightRing} (hE : ∀ x, nrm D₁ (E x) ≤ 2 ^ m ∧ VariablesInRange 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d)
    (h2 : 2 ^ d ≤ Fr.D) (hV : ∀ j ≤ i, V.Has j (bin d)) (h3 : card Wn + (i + 1) * (d + 1) + 3 ≤ k)
    (h4 : 2 * card J ≤ W * 2 ^ (2 * k)) (hF : Fr.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + Fr.s ≤ h) :
    Pre Fr i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (allW (T := T) (J := J) E)
      (ConsistencyBatchIndicator (Q := Fin W) (J := Fin (2 ^ (2 * k))) (Kt := Fin (k - 2)) (Kv := Fin 2)) := by
  choose β hβ using fun x => exists_signs h0 (hE x).1 (hE x).2 h1
  obtain ⟨e⟩ : Nonempty (Wn ⊕ Fld i d ↪ Fin (k - 2)) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨r1, r2⟩ := room (k := k) (by omega) h4
  obtain ⟨role, hr⟩ := exists_roles (J := J) (Tg := Fin (k - 2) → F) (Q := Fin W) (N := Fin (2 ^ (2 * k)))
    (n := 2 ^ (2 * k - 1)) (by simpa using r1) (by simpa using r2)
  have hik : i + 2 ≤ k := by nlinarith [Nat.zero_le (i * d), Nat.zero_le (card Wn)]
  have hA : card (New J i d) ≤ card J * k + 1 := by
    have : card J * ((i + 1) * (d + 1) + 2) ≤ card J * k := Nat.mul_le_mul_left _ (by omega)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    omega
  have hn : ∀ x : Bits T → (J × Wn) ⊕ New J i d → F, nrm Fr.D (∏ g, net (x g)) ≤ 2 ^ (card J * k * 2 ^ T) :=
    fun x => nrm_copies fun g => (nrm_net h2 _).trans
      (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ (by omega)))
  have he : ∀ x : Bits T → (J × Wn) ⊕ New J i d → F, VariablesInRange 0 (i + 1) (∏ g, net (x g)) :=
    fun x => VariablesInRange.prod fun g _ => epochs_lookup_net _
  have hs : ∀ x : Bits T → Fin W × Fin (2 ^ (2 * k)) × (Fin (k - 2) ⊕ Fin 2) → F, IsSignOrZero (ConsistencyBatchIndicator x) :=
    fun x => IsSignOrZero.prod fun g => IsSignOrZero.prod fun q => IsSignOrZero.ind _
  refine ⟨New J i d, inferInstance, fun x => ∏ g, net (x g), items role e β, hA, ?_, fun x => ⟨hn x, he x⟩,
    literal_lookup_item _ (literal_tag e) fun j t => Lit.var _, fun h' => ?_⟩
  · refine (HasAdviceCoverNet.loc (isPlainNet_net hV)).mono ?_ le_rfl fun _ _ => rfl
    have : card J * ((i + 1) * 1 + 1) ≤ card J * k := Nat.mul_le_mul_left _ (by omega)
    show _ ≤ 10 * (card J * k + 1)
    omega
  refine RewritesAtCenter.digit_step_eval_truncate (m := 2 * (card J * k + 1) * 2 ^ T) hF (fun z _ _ => ?_)
    (fun z _ _ => VariablesInRange.sum fun u _ => (he _).mul (hs _).ep) (fun z _ _ => ?_) hc
  · simp only [ConsistencyBatchIndicator, ← prod_mul_distrib]
    rw [sum_pi_prod fun g u => net (Sum.elim (z g) u) * ∏ q, Cons fun p => items role e β (Sum.elim (z g) u) (q, p)]
    simp only [sum_net hr]
    exact EvaluatesAtHalf.prod fun g _ => EvaluatesAtHalf.prod fun j _ => hβ _
  · have hu : (card (Bits T → New J i d → F) : ℝ) ≤ 2 ^ ((card J * k + 1) * 2 ^ T) := by
      have : card (Bits T → New J i d → F) = 2 ^ (card (New J i d) * 2 ^ T) := by
        simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_mul]
      rw [this]
      exact_mod_cast Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ hA)
    calc _ ≤ _ := nrm_sum_le _ _
      _ ≤ ∑ _u : Bits T → New J i d → F, (2 : ℝ) ^ (card J * k * 2 ^ T) * 1 := sum_le_sum fun u _ =>
          nrm_mul_le.trans (mul_le_mul (hn _) (hs _).nrm_le (nrm_nonneg _ _) (by positivity))
      _ ≤ 2 ^ ((card J * k + 1) * 2 ^ T) * 2 ^ (card J * k * 2 ^ T) := by
          rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
          gcongr
      _ ≤ _ := by
          rw [← pow_add, ← add_mul]
          exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ (by omega))

end
end AbcFoundations.Diagonal.Look
