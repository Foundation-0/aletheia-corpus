module

public import AbcConjecture.Foundations.DiagonalArgument.Nets.Size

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
variable {ι : Type} {s b T : ℕ}

def lookSize (s b : ℕ) : ℕ := 24000 * (s + 2 ^ b) * (b + 1) ^ 3

lemma exists_groups (J : Type) [Fintype J] {m : ℕ} (hm : 0 < m) :
    ∃ (n : ℕ) (grp : J → Fin n), n * m ≤ card J + m ∧ ∀ i, card {j // grp j = i} ≤ m := by
  have hn : card J ≤ (card J / m + 1) * m := by
    rw [mul_comm]; exact (Nat.lt_mul_div_succ _ hm).le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := Fin (card J / m + 1) × Fin m) (by simpa)
  refine ⟨_, fun j => (e j).1, ?_, fun i => ?_⟩
  · have := Nat.div_mul_le_self (card J) m
    rw [add_mul, one_mul]; omega
  · have inj : Function.Injective fun j : {j // (e j).1 = i} => (e j.1).2 := fun j j' h =>
      Subtype.ext (e.injective (Prod.ext (j.2.trans j'.2.symm) h))
    simpa using Fintype.card_le_of_injective _ inj

lemma plainNet_grouped_table_lookup [Val] [Nonempty ι] {J K1 K2 : Type} [Fintype J] [Fintype K1] [Fintype K2] (hJ : card J ≤ s)
    (h1 : card K1 = b) (h2 : card K2 = b + 2) {a : (ι → F) → J → K1 → F} {o : (ι → F) → J → K2 → F}
    (G : (K1 → F) → K2 → F) (ha : ∀ j k, Lit (a · j k)) (ho : ∀ j k, Lit (o · j k)) :
    IsPlainNet (lookSize s b) fun x => ind (∀ j, o x j = G (a x j)) := by
  obtain ⟨n, grp, hn, hg⟩ := exists_groups J (m := 2 ^ b) (by positivity)
  have one : ∀ i : Fin n, IsPlainNet (24000 * 2 ^ b * (b + 1) ^ 3) fun x =>
      ind (∀ j : {j // grp j = i}, o x j.1 = G (a x j.1)) := fun i => by
    have hi := hg i
    refine isPlainNet_mono (plainNet_table_lookup (J := {j // grp j = i}) (σ := b + 1) (g := fun _ => G)
      (a := fun x j => a x j.1) (o := fun x j => o x j.1)
      (by rw [h1, pow_succ]; omega) (fun j => ha j.1) (fun j => ho j.1) fun _ _ => Lit.const _) ?_
    rw [h1, h2]
    calc _ ≤ 1000 * (2 * 2 ^ b) * (3 * (b + 1)) * (2 * (b + 1)) ^ 2 := by gcongr <;> omega
      _ = _ := by ring
  refine (isPlainNet_forall one).mono ?_ fun x => ind_congr ⟨fun H j => H _ ⟨j, rfl⟩, fun H _ j => H j.1⟩
  rw [Fintype.card_fin, lookSize]
  calc _ = 24000 * (n * 2 ^ b) * (b + 1) ^ 3 := by ring
    _ ≤ _ := by gcongr; omega

structure Val.Reads (W V : Val) {K : Type} (dec : (K → F) → SignType × ℤ) (enc : SignType × ℤ → K → F) : Prop where
  has : ∀ t, W.Has (V.var t) dec
  decode_encode_value : ∀ t v, dec (enc (V.φ t v)) = V.φ t v

section
variable {V W : Val} {K N : Type} {dec : (K → F) → SignType × ℤ} {enc : SignType × ℤ → K → F}

def facTag (nm : V.Tb → N → F) (f : @Fac V) (v : @Ar V → F) : N ⊕ Fin V.a → F :=
  f.elim (fun _ => 0) fun c => Sum.elim (nm c.1) fun k => c.2.2 k (v (.inr k))

def codeTable [Nonempty V.Tb] (nm : V.Tb → N → F) (enc : SignType × ℤ → K → F) (tag : N ⊕ Fin V.a → F) : K → F :=
  enc (V.φ (Function.invFun nm fun k => tag (.inl k)) fun k => tag (.inr k))

def facRead (dec : (K → F) → SignType × ℤ) (f : @Fac V) (v : @Ar V → F) (o : K → F) : WeightRing :=
  f.elim (fun s => (s fun t => v (.inl t) : SignType)) fun c =>
    if c.2.1 (v (.inl 0)) = 1 then mono (V.var c.1) (dec o) else 1

lemma facRead_codeTable [Nonempty V.Tb] (h : W.Reads V dec enc) {nm : V.Tb → N → F} (hn : nm.Injective)
    (f : @Fac V) (v : @Ar V → F) : facRead dec f v (codeTable nm enc (facTag nm f v)) = @Fac.ev V f v := by
  rcases f with s | c
  · rfl
  · simp only [facRead, codeTable, facTag, Fac.ev, Sum.elim_inr, Sum.elim_inl, h.decode_encode_value]
    rw [Function.leftInverse_invFun hn c.1]

lemma literal_facTag [Nonempty ι] (nm : V.Tb → N → F) (f : @Fac V) (arg : @Ar V → ι) (k) :
    Lit fun x : ι → F => facTag nm f (fun t => x (arg t)) k := by
  rcases f with s | c
  · exact Lit.const _
  · rcases k with k | k
    exacts [Lit.const _, (Lit.var _).map (c.2.2 k)]

lemma plainNet_facRead (h : W.Reads V dec enc) (f : @Fac V) (arg : @Ar V → ι) (o : K → ι) :
    @IsPlainNet W ι 10 fun x => facRead dec f (fun t => x (arg t)) fun k => x (o k) := by
  have : Nonempty ι := ⟨arg (.inl 0)⟩
  rcases f with s | c
  · refine (IsPlainNet.val (Lit.var (arg (.inl 0))) (Lit.var (arg (.inl 1))) (Lit.var (arg (.inl 2)))
      fun p q r => (s ![p, q, r] : SignType)).mono (by omega) fun x => ?_
    simp only [facRead, Sum.elim_inl]
    congr 2; funext t; fin_cases t <;> rfl
  · exact ite_plainNet _ 1 _ _ ((Lit.var (arg (.inl 0))).map c.2.1) (IsPlainNet.tab (h.has c.1) fun k => Lit.var (o k))

lemma plainNet_prod_factors_of_reads [Fintype K] [Fintype N] [Nonempty V.Tb] (h : W.Reads V dec enc) {nm : V.Tb → N → F}
    (hn : nm.Injective) (h1 : card N + V.a = b) (h2 : card K = b + 2) {C : Type} [Fintype C] (hC : card C ≤ s)
    (arg : C → @Ar V → ι) (rel : C → @Fac V) :
    @IsPlainNet W ι (s * (b + 12) + lookSize s b) fun x => ∏ c, @Fac.ev V (rel c) fun t => x (arg c t) := by
  rcases isEmpty_or_nonempty C with _ | ⟨⟨c₀⟩⟩
  · exact plainNet_congr plainNet_one fun x => by simp
  have : Nonempty ι := ⟨arg c₀ (.inl 0)⟩
  have look := @plainNet_grouped_table_lookup (ι ⊕ C × K) s b W _ C (N ⊕ Fin V.a) K _ _ _ hC (by simpa using h1) h2
    (fun x c => facTag nm (rel c) fun t => x (.inl (arg c t))) (fun x c k => x (.inr (c, k))) (codeTable nm enc)
    (fun c => literal_facTag (ι := ι ⊕ C × K) nm (rel c) fun t => .inl (arg c t)) fun _ _ => Lit.var _
  have read := isPlainNet_prod fun c => plainNet_facRead (ι := ι ⊕ C × K) h (rel c) (fun t => .inl (arg c t)) fun k => .inr (c, k)
  refine (isPlainNet_sum (look.mul read)).mono ?_ fun x => ?_
  · rw [Fintype.card_prod, h2]
    calc _ = card C * (b + 12) + lookSize s b := by ring
      _ ≤ _ := by gcongr
  · simp only [Sum.elim_inl, Sum.elim_inr]
    let code : C × K → F := fun p => codeTable nm enc (facTag nm (rel p.1) fun t => x (arg p.1 t)) p.2
    have forced : ∀ u : C × K → F, (∀ c, (fun k => u (c, k)) =
        codeTable nm enc (facTag nm (rel c) fun t => x (arg c t))) ↔ u = code := fun u => by
      simp only [funext_iff, Prod.forall, code]
    simp only [forced]
    rw [sum_ind' code fun u => ∏ c, facRead dec (rel c) (fun t => x (arg c t)) fun k => u (c, k)]
    exact prod_congr rfl fun c _ => facRead_codeTable h hn _ _

lemma rc_compile [Fintype K] [Fintype N] [Nonempty V.Tb] (h : W.Reads V dec enc) {nm : V.Tb → N → F}
    (hn : nm.Injective) (h1 : card N + V.a = b) (h2 : card K = b + 2) {Θ : (Bits T → ι → F) → WeightRing}
    (H : @HasCoverNet V _ _ s Θ) : @HasCoverNet W _ _ (s * (b + 13) + lookSize s b) Θ := by
  obtain ⟨A, C, _, _, arg, rel, hA, hC, e⟩ := H
  refine rc_congr (rc_sum (rc_of (plainNet_prod_factors_of_reads h hn h1 h2 hC arg rel))) ?_ fun x => e x
  rw [show s * (b + 13) = s + s * (b + 12) by ring]; omega

lemma exists_injective_tableLabels [Nonempty V.Tb] (h : card V.Tb * 2 ^ V.a ≤ 2 ^ b) :
    V.a ≤ b ∧ ∃ nm : V.Tb → Fin (b - V.a) → F, nm.Injective := by
  have hp : 0 < card V.Tb := Fintype.card_pos
  have ha : V.a ≤ b := (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_left _ hp).trans h)
  have hc : card V.Tb ≤ 2 ^ (b - V.a) := by
    refine Nat.le_of_mul_le_mul_right (h.trans_eq ?_) (by positivity : 0 < 2 ^ V.a)
    rw [← pow_add, Nat.sub_add_cancel ha]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := V.Tb) (β := Fin (b - V.a) → F) (by simpa using hc)
  exact ⟨ha, e, e.injective⟩

theorem HasAdviceCoverNet.compile_of_reads [Fintype K] (h : W.Reads V dec enc) (h1 : card V.Tb * 2 ^ V.a ≤ 2 ^ b)
    (h2 : card K = b + 2) {α : ℕ} {I : Type} {Φ : I → (Bits T → ι → F) → WeightRing} (H : @HasAdviceCoverNet V _ _ _ s α Φ) :
    @HasAdviceCoverNet W _ _ _ (10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3) α Φ := by
  obtain ⟨D, _, Θ, d, hD, hΘ, e⟩ := H
  refine ⟨D, _, Θ, d, hD, ?_, e⟩
  have size : s * (b + 13) + lookSize s b ≤ 10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3 := by
    have hb : b + 1 ≤ (b + 1) ^ 3 := Nat.le_self_pow (by omega) _
    have : s * (b + 13) ≤ (s + 2 ^ b) * (13 * (b + 1) ^ 3) := Nat.mul_le_mul (by omega) (by omega)
    rw [lookSize]; nlinarith [Nat.zero_le ((s + 2 ^ b) * (b + 1) ^ 3)]
  rcases isEmpty_or_nonempty V.Tb with hE | _
  · refine rc_congr (HasCoverNet.lift' (V := V) (V' := W) (fun t => hE.elim t) hΘ) (le_trans ?_ size) fun _ => rfl
    nlinarith [Nat.zero_le (lookSize s b), Nat.zero_le (s * b)]
  · obtain ⟨ha, nm, hn⟩ := exists_injective_tableLabels h1
    exact rc_congr (rc_compile h hn (by simp; omega) h2 hΘ) size fun _ => rfl
end

def monoCode (b D : ℕ) (p : SignType × ℤ) : Fin (b + 2) → F :=
  Fin.cons (if p.1 = 0 then 0 else 1) (Fin.cons (if p.1 = 1 then 0 else 1) (vn b (p.2 + D).toNat))

lemma monoCode_read {D : ℕ} (hD : 2 * D < 2 ^ b) {p : SignType × ℤ} (hp : |p.2| ≤ D) :
    ((if monoCode b D p 0 = 0 then 0 else if monoCode b D p 1 = 0 then 1 else -1 : SignType),
      (nv (fun k : Fin b => monoCode b D p k.succ.succ) : ℤ) - D) = p := by
  obtain ⟨σ, h⟩ := p
  have hh := abs_le.1 hp
  have e1 : monoCode b D (σ, h) 1 = if σ = 1 then 0 else 1 := rfl
  refine Prod.ext ?_ ?_
  · rw [e1]; rcases σ with _ | _ | _ <;> simp [monoCode]
  · simp only [monoCode, Fin.cons_succ]
    rw [nv_vn_of_lt_two_pow (by simp only at hh; omega)]
    simp only at hh; omega

end
end AbcFoundations.Diagonal
