module

public import AbcConjecture.Foundations.DiagonalArgument.Windows.ComputedFunctions
public import AbcConjecture.Foundations.DiagonalArgument.Nets.Size
import AbcConjecture.Foundations.DiagonalArgument.Windows.Evaluator.Control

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
set_option maxRecDepth 8000
variable {l a n kb : ℕ} {𝓜 : WordOperationMenu l} (e : ∀ k, 𝓜.Ar k ↪ Fin a) (cd : 𝓜.Kd → Fin kb → F)
abbrev SiteCodeIndex (kb l a n : ℕ) := Fin kb ⊕ Fin a × Fin l ⊕ Fin a × Fin n
def site (oh : Fin kb → F) (sh : Fin a × Fin l → F) (u : Fin a → BitWord l) : WeightRing :=
  ∏ k, if oh = cd k then 𝓜.base k fun r p => u (e k r) (p + fun i => sh (e k r, i)) else 1
def TagsConsistent {J T V : Type} [Zero T] [Zero V] (t : J → T) (v : J → V) : Prop :=
  ∀ j j' : Option J, j.elim 0 t = j'.elim 0 t → j.elim 0 v = j'.elim 0 v
lemma tagsConsistent_iff {J A T V : Type} [Zero T] [Zero V] {c : Option A ↪ T} (hc : c none = 0) (t : J → Option A)
    (v : J → V) : TagsConsistent (fun j => c (t j)) v ↔
      ∃ w : A → V, (∀ i, (∀ j, t j ≠ some i) → w i = 0) ∧ ∀ j, v j = (t j).elim 0 w := by
  simp only [TagsConsistent, Option.forall, Option.elim_none, Option.elim_some, ← hc, c.injective.eq_iff]
  refine ⟨fun h => ⟨fun i => if h : ∃ j, t j = some i then v h.choose else 0,
    fun i hi => dif_neg (not_exists.2 hi), fun j => ?_⟩, fun ⟨w, _, h⟩ => ?_⟩
  · rcases ht : t j with _ | i
    · exact (h.2 j).1 ht
    · have : ∃ j, t j = some i := ⟨j, ht⟩
      rw [Option.elim_some, dif_pos this]
      exact (h.2 j).2 _ (ht.trans this.choose_spec.symm)
  · simp only [h]
    exact ⟨⟨fun _ => trivial, fun j e => by rw [← e]; rfl⟩, fun j => ⟨fun e => by rw [e]; rfl, fun j' e => by rw [e]⟩⟩

variable {Si So : Type} [Fintype Si] [Fintype So]
def PieceEvaluator (ds : Si → SiteCodeIndex kb l a n → F) (dn : So → Fin n → F) (w : So → BitWord l) : WeightRing :=
  ∑ u : Si × Fin a → BitWord l, ind (TagsConsistent (Sum.elim (fun j k => ds j.1 (.inr (.inr (j.2, k)))) dn) (Sum.elim u w)) *
    ∏ j, site e cd (fun k => ds j (.inl k)) (fun k => ds j (.inr (.inl k))) fun r => u (j, r)

private lemma plainNet_site_explicit_size [Val] {ι : Type} {s : ℕ} (h : ∀ k, HasWordNet s (𝓜.base k)) (oh : Fin kb → ι)
    (sh : Fin a × Fin l → ι) (u : Fin a → Bits l → ι) :
    IsPlainNet (card 𝓜.Kd + (card 𝓜.Kd * (5 * kb + 1) + (a * 2 ^ l +
      (a * (1000 * (2 ^ l + 2 ^ l) * (l + 1 + 1) * (l + 1 + 1) ^ 2) + card 𝓜.Kd * (10 * s))))) fun x =>
      site e cd (fun k => x (oh k)) (fun k => x (sh k)) fun r p => x (u r p) := by
  have gates := Fn.bits (g := fun (x : ι → F) k => ind ((fun i => x (oh i)) = cd k)) fun k => fn_ind_eq_code oh (cd k)
  have args := Fn.pi fun r => fn_shift (ι := ι ⊕ 𝓜.Kd) (fun i => .inl (sh (r, i))) fun p => .inl (u r p)
  have ops := isPlainNet_prod fun k => ite_plainNet ((ι ⊕ 𝓜.Kd) ⊕ Fin a × Bits l) _ _ _ (Lit.var (.inl (.inr k)))
    (plainNet_rename (h k) fun p => .inr (e k p.1, p.2))
  refine (gates.use (args.use ops)).mono (by simp) fun x => ?_
  simp only [site, Sum.elim_inl, Sum.elim_inr, ind_eq_one]

private lemma plainNet_site [Val] {ι : Type} {s q : ℕ} (h : ∀ k, HasWordNet s (𝓜.base k)) (oh : Fin kb → ι)
    (sh : Fin a × Fin l → ι) (u : Fin a → Bits l → ι) (h2 : card 𝓜.Kd + kb ≤ q) (h3 : a + 999 ≤ q)
    (h3' : 1000 ≤ q) (h4 : l ≤ q) (h6 : 2 ^ l ≤ s) : IsPlainNet (s * q ^ 25) fun x =>
      site e cd (fun k => x (oh k)) (fun k => x (sh k)) fun r p => x (u r p) := by
  refine isPlainNet_mono (plainNet_site_explicit_size e cd h oh sh u) ?_
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have hL : 0 < 2 ^ l := by positivity
  have hl : l + 1 + 1 ≤ q ^ 2 := by nlinarith
  have hk : 5 * kb + 1 ≤ q ^ 2 := by nlinarith
  have gates : card 𝓜.Kd + card 𝓜.Kd * (5 * kb + 1) ≤ s * q ^ 5 :=
    le_trans (le_trans (by pb) (base_pow_le_pow_of_le (by omega))) (Nat.le_mul_of_pos_left _ (by omega))
  rw [← add_assoc]
  generalize 2 ^ l = L at *
  nb

private lemma plainNet_piece_evaluator [Val] {ι : Type} [Nonempty ι] {s σ q N : ℕ} (h : ∀ k, HasWordNet s (𝓜.base k))
    (ds : Si → SiteCodeIndex kb l a n → ι) (dn : So → Fin n → ι) (w : So → Bits l → ι) (hi : card Si ≤ N) (ho : card So ≤ N)
    (hN : 1 ≤ N) (hσ : N * (a + 2) ≤ 2 ^ σ) (hσ' : σ + 1 ≤ q ^ 2) (h2 : card 𝓜.Kd + kb ≤ q) (h3 : a + 999 ≤ q)
    (h3' : 1000 ≤ q) (h4 : l ≤ q) (h5 : n ≤ 2 ^ l) (h6 : 2 ^ l ≤ s) : IsPlainNet (N * (s * q ^ 50)) fun x =>
      PieceEvaluator e cd (fun j k => x (ds j k)) (fun j k => x (dn j k)) fun j k => x (w j k) := by
  have items : card (Option (Si × Fin a ⊕ So)) ≤ N * (a + 2) := by simp; nlinarith
  have cons := consistencyPlainNet_holds (ι ⊕ (Si × Fin a) × Bits l) _ (Fin n) (Bits l) σ
    (fun x j => j.elim 0 (Sum.elim (fun j k => x (.inl (ds j.1 (.inr (.inr (j.2, k)))))) fun j k => x (.inl (dn j k))))
    (fun x j => j.elim 0 (Sum.elim (fun j p => x (.inr (j, p))) fun j p => x (.inl (w j p)))) (items.trans hσ)
    (by rintro (_ | _ | _) _; exacts [Lit.const _, Lit.var _, Lit.var _])
    (by rintro (_ | _ | _) _; exacts [Lit.const _, Lit.var _, Lit.var _])
  have sites := isPlainNet_prod fun j => plainNet_site (ι := ι ⊕ (Si × Fin a) × Bits l) e cd h (fun k => .inl (ds j (.inl k)))
    (fun k => .inl (ds j (.inr (.inl k)))) (fun r p => .inr ((j, r), p)) h2 h3 h3' h4 h6
  refine (isPlainNet_sum (cons.mul sites)).mono ?_ fun x => by rw [PieceEvaluator, ← sum_curry]; rfl
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card]
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have hL : 0 < 2 ^ l := by positivity
  generalize 2 ^ l = L at *
  have site_le := le_refl (s * q ^ 25)
  calc _ ≤ N * a * L + (1000 * (N * (a + 2)) * (n + L + 1) * (σ + 1) ^ 2 + N * (s * q ^ 25)) := by gcongr
    _ = N * (a * L + (1000 * (a + 2) * (n + L + 1) * (σ + 1) ^ 2 + s * q ^ 25)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by nb)

private lemma site_cases (hc : cd.Injective) (oh sh u) :
    site e cd oh sh u = 1 ∨ ∃ k x, site e cd oh sh u = 𝓜.base k x := by
  by_cases h : ∃ k, oh = cd k
  · obtain ⟨k, rfl⟩ := h
    exact .inr ⟨k, _, by simp only [site, hc.eq_iff, Fintype.prod_ite_eq]; rfl⟩
  · exact .inl (prod_eq_one fun k _ => ite_eq_right fun hk => h ⟨k, hk⟩)

private lemma variablesInRange_Ev {lo hi : ℕ} (hc : cd.Injective) (h : ∀ k x, VariablesInRange lo hi (𝓜.base k x)) (ds : Si → SiteCodeIndex kb l a n → F)
    (dn : So → Fin n → F) (w : So → BitWord l) : VariablesInRange lo hi (PieceEvaluator e cd ds dn w) := by
  refine VariablesInRange.sum fun u _ => (IsSignOrZero.ind _).ep.mul (VariablesInRange.prod fun j _ => ?_)
  rcases site_cases e cd hc _ _ _ with h1 | ⟨k, x, h1⟩ <;> rw [h1]
  exacts [IsSignOrZero.one.ep, h k x]

private lemma Ev_nrm {D mo : ℕ} (hc : cd.Injective) (h : ∀ k x, nrm D (𝓜.base k x) ≤ 2 ^ mo)
    (ds : Si → SiteCodeIndex kb l a n → F) (dn : So → Fin n → F) (w : So → BitWord l) :
    nrm D (PieceEvaluator e cd ds dn w) ≤ 2 ^ (card Si * (a * 2 ^ l + mo)) := by
  have one_site : ∀ oh sh u, nrm D (site e cd oh sh u) ≤ 2 ^ mo := fun oh sh u => by
    rcases site_cases e cd hc oh sh u with h1 | ⟨k, x, h1⟩ <;> rw [h1]
    exacts [nrm_one.trans_le (one_le_pow₀ one_le_two), h k x]
  have term : ∀ (p : Prop) (f : Si → WeightRing), (∀ j, nrm D (f j) ≤ 2 ^ mo) →
      nrm D (ind p * ∏ j, f j) ≤ 2 ^ (card Si * mo) := fun p f hf =>
    calc _ ≤ nrm D (ind p) * nrm D (∏ j, f j) := nrm_mul_le
      _ ≤ 1 * ∏ _j : Si, (2 : ℝ) ^ mo := mul_le_mul (nrm_ind_le p)
          ((nrm_prod_le _ _).trans (prod_le_prod₀ (fun j _ => nrm_nonneg _ _) fun j _ => hf j))
          (nrm_nonneg _ _) zero_le_one
      _ = _ := by simp [← pow_mul, mul_comm]
  refine (nrm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun u _ => term _ _ fun j => one_site _ _ _).trans_eq ?_)
  simp only [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card, nsmul_eq_mul, ← pow_mul]
  push_cast
  rw [← pow_add]
  congr 1
  ring

private lemma Ev_zero (h0 : ∀ k, cd k ≠ 0) : PieceEvaluator e cd (0 : Si → SiteCodeIndex kb l a n → F) (0 : So → Fin n → F) 0 = 1 := by
  have shut : ∀ sh u, site e cd (fun _ => 0) sh u = 1 := fun sh u =>
    prod_eq_one fun k _ => ite_eq_right fun hk => h0 k hk.symm
  have cz : ∀ u : Si × Fin a → BitWord l, TagsConsistent (Sum.elim (fun (_ : Si × Fin a) (_ : Fin n) => (0 : F)) (0 : So → Fin n → F))
      (Sum.elim u (0 : So → BitWord l)) ↔ u = 0 := fun u => by
    refine ⟨fun H => funext fun j => H (some (.inl j)) none rfl, ?_⟩
    rintro rfl (_ | _ | _) (_ | _ | _) - <;> rfl
  simp only [PieceEvaluator, Pi.zero_apply, shut, cz]
  exact (sum_ind' 0 _).trans prod_const_one

variable (J M γ : ℕ)
abbrev WindowPlace := Σ j : Fin (J + 1), Fin (2 ^ (M - j))
abbrev Slo := Σ p : WindowPlace J M, Fin (2 ^ p.1.1 * 1)
abbrev WindowListIndex (kb l a : ℕ) := WindowPlace J M × Bool × Fin (2 ^ J * γ + 1) × SiteCodeIndex kb l a J
end
noncomputable section
variable {l a kb : ℕ} {𝓜 : WordOperationMenu l} (e : ∀ k, 𝓜.Ar k ↪ Fin (a + 1)) (cd : 𝓜.Kd → Fin kb → F) (J M γ : ℕ)
def WindowEvaluator (x : WindowListIndex J M γ kb l (a + 1) ⊕ Slo J M × Bits l → F) : WeightRing :=
  ∏ p : WindowPlace J M, PieceEvaluator e cd (fun (s : Fin (2 ^ p.1.1 * γ)) k => x (.inl (p, false, Fin.ofNat _ s, k)))
    (fun (s : Fin (2 ^ p.1.1 * 1)) k => x (.inl (p, true, Fin.ofNat _ s, .inr (.inr (0, k)))))
    fun s b => x (.inr (⟨p, s⟩, b))
variable {J M γ}
private lemma sum_places_capacity (h : J ≤ M) (t : ℕ) : ∑ p : WindowPlace J M, 2 ^ p.1.1 * t = (J + 1) * 2 ^ M * t := by
  have cls : ∀ j : Fin (J + 1), ∑ _p : Fin (2 ^ (M - j)), 2 ^ j.1 * t = 2 ^ M * t := fun j => by
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
  simp only [Fintype.sum_sigma, cls]
  simp [mul_assoc]
lemma card_slot₂ (h : J ≤ M) : card (Slo J M) = (J + 1) * 2 ^ M := by
  rw [Fintype.card_sigma]
  simpa only [Fintype.card_fin, mul_one] using sum_places_capacity h 1
lemma card_lists_le (h : J ≤ M) :
    card (WindowListIndex J M γ kb l a) ≤ (J + 1) * 2 ^ M * (2 * (2 ^ J * γ + 1)) * (kb + a * (l + J)) := by
  have places : card (WindowPlace J M) ≤ card (Slo J M) :=
    Fintype.card_le_of_injective (fun p => ⟨p, 0, by positivity⟩) fun _ _ h => congrArg Sigma.fst h
  rw [Fintype.card_prod, mul_assoc _ (2 * _), ← card_slot₂ h]
  exact Nat.mul_le_mul places (by simp [mul_assoc, mul_add a])
lemma windowEvaluator_zero (h0 : ∀ k, cd k ≠ 0) : WindowEvaluator e cd J M γ 0 = 1 := prod_eq_one fun p _ => Ev_zero e cd h0
theorem plainNet_window_evaluator [Val] {s q : ℕ} (h : ∀ k, HasWordNet s (𝓜.base k)) (hM : J ≤ M) (hγ : 1 ≤ γ) (h1 : 2 ^ J * γ ≤ 2 ^ l)
    (h2 : card 𝓜.Kd + kb ≤ q) (h3 : a + 1000 ≤ q) (h4 : l ≤ q) (h5 : J ≤ l) (h6 : 2 ^ l ≤ s) :
    IsPlainNet ((J + 1) * 2 ^ M * γ * (s * q ^ 50)) (WindowEvaluator e cd J M γ) := by
  have : Nonempty (WindowListIndex J M γ kb l (a + 1) ⊕ Slo J M × Bits l) :=
    ⟨.inr (⟨⟨0, 0, by positivity⟩, 0, by positivity⟩, 0)⟩
  have hJ : J ≤ 2 ^ l := h5.trans Nat.lt_two_pow_self.le
  have room : ∀ p : WindowPlace J M, 2 ^ p.1.1 * γ * (a + 1 + 2) ≤ 2 ^ (l + q) := fun p => by
    have := Nat.mul_le_mul_right γ (p2 (by omega : p.1.1 ≤ J))
    have := Nat.lt_two_pow_self (n := q)
    rw [pow_add]
    exact Nat.mul_le_mul (by omega) (by omega)
  refine isPlainNet_mono (IsPlainNet.prod' fun p : WindowPlace J M => plainNet_piece_evaluator e cd h (N := 2 ^ p.1.1 * γ) _ _ _ (by simp) (by simpa)
    (Nat.mul_pos (by positivity) hγ) (room p) (by nlinarith) h2 (by omega) (by omega) h4 hJ h6) ?_
  simp only [mul_assoc (2 ^ _) γ, sum_places_capacity hM, mul_assoc _ γ, le_refl]
theorem Ew_norm_le_and_epochs {D mo lo hi : ℕ} (hc : cd.Injective) (h : ∀ k x, nrm D (𝓜.base k x) ≤ 2 ^ mo ∧ VariablesInRange lo hi (𝓜.base k x))
    (hM : J ≤ M) (x) : nrm D (WindowEvaluator e cd J M γ x) ≤ 2 ^ ((J + 1) * 2 ^ M * γ * ((a + 1) * 2 ^ l + mo)) ∧
      VariablesInRange lo hi (WindowEvaluator e cd J M γ x) := by
  refine ⟨(nrm_prod_le _ _).trans ?_, VariablesInRange.prod fun p _ => variablesInRange_Ev e cd hc (fun k x => (h k x).2) _ _ _⟩
  refine (prod_le_prod₀ (fun p _ => nrm_nonneg _ _) fun p _ => Ev_nrm e cd hc (fun k x => (h k x).1) _ _ _).trans_eq ?_
  simp only [prod_pow_eq_pow_sum, Fintype.card_fin, mul_assoc (2 ^ _) γ, sum_places_capacity hM, mul_assoc _ γ]

end
end AbcFoundations.Diagonal
