module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.InstanceStep
public import AbcConjecture.Foundations.DiagonalArgument.Nets.Size
public import AbcConjecture.Foundations.DiagonalArgument.Boxes.InductiveStep.VanishingTerms

@[expose] public section

namespace AbcFoundations.Diagonal.Step
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit)
open Fintype (card)
noncomputable section

lemma wt_prod {A B : Type} [Fintype A] [Fintype B] (a : A × B → F) : wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [wt, card_filter, Fintype.sum_prod_type]

lemma box_le [Val] {T : ℕ} {ι : Type} [Fintype ι] {Fr : Frame} {h i : ℕ} {p q : BoxParameters} {f : (Bits T → ι → F) → WeightRing}
    (H : Box Fr h i p f) (e : p.ep = q.ep) (h1 : p.cm ≤ q.cm) (h2 : p.s ≤ q.s) (h3 : p.α ≤ q.α) (h4 : p.S ≤ q.S) :
    Box Fr h i q f := by
  obtain ⟨S, _, B, a, b, c, d⟩ := H
  have := Nat.mul_le_mul_right (2 ^ T) h1
  exact ⟨S, _, B, a.trans h4, b.mono h2 h3 fun _ _ => rfl,
    fun x => ⟨(c x).1.trans (pow_le_pow_right₀ one_le_two this), e ▸ (c x).2⟩, fun c' hc => e ▸ d c' (by omega)⟩

lemma saving {It : Type} [Fintype It] {b : It → ℝ} {act fl : It → ℕ} {S : ℝ} {N w x σ Nt Δ ν : ℕ}
    (hb : ∀ t, b t ≤ 2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t) (hact : 64 * Nt ≤ ∑ t, act t)
    (hfl : ∑ t, fl t ≤ 4 * σ) (hσ : 8 * (x + 2) * σ ≤ Nt) (hIt : card It * N ≤ Nt) (hΔ : Δ ≤ Nt * w)
    (hν : ν ≤ Nt * w) : ∑ t, b t ≤ 2 * (card It * S - Δ - ν) := by
  refine (sum_le_sum fun t _ => hb t).trans ?_
  rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_div, ← sum_mul, ← mul_sum,
    ← Nat.cast_sum, ← Nat.cast_sum]
  have h1 : 2 * (x + 2) * (∑ t, fl t) * w ≤ Nt * w :=
    Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hfl).trans (by linarith))
  have h2 := Nat.mul_le_mul_right w hact
  have h3 := Nat.mul_le_mul_right w hIt
  rify at h1 h2 h3 hΔ hν
  push_cast
  linarith

variable {T : ℕ} {Q X A₁ A₂ Y : Type}

def full (z : X → F) (a : A₁ ⊕ A₂ → F) : (X ⊕ A₁) ⊕ A₂ → F :=
  Sum.elim (Sum.elim z fun j => a (.inl j)) fun j => a (.inr j)
def emb₂ (e : Q → X → Y) (q : Q) : (X ⊕ A₁) ⊕ A₂ → Y ⊕ Q × (A₁ ⊕ A₂) :=
  Sum.elim (Sum.elim (fun v => .inl (e q v)) fun j => .inr (q, .inl j)) fun j => .inr (q, .inr j)
lemma elim_emb₂ (e : Q → X → Y) (q : Q) (y : Y → F) (u : Q × (A₁ ⊕ A₂) → F) :
    (fun v => Sum.elim y u (emb₂ e q v)) = full (fun v => y (e q v)) fun j => u (q, j) :=
  funext fun v => by rcases v with (_ | _) | _ <;> rfl

lemma sum_inst {A : Type} [Fintype Q] [Fintype A] (f : (Bits T × Q → A → F) → WeightRing) :
    ∑ u : Bits T → Q × A → F, f (fun t j => u t.1 (t.2, j)) = ∑ y, f y :=
  Fintype.sum_equiv ⟨fun u t j => u t.1 (t.2, j), fun y g p => y (g, p.1) p.2, fun _ => rfl, fun _ => rfl⟩ _ _
    fun _ => rfl

def Bd {It A Fl : Type} [Fintype It] [Fintype Fl] (fl : Bool × Bool → Fl → A) (σ : ℕ) (y : It → A → F) : Prop :=
  ∀ c, ∑ t, wt (fun j => y t (fl c j)) ≤ σ

lemma ra_surviving_net [Val] [Fintype Q] {Fl : Type} [Fintype Fl] {s : ℕ} {Lc : ((X ⊕ A₁) ⊕ A₂ → F) → WeightRing} (h : IsPlainNet s Lc)
    (e : Q → X → Y) (fl : Bool × Bool → Fl → A₁ ⊕ A₂) (σ : ℕ) (hT : card (Q × Fl) ≤ 2 ^ T) :
    IsSingleAdviceNet (4 * (10 ^ 5 * (card (Q × Fl) + (T + 1) ^ 2)) + card Q * s) 0
      fun x : Bits T → Y ⊕ Q × (A₁ ⊕ A₂) → F => ind (Bd fl σ fun (t : Bits T × Q) j => x t.1 (.inr (t.2, j))) *
        ∏ t : Bits T × Q, Lc fun v => x t.1 (emb₂ e t.2 v) := by
  refine ((HasAdviceCoverNet.prod fun c : Bool × Bool => HasAdviceCoverNet.of (budget_coverNet_sum_wt_le (ι := Y ⊕ Q × (A₁ ⊕ A₂))
    (a := fun x (p : Q × Fl) => x (.inr (p.1, fl c p.2))) (fun _ => .var _) σ hT)).mul
    (HasAdviceCoverNet.loc (isPlainNet_prod fun q => plainNet_rename h (emb₂ e q)))).mono (by simp) (by simp) fun _ x => ?_
  simp only [prod_ind, Bd, wt_prod, Fintype.sum_prod_type, Fintype.prod_prod_type]

lemma batchPairCheck_mul_faces_eq_prod [Fintype Q] {J Kt Kv S : Type} (z : Bits T → Q × J × ((Bool ⊕ Kt) ⊕ Kv) → F) (a b : Bits T → Q × S → F) :
    PrT z * ind (a = b) = ∏ t, PairCheckIndicator (fun j => inst (join z a b) t (.inl j)) *
      ind (∀ j, inst (join z a b) t (.inr (false, j)) = inst (join z a b) t (.inr (true, j))) := by
  rw [prod_mul_distrib, prod_ind, Fintype.prod_prod_type]
  exact congrArg₂ _ rfl (ind_congr ⟨fun e _ _ => by subst e; rfl, fun e => funext₂ fun g p => e (g, p.1) p.2⟩)

theorem batch [Val] {Fr : Frame} {h i x w s C E N k τ W σ m : ℕ} {p : UseSizes} {p' : BoxParameters}
    (HI : Inst Fr.D i p x w s C) (hF : Fr.Flat i (i + 3) h) (Q J Kt : Type) [Fintype Q] [Fintype J] [Fintype Kt]
    (hQ : card Q ≤ W) (hJ : card J ≤ N) (hN : N ≤ 2 ^ k) (hK : card Kt ≤ τ) (hk : 2 * k ≤ τ) (hC : C ≤ E)
    (hE : 1 ≤ E) (hw : E * (τ + 1) ≤ w) (hT : W * (E * N) ≤ 2 ^ T) (hp : p.Fits h (2 ^ T * W * (E * N)) σ)
    (hσ : 8 * (x + 2) * σ ≤ 2 ^ T * W * N) (hΔ : Fr.Δ ≤ 2 ^ T * W * N * w)
    (hm : W * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) ≤ m)
    (live : ∀ (J' : Type) [Fintype J'], card J' ≤ 100 * (x + 2) ^ 2 * N →
      ∃ Good : (Bits T × Q × J' → F) → Prop, (∀ S, wt S ≤ 64 * N * W * 2 ^ T → Good S) ∧
        Box Fr h (i + 3) p' fun y : Bits T → Q × J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F =>
          ind (Good fun r => y r.1 (r.2.1, r.2.2, .inl (.inl true))) * PrT y) :
    Box Fr h i (⟨3, m + W * (E * N * w), 4 * (10 ^ 5 * (W * (E * N) + (T + 1) ^ 2)) + W * (E * N * (s + w)) +
      W * (E * N * w), 0, W * (N * (x * w))⟩ + p') (PrT (T := T) (Q := Q) (J := J) (Kt := Kt) (Kv := Ln x w)) := by
  obtain ⟨A₁, A₂, J', Fl, Nm, _, _, _, _, _, F₁, Lc, r, f₁, f₂, nm, cA, cJ, cF, cN, hL, hLn, hr, E₁, E₂, hnm, hcut⟩ :=
    HI J Kt N k τ hJ hN hK hk ((Nat.mul_le_mul_right _ hC).trans hw)
  obtain ⟨Good, hG, hB⟩ := live J' cJ
  choose b hb hsave using hcut
  have hCN : C * N ≤ E * N := Nat.mul_le_mul_right _ hC
  have cA' : card (A₁ ⊕ A₂) ≤ E * N * w := by simpa using cA.trans (Nat.mul_le_mul_right _ hCN)
  have cs : C * N * (s + w) ≤ E * N * (s + w) := Nat.mul_le_mul_right _ hCN
  have cIt : card (Bits T × Q) ≤ 2 ^ T * W := by simpa using hQ
  have cFl : card (Q × Fl) ≤ W * (E * N) := by simpa using Nat.mul_le_mul hQ (cF.trans hCN)
  have nG : ∀ z, VariablesInRange 0 (i + 2) (Lc z * PairCheckIndicator (r z)) ∧ nrm Fr.D (Lc z * PairCheckIndicator (r z)) ≤ 2 ^ (E * N * (s + w)) := fun z =>
    ⟨((hLn z).1.mono (by omega) le_rfl).mul (IsSignOrZero.ind _).ep, nrm_mul_le.trans ((mul_le_of_le_one_right
      (nrm_nonneg _ _) (nrm_ind_le _)).trans ((hLn z).2.trans (pow_le_pow_right₀ one_le_two cs)))⟩
  let fl : Bool × Bool → Fl → A₁ ⊕ A₂ := fun c j => cond c.1 (.inr (f₂ c.2 j)) (.inl (f₁ c.2 j))
  refine box_le (Box.nest (m := m) (e := 3) _ (fun y p => r (fun v => y (emb₂ emb p.1 v)) p.2) (fun p => (hr p.2).ren _)
    (ra_surviving_net hL emb fl σ (cFl.trans hT)) (fun y => ⟨?_, ?_⟩) (fun c hc => ?_) hB) rfl ?_ ?_ le_rfl ?_
  · refine nrm_mul_le.trans ((mul_le_of_le_one_left (nrm_nonneg _ _) (nrm_ind_le _)).trans ?_)
    refine (nrm_prod_le _ _).trans ((prod_le_prod₀ (fun _ _ => nrm_nonneg _ _) fun _ _ => (hLn _).2).trans ?_)
    rw [prod_const, card_univ, ← pow_mul]
    refine pow_le_pow_right₀ one_le_two ((Nat.mul_le_mul cs cIt).trans ?_)
    rw [mul_comm (2 ^ T), ← mul_assoc, mul_comm _ W]
    exact Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _ (by omega)) hm)
  · exact (IsSignOrZero.ind _).ep.mul (VariablesInRange.prod fun _ _ => (hLn _).1.mono (by omega) (by omega))
  · have hc' : c + card (Bits T × Q) * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) + Fr.s ≤ h := by
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left ((Nat.mul_le_mul_right _ cIt).trans ?_) _) _) hc
      rw [mul_assoc, mul_comm]
      exact Nat.mul_le_mul_right _ hm
    have R₁ := rw_two (E₁.mono (Nat.le_mul_of_pos_left N hE) ((Nat.mul_le_mul_left _ (by omega)).trans cs))
      (E₂.mono hCN cs) (hF.sub le_rfl (by omega) (by omega)) (m' := E * N * w)
      (by rw [card_fun_eq, ZMod.card]; exact Nat.pow_le_pow_right two_pos (le_trans (by simp) cA')) hc'
      (fits_mono hp (Nat.mul_le_mul_right _ cIt)) fun z => inst (join z.1 z.2.1 z.2.2)
    have R₂ := rw_drop (T := T) (Q := Q) (c := c) (i := i + 2) (hF.sub (by omega) (by omega) le_rfl)
      (fun z a => Lc (full z a) * PairCheckIndicator (r (full z a))) (fun z a => nm (full z a)) b (fun _ _ => nG _)
      (m' := E * N * w) (by rw [card_fun_eq, ZMod.card]; exact Nat.pow_le_pow_right two_pos cA')
      (by rw [mul_add] at hc'; omega) (fun ν c => (hb ν c).congr fun z => sum_sumElim₂ _) (fun _ y => Bd fl σ y)
      (fun z y => Good fun t => r (full (z (t.1, t.2.1)) (y (t.1, t.2.1))) (t.2.2, .inl (.inl true)))
      (fun z y z' y' e => ⟨fun H c => ?_, fun H => ?_⟩) fun z y bd ng nz => ?_
    · refine (R₁.trans (R₂.congr (fun z a a' => ?_) fun _ _ _ => rfl)).congr (fun z a a' => batchPairCheck_mul_faces_eq_prod ..)
        fun z a a' => ?_
      · rw [sum_sum_fun]
        refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => congrArg₂ _ (ind_congr ?_) rfl
        rw [Bd, Prod.forall, Bool.forall_bool]
        rfl
      · rw [← sum_inst]
        refine sum_congr rfl fun u _ => ?_
        simp only [PrT, elim_emb₂, prod_mul_distrib, ← ind_mul, Fintype.prod_prod_type]
        exact mul_mul_mul_comm ..
    · refine le_trans (sum_le_sum fun t _ => le_of_eq (congrArg wt (funext fun j => ?_))) (H c)
      rcases c with ⟨_ | _, c⟩
      exacts [((hnm _ _ (e t)).2 c j).1.symm, ((hnm _ _ (e t)).2 c j).2.symm]
    · simpa only [(hnm _ _ (e _)).1] using H
    · refine (saving (Δ := Fr.Δ) (ν := card (Bits T × Q) * card Nm) (fun t => hsave _ _ rfl (nz t)) ?_ ?_ hσ
        (Nat.mul_le_mul_right _ cIt) hΔ ?_).trans_eq ?_
      · have := not_le.1 (mt (hG _) ng)
        rw [wt_prod, show 64 * N * W * 2 ^ T = 64 * (2 ^ T * W * N) by ring] at this
        simpa only [wt_prod, Fintype.sum_prod_type] using this.le
      · have := sum_le_card_nsmul univ _ σ fun c _ => bd c
        rw [sum_comm, card_univ, Fintype.card_prod, Fintype.card_bool, smul_eq_mul] at this
        refine le_trans (le_of_eq (sum_congr rfl fun t _ => ?_)) this
        rw [Fintype.sum_prod_type, sum_add_distrib, add_comm]
        symm
        rw [Fintype.sum_bool]
        rfl
      · rw [mul_assoc _ N]
        refine Nat.mul_le_mul cIt (cN.trans ?_)
        rw [mul_comm C, mul_assoc]
        exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hC).trans hw)
      · simp only [Fintype.card_prod, Fintype.card_fin, card_fun_eq, ZMod.card]
        push_cast
        ring
  · exact Nat.add_le_add_right (Nat.add_le_add_left (by simpa using Nat.mul_le_mul hQ cA') _) _
  · refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add ?_ (Nat.mul_le_mul hQ cs))
      (by simpa using Nat.mul_le_mul hQ cA')) _
    omega
  · exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul hQ (Nat.mul_le_mul_right (x * w) hJ)) _

end
end AbcFoundations.Diagonal.Step
