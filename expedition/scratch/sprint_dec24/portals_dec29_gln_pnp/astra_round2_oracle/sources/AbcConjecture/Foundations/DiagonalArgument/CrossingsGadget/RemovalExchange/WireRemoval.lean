module

public import AbcConjecture.Foundations.DiagonalArgument.CrossingsGadget.RemovalExchange.Masks
public import AbcConjecture.Foundations.DiagonalArgument.CrossingsGadget.RemovalExchange.ExactLengthCrossing

@[expose] public section

namespace AbcFoundations.Diagonal.RemovalExchange
open Finset SortingNetworks Classical
open W (F)
open Comp (Lit)
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false
variable [Val] {D i x w s : ℕ} {p : UseSizes} {ι : Type}

def removalCrossingWords (y : Bool → Ln x w → F) (t : Bool × Ln x w → F) : Fin 4 → Ln x w → F :=
  ![y false, fun q => t (false, q), y true, fun q => t (true, q)]

def removalLight (S : ExactLengthCrossingData D i p x w s) (c : Fin (x + 1)) (b : Bool) (θ : Unit × Fin w → F) (y : Ln x w → F)
    (f₁ : Ln c w → F) (t₁ : Ln (x + 1 - c) w → F) (t : Bool × Ln x w → F) : WeightRing :=
  cond b (S.P c 2 (fun k => θ ((), k)) y f₁ t₁) (∑ f₀, ∑ t₀, S.P c 0 (fun k => θ ((), k)) y f₀ t₀ *
    S.P c 1 (fun k => θ ((), k)) (fun q => t (false, q)) f₀ t₁ *
    S.P c 3 (fun k => θ ((), k)) (fun q => t (true, q)) f₁ t₀)

def removalHeavy (S : ExactLengthCrossingData D i p x w s) (h b : Bool) (z y : Ln x w → F) (t : Bool × Ln x w → F) : WeightRing :=
  cond b (ind (z = y)) (S.G h ![y, fun q => t (false, q), z, fun q => t (true, q)])

variable (S : ExactLengthCrossingData D i p x w s)

lemma gn_removalLight [Nonempty ι] (hs : w ≤ s) (c : Fin (x + 1)) (b : Bool) {θ : (ι → F) → Unit × Fin w → F}
    {y : (ι → F) → Ln x w → F} {f₁ : (ι → F) → Ln c w → F} {t₁ : (ι → F) → Ln (x + 1 - c) w → F}
    {t : (ι → F) → Bool × Ln x w → F} (hθ : ∀ k, Lit (θ · k)) (hy : ∀ k, Lit (y · k)) (hf : ∀ k, Lit (f₁ · k))
    (ht₁ : ∀ k, Lit (t₁ · k)) (ht : ∀ k, Lit (t · k)) :
    IsNormBoundedNet D i ((x + 4) * s) fun u => removalLight S c b (θ u) (y u) (f₁ u) (t₁ u) (t u) := by
  cases b
  swap
  · exact (S.netP c 2 (fun _ => hθ _) hy hf ht₁).mono (by nlinarith) fun _ => rfl
  let κ := (ι ⊕ Ln c w) ⊕ Ln (x + 1 - c) w
  let r : ι → κ := fun j => .inl (.inl j)
  have v0 : ∀ q : Ln c w, Lit fun u : κ → F => u (.inl (.inr q)) := fun _ => .var _
  have v1 : ∀ q : Ln (x + 1 - c) w, Lit fun u : κ → F => u (.inr q) := fun _ => .var _
  refine (((S.netP c 0 (fun k => (hθ ((), k)).ren r) (fun k => (hy k).ren r) v0 v1).mul
    (S.netP c 1 (fun k => (hθ ((), k)).ren r) (fun k => (ht (false, k)).ren r) v0 fun k => (ht₁ k).ren r)).mul
    (S.netP c 3 (fun k => (hθ ((), k)).ren r) (fun k => (ht (true, k)).ren r) (fun k => (hf k).ren r)
      v1)).sum.sum.mono ?_ fun _ => rfl
  have : (c + (x + 1 - c)) * w ≤ (x + 1) * s := Nat.mul_le_mul (by omega) hs
  simp only [Fintype.card_prod, Fintype.card_fin]
  nlinarith

lemma gn_removalHeavy (hs : w ≤ s) (h b : Bool) {z y : (ι → F) → Ln x w → F} {t : (ι → F) → Bool × Ln x w → F}
    (hz : ∀ k, Lit (z · k)) (hy : ∀ k, Lit (y · k)) (ht : ∀ k, Lit (t · k)) :
    IsNormBoundedNet D i ((x + 4) * s) fun u => removalHeavy S h b (z u) (y u) (t u) := by
  cases b
  · refine (S.gnG h fun v k => ?_).mono (by nlinarith) fun _ => rfl
    fin_cases v
    exacts [hy _, ht _, hz _, ht _]
  · refine (IsNormBoundedNet.test (isPlainNet_eq hz hy)).mono ?_ fun _ => rfl
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_left x hs]

lemma removalLight_sum (c : Fin (x + 1)) (y : Bool → Ln x w → F) (t : Bool × Ln x w → F) :
    ∑ θ, ∑ f₁, ∑ t₁, ∏ b, removalLight S c b θ (y b) f₁ t₁ t = hat S.P c (removalCrossingWords y t) := by
  refine Fintype.sum_equiv ((Equiv.uniqueProd (Fin w) Unit).arrowCongr (.refl F)) _ _ fun θ => ?_
  simp only [Fintype.prod_bool, removalLight, cond, mul_sum]
  refine Eq.trans (sum_congr rfl fun f₁ _ => sum_comm.trans (sum_congr rfl fun f₀ _ => sum_comm)) (sum_comm.trans ?_)
  refine sum_congr rfl fun f₀ _ => sum_congr rfl fun f₁ _ => sum_congr rfl fun t₀ _ => sum_congr rfl fun t₁ _ => ?_
  exact (mul_assoc ..).symm.trans (congrArg (· * _) (mul_comm ..))

lemma removalHeavy_sum (h : Bool) (y : Bool → Ln x w → F) (t : Bool × Ln x w → F) :
    ∑ z, ∏ b, removalHeavy S h b z (y b) t = S.G h (removalCrossingWords y t) := by
  simp only [Fintype.prod_bool, removalHeavy, cond, sum_ind']
  rfl

def cls (c : Fin (x + 1)) (h : Bool) : Fin (x + 2) := cond h ⟨c, by omega⟩ ⟨x + 1 - c, by omega⟩
def shMask (c : Fin (x + 1)) (q : Bool × Fin (x + 2)) : F := ind (cls c q.1 = q.2)
def SharesVanishOffMask (m : Bool × Fin (x + 2) → F) (σ : HalfAxisShareIndex x w → F) : Prop := ∀ q : HalfAxisShareIndex x w, m (q.1, q.2.1) = 0 → σ q = 0
def shT (c : Fin (x + 1)) (q : Ln c w) : HalfAxisShareIndex x w := (true, ⟨cls c true, q⟩)
def shF (c : Fin (x + 1)) (q : Ln (x + 1 - c) w) : HalfAxisShareIndex x w := (false, ⟨cls c false, q⟩)

lemma sum_shares (c : Fin (x + 1)) (H : (Ln c w → F) → (Ln (x + 1 - c) w → F) → WeightRing) :
    ∑ σ : HalfAxisShareIndex x w → F, ind (SharesVanishOffMask (shMask c) σ) * H (fun q => σ (shT c q)) (fun q => σ (shF c q)) =
      ∑ f, ∑ t, H f t := by
  have inj : (Sum.elim (shT c) (shF c) : _ → HalfAxisShareIndex x w).Injective := by
    rintro (q | q) (q' | q') h
    · cases eq_of_heq (Sigma.mk.inj (Prod.mk.inj h).2).2; rfl
    · cases (Prod.mk.inj h).1
    · cases (Prod.mk.inj h).1
    · cases eq_of_heq (Sigma.mk.inj (Prod.mk.inj h).2).2; rfl
  have := sum_place 0 _ inj fun u => H (fun q => u (.inl q)) fun q => u (.inr q)
  rw [sum_sum_pi] at this
  refine Eq.trans (sum_congr rfl fun σ _ => congrArg (· * _) (ind_congr (forall_congr' ?_))) this
  rintro ⟨h, c', q⟩
  refine imp_congr_left (ind_zero_iff.trans (not_congr ⟨fun e => ?_, ?_⟩))
  · dsimp only at e
    subst e
    cases h
    exacts [⟨.inr q, rfl⟩, ⟨.inl q, rfl⟩]
  · rintro ⟨k | k, e⟩ <;> cases e <;> rfl
lemma sum_ind_dead_mul (r : WeightRing) : ∑ σ : HalfAxisShareIndex x w → F, ind (SharesVanishOffMask 0 σ) * r = r := by
  simp only [SharesVanishOffMask, Pi.zero_apply, forall_const, ← funext_iff, sum_ind']
lemma card_sh : card (HalfAxisShareIndex x w) ≤ 2 * ((x + 2) * ((x + 2) * w)) := by
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ ((sum_le_card_nsmul _ _ _ fun c _ => Nat.mul_le_mul_right w c.2.le).trans_eq (by simp))

def removalMask : Fin (x + 1) ⊕ Bool → (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F :=
  Sum.elim (fun c => Sum.elim (mask none fun _ : Unit => Fin.last x) (shMask c))
    fun h => Sum.elim (mask (some h) Fin.castSucc) 0
lemma elim_inj {A B : Type} {a a' : A → F} {b b' : B → F} (h : Sum.elim a b = Sum.elim a' b') : a = a' ∧ b = b' :=
  ⟨funext fun j => congrFun h (.inl j), funext fun j => congrFun h (.inr j)⟩
lemma removalMask_inj : (removalMask (x := x)).Injective := by
  rintro (c | h) (c' | h') k
  · have := ind_one_iff.1 ((congrFun (elim_inj k).2 (true, cls c true)).symm.trans (ind_pos rfl))
    exact congrArg _ (Fin.ext (congrArg Fin.val this).symm)
  · cases mask_state (elim_inj k).1
  · cases mask_state (elim_inj k).1
  · cases mask_state (elim_inj k).1; rfl

def removalHost (b : Bool) (u : (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F) (θ : (Bool ⊕ Fin (x + 1)) × Fin w → F)
    (y : Ln x w → F) (σ : HalfAxisShareIndex x w → F) (t : Bool × Ln x w → F) : WeightRing :=
  ind (AuxiliaryVanishing (fun j => u (.inl j)) θ) * ind (SharesVanishOffMask (fun j => u (.inr j)) σ) * pick removalMask u
    (Sum.elim (fun c => removalLight S c b (restrictedAuxiliaryPart (fun _ => Fin.last x) θ) y (fun q => σ (shT c q)) (fun q => σ (shF c q)) t)
      fun h => removalHeavy S h b (restrictedAuxiliaryPart Fin.castSucc θ) y t)

lemma removalHost_ne {b u θ y σ t} (h : removalHost S b u θ y σ t ≠ 0) :
    AuxiliaryVanishing (fun j => u (.inl j)) θ ∧ SharesVanishOffMask (fun j => u (.inr j)) σ ∧ ∃ m, u = removalMask m :=
  ⟨ind_ne (left_ne_zero_of_mul (left_ne_zero_of_mul h)), ind_ne (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
    pick_ne (right_ne_zero_of_mul h)⟩

variable (y : Bool → Ln x w → F) (σ : Bool → HalfAxisShareIndex x w → F) (t : Bool × Ln x w → F)
lemma removalHost_light (c) : ∑ θ, ∏ b, removalHost S b (removalMask (.inl c)) θ (y b) (σ b) t =
    (∏ b, ind (SharesVanishOffMask (shMask c) (σ b))) *
      ∑ θ, ∏ b, removalLight S c b θ (y b) (fun q => σ b (shT c q)) (fun q => σ b (shF c q)) t := by
  rw [← sum_ind_auxiliaryVanishing_mul_eq (R := Fin (x + 1)) none (e := fun _ : Unit => Fin.last x) fun _ _ _ => rfl, mul_sum]
  refine sum_congr rfl fun θ _ => ?_
  simp only [removalHost, pick_at removalMask_inj, prod_mul_distrib, prod_ind (X := Bool) fun _ => AuxiliaryVanishing _ θ, forall_const]
  exact (mul_assoc ..).trans (mul_left_comm ..)
lemma sum_prod_removalHost_heavy (h) : ∑ θ, ∏ b, removalHost S b (removalMask (.inr h)) θ (y b) (σ b) t =
    (∏ b, ind (SharesVanishOffMask 0 (σ b))) * S.G h (removalCrossingWords y t) := by
  rw [← removalHeavy_sum, ← sum_ind_auxiliaryVanishing_mul_eq (some h) (Fin.castSucc_injective x), mul_sum]
  refine sum_congr rfl fun θ _ => ?_
  simp only [removalHost, pick_at removalMask_inj, prod_mul_distrib, prod_ind (X := Bool) fun _ => AuxiliaryVanishing _ θ, forall_const]
  exact (mul_assoc ..).trans (mul_left_comm ..)

lemma removalHost_sum (m) : ∑ θ, ∑ σ, ∏ b, removalHost S b (removalMask m) θ (y b) σ t =
    m.elim (hat S.P · (removalCrossingWords y t)) (S.G · (removalCrossingWords y t)) := by
  rw [sum_comm]
  rcases m with c | h
  · simp only [removalHost_light S y (fun _ => _), prod_ind, forall_const]
    rw [sum_shares c fun f₁ t₁ => ∑ θ, ∏ b, removalLight S c b θ (y b) f₁ t₁ t, Sum.elim_inl, ← removalLight_sum]
    exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
  · simp only [sum_prod_removalHost_heavy S y (fun _ => _), prod_ind, forall_const, sum_ind_dead_mul, Sum.elim_inr]

abbrev removalSide (x w : ℕ) (h : Bool) : Bool × (Ln x w ⊕ HalfAxisShareIndex x w) ⊕ Bool × Ln x w → Bool :=
  Sum.elim (fun q => q.2.elim (fun _ => false) fun r => !q.1 && r.1 == h) fun q => q.1 == h

lemma cut_removalSide_dead (h : Bool) (m : Bool × Fin (x + 2) → F) :
    Cut (removalSide x w h) 0 fun Y => ∏ b, ind (SharesVanishOffMask m fun q => Y (.inl (b, .inr q))) :=
  ((Cut.prod fun b => Cut.prod fun q : HalfAxisShareIndex x w => cut_read (fun _ : Unit => .inl (b, .inr q)) _ (fun _ => rfl)
    fun u => ind (m (q.1, q.2.1) = 0 → u () = 0)).mono (by simp)).congr fun Y => by simp only [prod_ind, SharesVanishOffMask]

lemma cut_light (h : Bool) (c : Fin (x + 1)) : Cut (removalSide x w h) ((x + 1 - cls c h) * w + w) fun Y =>
    ∑ θ, ∏ b, removalLight S c b θ (fun q => Y (.inl (b, .inl q))) (fun q => Y (.inl (b, .inr (shT c q))))
      (fun q => Y (.inl (b, .inr (shF c q)))) fun q => Y (.inr q) := by
  refine (cut_words (b := (x + 1 - cls c h) * w) fun θ => ?_).mono (by simp)
  let P := fun v => S.P c v fun k => θ ((), k)
  have k2 := cut_read₃ (sd := removalSide x w h) (fun q => .inl (true, .inl q)) (fun q => .inl (true, .inr (shT c q)))
    (fun q => .inl (true, .inr (shF c q))) false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (P 2)
  cases h
  · have k1 := fun f₀ => cut_read₂ (sd := removalSide x w false) (fun q => .inr (false, q))
      (fun q => .inl (false, .inr (shF c q))) true (fun _ => rfl) (fun _ => rfl) fun X t₁ => P 1 X f₀ t₁
    have k03 := fun f₀ => cut_read₃ (sd := removalSide x w false) (fun q => .inl (false, .inl q))
      (fun q => .inr (true, q)) (fun q => .inl (false, .inr (shT c q))) false (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) fun X₀ X₃ f₁ => ∑ t₀, P 0 X₀ f₀ t₀ * P 3 X₃ f₁ t₀
    refine ((k2.mul (cut_words fun f₀ => (k1 f₀).mul (k03 f₀))).mono (le_of_eq ?_)).congr fun Y => ?_
    · simp [cls, Nat.cast_sub c.2.le]
    · refine (Fintype.prod_bool _).trans (congrArg₂ _ rfl (sum_congr rfl fun f₀ _ => ?_))
      rw [mul_sum]
      exact sum_congr rfl fun t₀ _ => (mul_assoc ..).trans (mul_left_comm ..)
  · have k3 := fun t₀ => cut_read₂ (sd := removalSide x w true) (fun q => .inr (true, q))
      (fun q => .inl (false, .inr (shT c q))) true (fun _ => rfl) (fun _ => rfl) fun X f₁ => P 3 X f₁ t₀
    have k01 := fun t₀ => cut_read₃ (sd := removalSide x w true) (fun q => .inl (false, .inl q))
      (fun q => .inr (false, q)) (fun q => .inl (false, .inr (shF c q))) false (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) fun X₀ X₁ t₁ => ∑ f₀, P 0 X₀ f₀ t₀ * P 1 X₁ f₀ t₁
    refine ((k2.mul (cut_words fun t₀ => (k01 t₀).mul (k3 t₀))).mono (le_of_eq ?_)).congr fun Y => ?_
    · simp [cls, Nat.cast_sub c.2.le]
    · exact (Fintype.prod_bool _).trans (congrArg₂ _ rfl (sum_comm.trans (sum_congr rfl fun t₀ _ => (sum_mul ..).symm)))

lemma cut_removalSide_heavy (h : Bool) (G : (Fin 4 → Ln x w → F) → WeightRing) : Cut (removalSide x w h) (x * w) fun Y =>
    G (removalCrossingWords (fun b q => Y (.inl (b, .inl q))) fun q => Y (.inr q)) := by
  have k := fun (T : (Ln x w → F) → (Bool × Ln x w → F) → (Ln x w → F) → WeightRing) =>
    (cut_send (sd := removalSide x w h) (fun q => .inr (h, q)) true (fun _ => by simp) fun u =>
      cut_read₂ (fun q : Bool × Ln x w => .inl (q.1, .inl q.2)) (fun q => .inr (!h, q)) false (fun _ => rfl)
        (fun _ => by simp) (T u)).mono (b' := x * w) (by simp)
  cases h
  · exact k fun u y v => G ![fun q => y (false, q), u, fun q => y (true, q), v]
  · exact k fun u y v => G ![fun q => y (false, q), v, fun q => y (true, q), u]

lemma gn_removalHost [Nonempty ι] (hs : w ≤ s) (b : Bool) {u : (ι → F) → (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F}
    {θ : (ι → F) → (Bool ⊕ Fin (x + 1)) × Fin w → F} {y : (ι → F) → Ln x w → F} {σ : (ι → F) → HalfAxisShareIndex x w → F}
    {t : (ι → F) → Bool × Ln x w → F} (hu : ∀ k, Lit (u · k)) (hθ : ∀ k, Lit (θ · k)) (hy : ∀ k, Lit (y · k))
    (hσ : ∀ k, Lit (σ · k)) (ht : ∀ k, Lit (t · k)) :
    IsNormBoundedNet D i (1000 * (x + 2) ^ 2 * (s + 1)) fun z => removalHost S b (u z) (θ z) (y z) (σ z) (t z) := by
  refine (((isNormBoundedNet_ind_auxiliaryVanishing (fun j => hu (.inl j)) hθ).mul (IsNormBoundedNet.test (isPlainNet_forall fun q : HalfAxisShareIndex x w =>
    isPlainNet_one_ind (hu (.inr (q.1, q.2.1))) (hσ q) (hσ q) fun a b _ => a = 0 → b = 0))).mul
    (gadgetNet_pick (s := (x + 4) * s) hu ?_)).mono ?_ fun _ => rfl
  · rintro (c | h) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    exacts [gn_removalLight S hs c b (fun _ => hθ _) hy (fun _ => hσ _) (fun _ => hσ _) ht,
      gn_removalHeavy S hs h b (fun _ => hθ _) hy ht]
  · have h1 := (card_sh (x := x) (w := w)).trans (by gcongr : _ ≤ 2 * ((x + 2) * ((x + 2) * s)))
    have h2 := Nat.mul_le_mul_left (2 + (x + 1)) hs
    generalize card (HalfAxisShareIndex x w) = n at h1 ⊢
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.zero_le (x * s), Nat.zero_le (x * x * s), Nat.zero_le (x * x)]

lemma wt_shMask (c : Fin (x + 1)) (h : Bool) : wt (fun c' => shMask c (h, c')) ≤ 1 := by
  simp [wt, shMask, ind_one_iff, filter_eq]

private lemma removalLight_true {c θ y f₁ t₁ t} :
    removalLight S c true θ y f₁ t₁ t = S.P c 2 (fun k => θ ((), k)) y f₁ t₁ := (rfl)
private lemma removalHeavy_true {h z y t} : removalHeavy S h true z y t = ind (z = y) := (rfl)
private lemma removalHost_true {u θ y σ t t'} : removalHost S true u θ y σ t = removalHost S true u θ y σ t' := by
  simp only [removalHost, removalLight_true, removalHeavy_true]

include S in
theorem rem_of_sq (hs : w ≤ s) : WireRemoval D i p x w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  have net := fun b => gn_removalHost S hs b (ι := (_ ⊕ _) ⊕ (_ ⊕ _) ⊕ _) (u := fun z j => z (.inl (.inl j)))
    (θ := fun z j => z (.inl (.inr j))) (y := fun z j => z (.inr (.inl (.inl j))))
    (σ := fun z j => z (.inr (.inl (.inr j)))) (t := fun z j => z (.inr (.inr j))) (fun _ => .var _) (fun _ => .var _)
    (fun _ => .var _) (fun _ => .var _) fun _ => .var _
  refine ⟨_, fun b => (net b).1, fun b => (net b).2, fun u y t t' => ?_, fun b a m θ y σ t h => ?_, fun y t => ?_,
    fun h a m => ?_⟩
  · exact removalHost_true S
  · obtain ⟨h1, h2, n, e⟩ := removalHost_ne S (u := Sum.elim a m) (θ := θ) (σ := σ) h
    refine ⟨fun j k q => h1 (j, k) (.inl q), fun h c k => h2 (h, ⟨c, k⟩), ?_⟩
    rcases n with c | h <;> obtain ⟨rfl, rfl⟩ := elim_inj e
    · simp [wt_shMask, hv_mask_none, wt_mask none fun (_ _ : Unit) _ => rfl]
    · refine ⟨fun _ => by simp [wt], ?_⟩
      simp [wt_mask _ (Fin.castSucc_injective x), hv_mask_some]
  · have := S.tri (removalCrossingWords y t)
    convert this using 1
    · simp [removalCrossingWords, funext_iff]
    · funext st
      simp only [Sum.elim_inl, Sum.elim_inr, mul_sum (s := univ (α := Bool × Fin (x + 2) → F))]
      refine (sum_sum_pi fun u => ind (StOf (fun j => u (.inl j)) st) *
        ∑ θ, ∑ σ, ∏ b, removalHost S b u θ (y b) σ t).symm.trans ?_
      rw [sum_masks removalMask_inj fun u h => ?_]
      · simp only [removalHost_sum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
        simp only [removalMask, Sum.elim_inl, Sum.elim_inr, stOf_mask, sum_state]
      · obtain ⟨θ, -, k⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
        obtain ⟨σ, -, k⟩ := exists_ne_zero_of_sum_ne_zero k
        exact (removalHost_ne S fun q => k (prod_eq_zero (mem_univ false) q)).2.2
  · simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases q : ∃ n, Sum.elim a m = removalMask n
    swap
    · refine Cut.zero.congr fun Y => by_contra fun k => q ?_
      obtain ⟨θ, -, k⟩ := exists_ne_zero_of_sum_ne_zero k
      exact (removalHost_ne S fun q => k (prod_eq_zero (mem_univ false) q)).2.2
    obtain ⟨c | h', e⟩ := q <;> obtain ⟨rfl, rfl⟩ := elim_inj e
    · refine (((cut_removalSide_dead h _).mul (cut_light S h c)).mono (le_of_eq ?_)).congr fun Y => removalHost_light S ..
      simp only [shMask, ind_one_iff, sum_ite_eq, mem_univ, ite_true]
      ring
    · refine (((cut_removalSide_dead h _).mul (cut_removalSide_heavy h (S.G h'))).mono ?_).congr fun Y => sum_prod_removalHost_heavy S ..
      simp

end
end AbcFoundations.Diagonal.RemovalExchange
