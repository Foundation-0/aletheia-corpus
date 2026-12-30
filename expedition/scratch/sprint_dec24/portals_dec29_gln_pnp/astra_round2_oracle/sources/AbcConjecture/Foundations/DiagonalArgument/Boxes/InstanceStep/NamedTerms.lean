module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.InstanceStep.Layout

@[expose] public section

namespace AbcFoundations.Diagonal.InstanceStep
open Finset SortingNetworks Classical
open W (F)
open Comp (Lit)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w : ℕ} {γ : ℝ} {J Kt T T' : Type} [Fintype J] [Fintype Kt] [Fintype T] [Fintype T']
  {A : RemovalHostPair x w} (Lc : Trs J Kt T x w) (et : Kt ↪ T) (em : MaskIndex x ↪ Fin w) (e : (Option (AuxiliarySlotIndex x) ⊕ TransferKind₂ x) ⊕ T ↪ T')

def TrRole : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ Kt) → F), IsValidPairControl (fun j k => c (j, k)) →
  ∃ ρ : J × Bool × Bool → F, ∀ z y, Lc κ (Sum.elim (Sum.elim c z) y) * PairCheckIndicator y ≠ 0 →
    ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r

def mk1 (m : J → MaskIndex x → F) (θ : J → AuxiliarySlotIndex x × Fin w → F) (σ : J × HalfAxisShareIndex x w → F) (f : Bool × InstanceFlagPlace J x → F) : A1 J x w → F :=
  Sum.elim (fun q => Sum.elim (Sum.elim (m q.1) (θ q.1)) (fun k => σ (q.1, k)) q.2) f
def mk2 (Y : TransferKind₂ x → TransferAuxiliaryIndex J T x w → F) (f : Bool × InstanceFlagPlace J x → F) : A2 J T x w → F := Sum.elim (fun q => Y q.1 q.2) f

lemma sum_firstExpansion_eq_iterated_sum (G : (A1 J x w → F) → WeightRing) : ∑ a, G a = ∑ m, ∑ σ, ∑ θ, ∑ f, G (mk1 m θ σ f) := by
  rw [sum_sumElim₂]
  refine (sum_curry fun v : J → MaskAndAuxiliaryIndex x w ⊕ HalfAxisShareIndex x w → F => ∑ f, G (Sum.elim (fun q => v q.1 q.2) f)).trans ?_
  rw [sum_sum_fun, sum_sum_fun]
  refine sum_congr rfl fun m _ => sum_comm.trans ?_
  exact (sum_curry fun σ : J → HalfAxisShareIndex x w → F => ∑ θ, ∑ f, G (mk1 m θ (fun q => σ q.1 q.2) f)).symm
lemma sum_secondExpansion_eq_iterated_sum (G : (A2 J T x w → F) → WeightRing) : ∑ a, G a = ∑ Y, ∑ f, G (mk2 Y f) := by
  rw [sum_sumElim₂]
  exact sum_curry fun Y : TransferKind₂ x → TransferAuxiliaryIndex J T x w → F => ∑ f, G (mk2 Y f)

lemma term_eq (h1 : Supp A) (z : InstanceBitIndex J Kt T x w → F) : LL A Lc z * PairCheckIndicator (rr et em e z) =
    ind ((fun q => z (.inr (.inr q))) = fl2 fun κ k => z (.inr (.inl (κ, k)))) *
    (ok1 (fun k => z (.inl (.inl k))) (fun k => z (.inl (.inr k))) *
    (ind (IsValidPairControl (fun j k => z (.inl (.inl (.inl (j, .inl k))))) ∧ ∀ j, (fun k => z (.inl (.inr (.inl (j, .inl k))))) =
        fun k => z (.inl (.inr (.inl (mate (fun j k => z (.inl (.inl (.inl (j, .inl k))))) j, .inl k))))) *
      Phi A (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inl (.inl (j, .inr k)))))
        (fun j q => z (.inl (.inl (.inr (q.1, j, q.2))))) (fun j k => z (.inl (.inr (.inl (j, .inl k)))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) *
      ∏ κ, tr Lc (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inr (.inl (j, .inl (.inl k))))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) κ (fun k => z (.inr (.inl (κ, k)))) *
        PairCheckIndicator fun k => z (.inr (.inl (κ, k))))) := by
  rw [LL, pairCheck_rr_eq, mul_assoc, mul_assoc, net_mul_eq_ind_mul_prod_transfer Lc et em h1]

structure IsSurvivingTerm (c : J → Bool ⊕ Kt → F) (m : J → MaskIndex x → F) (Y : TransferKind₂ x → TransferAuxiliaryIndex J T x w → F) (f₁ f₂ : Bool × InstanceFlagPlace J x → F) :
    Prop where
  vd : IsValidPairControl c
  ok : ∀ j, IsAdmissibleMask (c j (.inl true)) (m j)
  eq : ∀ j, m j = m (mate c j)
  one : f₁ = fl1 c m
  two : f₂ = fl2 Y
  tr : ∃ σ, ∀ κ, tr Lc c m σ κ (Y κ) * PairCheckIndicator (Y κ) ≠ 0

lemma surviving_of_ne_zero (h1 : Supp A) {z : InstanceBitIndex J Kt T x w → F} (h : LL A Lc z * PairCheckIndicator (rr et em e z) ≠ 0) :
    IsSurvivingTerm Lc (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inr (.inl (j, .inl (.inl k))))))
      (fun κ k => z (.inr (.inl (κ, k)))) (fun q => z (.inl (.inr (.inr q)))) fun q => z (.inr (.inr q)) := by
  simp only [term_eq Lc et em e h1, mul_ne_zero_iff] at h
  obtain ⟨a, b, ⟨c, d⟩, f⟩ := h
  exact ⟨(ind_ne c).1, fun j => (Phi_supp h1 d j).1, fun j => funext fun k => congrFun ((ind_ne c).2 j) (.inl k),
    ind_ne b, ind_ne a, _, fun κ => prod_ne_zero_iff.1 f κ (mem_univ _)⟩

lemma IsSurvivingTerm.secondFlags_eq (h4 : TrRole Lc) {c : J → Bool ⊕ Kt → F} {m : J → MaskIndex x → F} {Y Y' : TransferKind₂ x → TransferAuxiliaryIndex J T x w → F}
    {f₁ f₂} (h : IsSurvivingTerm Lc c m Y f₁ f₂) {σ} (h' : ∀ κ, InstanceStep.tr Lc c m σ κ (Y' κ) * PairCheckIndicator (Y' κ) ≠ 0)
    (a : ∀ κ j, Y' κ (j, .inl (.inl true)) = Y κ (j, .inl (.inl true))) : f₂ = fl2 Y' := by
  obtain ⟨σ₀, h₀⟩ := h.tr
  rw [h.two]
  ext ⟨b, j | ⟨κ, j, s⟩⟩
  · rfl
  obtain ⟨ρ, hρ⟩ := h4 κ.2 _ (ck_mate_iff_of_mask (L := Unit) (mate_inv c h.vd) h.ok h.eq κ).1
  exact congrArg₂ (· * ·) (a ..).symm ((hρ _ _ (h₀ κ) (j, s, b)).trans (hρ _ _ (h' κ) (j, s, b)).symm)

lemma name_sum (h1 : Supp A) (h4 : TrRole Lc) {z₀ : InstanceBitIndex J Kt T x w → F} (h : LL A Lc z₀ * PairCheckIndicator (rr et em e z₀) ≠ 0)
    (z : InstanceVariable J Kt x w → F) :
    ∑ a₁, ∑ a₂, ind ((fun q => Sum.elim (Sum.elim z a₁) a₂ (nmI q)) = fun q => z₀ (nmI q)) *
      (LL A Lc (Sum.elim (Sum.elim z a₁) a₂) * PairCheckIndicator (rr et em e (Sum.elim (Sum.elim z a₁) a₂))) =
    ind ((fun j k => z (.inl (j, .inl k))) = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) *
      Core A Lc (fun j k => z₀ (.inl (.inl (.inl (j, .inl k)))))
        (fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k))))))
        (fun κ j => z₀ (.inr (.inl (κ, j, .inl (.inl true))))) z := by
  have L := surviving_of_ne_zero Lc et em e h1 h
  have nm : ∀ m θ σ f₁ (Y : TransferKind₂ x → TransferAuxiliaryIndex J T x w → F) f₂,
      ((fun q => Sum.elim (Sum.elim z (mk1 m θ σ f₁)) (mk2 Y f₂) (nmI q)) = fun q => z₀ (nmI q)) ↔
      (f₂ = fun q => z₀ (.inr (.inr q))) ∧ (f₁ = fun q => z₀ (.inl (.inr (.inr q)))) ∧
      (m = fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k)))))) ∧
      ((fun j k => z (.inl (j, .inl k))) = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) ∧
      ∀ κ j, Y κ (j, .inl (.inl true)) = z₀ (.inr (.inl (κ, j, .inl (.inl true)))) := fun m θ σ f₁ Y f₂ => by
    simp only [funext_iff, Sum.forall (α := _ ⊕ J × MaskIndex x), Sum.forall (α := J × _), Sum.forall (α := TransferKind₂ x × _),
      Sum.forall (α := Bool × InstanceFlagPlace J x), Prod.forall (α := J), Prod.forall (α := TransferKind₂ x), nmI, mk1, mk2, Sum.elim_inl,
      Sum.elim_inr]
    tauto
  simp only [sum_firstExpansion_eq_iterated_sum, sum_secondExpansion_eq_iterated_sum, nm]
  simp only [term_eq Lc et em e h1, Sum.elim_inl, Sum.elim_inr, mk1, mk2, ok1]
  generalize (fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) = c at L ⊢
  generalize (fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k)))))) = m at L ⊢
  generalize (fun q => z₀ (.inl (.inr (.inr q)))) = f₁ at L ⊢
  generalize (fun q => z₀ (.inr (.inr q))) = f₂ at L ⊢
  by_cases hc : (fun j k => z (.inl (j, .inl k))) = c
  swap
  · simp only [hc, false_and, and_false, ind_false, zero_mul, sum_const_zero]
  simp only [hc, ← ind_mul, mul_assoc, ← mul_sum, sum_ind', ind_true, one_mul, Core]
  refine sum_congr rfl fun σ _ => ?_
  rw [← sum_pi_prod, sum_mul_sum]
  refine sum_congr rfl fun θ _ => sum_congr rfl fun Y _ => ?_
  have e1 : (∀ j, Sum.elim (m j) (θ j) = Sum.elim (m (mate c j)) (θ (mate c j))) ↔ ∀ j, θ j = θ (mate c j) :=
    forall_congr' fun j => Sum.elim_eq_iff.trans (and_iff_right (L.eq j))
  rw [prod_mul_distrib (f := fun _ => ind _), prod_ind, ind_pos L.one, ind_pos L.vd, ind_congr e1]
  by_cases a : ∀ κ j, Y κ (j, .inl (.inl true)) = z₀ (.inr (.inl (κ, j, .inl (.inl true))))
  swap
  · simp only [ind_neg a, zero_mul, mul_zero]
  by_cases n : ∏ κ, tr Lc c m (fun j k => σ (j, k)) κ (Y κ) * PairCheckIndicator (Y κ) = 0
  · simp only [n, mul_zero]
  rw [ind_pos (L.secondFlags_eq Lc h4 (fun κ => prod_ne_zero_iff.1 n κ (mem_univ _)) a)]
  ring

lemma name_cut (h0 : IsBlindIndependentOfFaces A) (h1 : Supp A) (h2 : HalfAxisCutCondition A) (h3 : TrCut Lc γ) (h4 : TrRole Lc) (ν : TermLabelBitIndex J Kt x → F)
    (h : Bool) : Cut (Sum.elim (fun _ => false) fun q : Bool × J × Ln x w => q.1 == h)
      (card J * (x * w) + 3 * card J * w + (x + 2) * γ + ∑ κ, gain x w fun j => ν (.inr (.inl ((h, κ), j))))
      fun z : InstanceVariable J Kt x w → F => ∑ a₁, ∑ a₂, ind ((fun q => Sum.elim (Sum.elim z a₁) a₂ (nmI q)) = ν) *
        (LL A Lc (Sum.elim (Sum.elim z a₁) a₂) * PairCheckIndicator (rr et em e (Sum.elim (Sum.elim z a₁) a₂))) := by
  by_cases n : ∃ z₀ : InstanceBitIndex J Kt T x w → F, (fun q => z₀ (nmI q)) = ν ∧ LL A Lc z₀ * PairCheckIndicator (rr et em e z₀) ≠ 0
  swap
  · refine Cut.zero.congr fun z => sum_eq_zero fun a₁ _ => sum_eq_zero fun a₂ _ => by_contra fun o => ?_
    exact n ⟨_, ind_ne (left_ne_zero_of_mul o), right_ne_zero_of_mul o⟩
  obtain ⟨z₀, rfl, n⟩ := n
  have L := surviving_of_ne_zero Lc et em e h1 n
  have loc : Cut (Sum.elim (fun _ => false) fun q : Bool × J × Ln x w => q.1 == h) 0 fun z : InstanceVariable J Kt x w → F =>
      ind ((fun j k => z (.inl (j, .inl k))) = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) :=
    Cut.loc false fun y y' o => by simp only [fun i => o (.inl i) rfl]
  exact ((loc.mul (cut_core h0 h2 h3 L.vd L.ok L.eq (fun κ j => z₀ (.inr (.inl (κ, j, .inl (.inl true))))) h)).mono
    (zero_add _).le).congr (name_sum Lc et em e h1 h4 n)

end
end AbcFoundations.Diagonal.InstanceStep
