module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.InstanceStep.HalfAxisCut

@[expose] public section

namespace AbcFoundations.Diagonal.InstanceStep
open Finset SortingNetworks Classical
open W (F)
open Comp (Lit)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

abbrev InstanceFlagPlace (J : Type) (x : ℕ) := J ⊕ TransferKind₂ x × J × Bool
abbrev A1 (J : Type) (x w : ℕ) := J × (MaskAndAuxiliaryIndex x w ⊕ HalfAxisShareIndex x w) ⊕ Bool × InstanceFlagPlace J x
abbrev A2 (J T : Type) (x w : ℕ) := TransferKind₂ x × TransferAuxiliaryIndex J T x w ⊕ Bool × InstanceFlagPlace J x
abbrev InstanceBitIndex (J Kt T : Type) (x w : ℕ) := (InstanceVariable J Kt x w ⊕ A1 J x w) ⊕ A2 J T x w
abbrev NewPairCheckItem (J : Type) (x : ℕ) := Option (AuxiliarySlotIndex x) × J ⊕ TransferKind₂ x × J × TSl (x + 1)
abbrev TermLabelBitIndex (J Kt : Type) (x : ℕ) :=
  (J × (Bool ⊕ Kt) ⊕ J × MaskIndex x) ⊕ TransferKind₂ x × J × TSl (x + 1) ⊕ Bool × InstanceFlagPlace J x ⊕ Bool × InstanceFlagPlace J x

variable {x w D i s u m : ℕ} {p : UseSizes} {J Kt T T' : Type} [Fintype J] [Fintype Kt] [Fintype T] [Fintype T']
  (A : RemovalHostPair x w) (Lc : Trs J Kt T x w) (et : Kt ↪ T) (em : MaskIndex x ↪ Fin w) (e : (Option (AuxiliarySlotIndex x) ⊕ TransferKind₂ x) ⊕ T ↪ T')

def fl1 (c : J → Bool ⊕ Kt → F) (m : J → MaskIndex x → F) (q : Bool × InstanceFlagPlace J x) : F :=
  q.2.elim (fun j => m j (.inl (.inl q.1)) * c j (.inl false)) fun _ => 0
def fl2 (Y : TransferKind₂ x → TransferAuxiliaryIndex J T x w → F) (q : Bool × InstanceFlagPlace J x) : F :=
  q.2.elim (fun _ => 0) fun r => Y r.1 ((r.2.1, .inl (r.2.2, q.1)), .inl (.inl true)) *
    Y r.1 ((r.2.1, .inl (r.2.2, q.1)), .inl (.inl false))
def ok1 (z : InstanceVariable J Kt x w → F) (a : A1 J x w → F) : WeightRing :=
  ind ((fun q => a (.inr q)) = fl1 (fun j k => z (.inl (j, .inl k))) fun j k => a (.inl (j, .inl (.inl k))))
def FirstExpansionTerm (z : InstanceVariable J Kt x w → F) (a : A1 J x w → F) : WeightRing :=
  ok1 z a * F1 A (fun j k => z (.inl (j, .inl k))) (fun j k => z (.inl (j, .inr k)))
    (fun j q => z (.inr (q.1, j, q.2))) fun j k => a (.inl (j, k))
def LL (z : InstanceBitIndex J Kt T x w → F) : WeightRing :=
  ind ((fun q => z (.inr (.inr q))) = fl2 fun κ k => z (.inr (.inl (κ, k)))) *
    (ok1 (fun k => z (.inl (.inl k))) (fun k => z (.inl (.inr k))) *
      Net A Lc (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inl (.inl (j, .inr k)))))
        (fun j q => z (.inl (.inl (.inr (q.1, j, q.2))))) (fun j k => z (.inl (.inr (.inl (j, .inl k)))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) fun κ k => z (.inr (.inl (κ, k))))
def auxiliaryItems (z : InstanceBitIndex J Kt T x w → F) (q : NewPairCheckItem J x × ((Bool ⊕ T) ⊕ Fin w)) : F :=
  q.1.elim (fun o => ar et em (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
    (fun j k => z (.inl (.inr (.inl (j, .inl k))))) o.1 (o.2, q.2)) fun κ => z (.inr (.inl (κ.1, κ.2, q.2)))
def rr (z : InstanceBitIndex J Kt T x w → F) : NewPairCheckItem J x × ((Bool ⊕ T') ⊕ Fin w) → F :=
  merge e (Sum.map Prod.fst Prod.fst) (auxiliaryItems et em z)
def nmI : TermLabelBitIndex J Kt x → InstanceBitIndex J Kt T x w :=
  Sum.elim (Sum.elim (fun q => .inl (.inl (.inl (q.1, .inl q.2)))) fun q => .inl (.inr (.inl (q.1, .inl (.inl q.2)))))
    (Sum.elim (fun q => .inr (.inl (q.1, q.2, .inl (.inl true))))
      (Sum.elim (fun q => .inl (.inr (.inr q))) fun q => .inr (.inr q)))

lemma pairCheck_rr_eq (z : InstanceBitIndex J Kt T x w → F) : PairCheckIndicator (rr et em e z) = AuxiliaryPairCheckWeight et em (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
    (fun j k => z (.inl (.inr (.inl (j, .inl k))))) fun κ k => z (.inr (.inl (κ, k))) := pairCheckIndicator_merge_sum e _

lemma weight_firstFlags (c : J → Bool ⊕ Kt → F) (m : J → MaskIndex x → F) (b : Bool) :
    wt (fun j => fl1 c m (b, j)) = wt fun j => m j (.inl (.inl b)) * c j (.inl false) := by
  rw [wt_sum]; exact congrArg (_ + ·) wt_zero
lemma weight_secondFlags (Y : TransferKind₂ x → TransferAuxiliaryIndex J T x w → F) (b : Bool) : wt (fun j => fl2 Y (b, j)) = ∑ κ, trN (Y κ) b := by
  have k : ∀ a b : F, a * b = 1 ↔ a = 1 ∧ b = 1 := by decide
  rw [wt_sum, wt_prod]
  simp only [fl2, Sum.elim_inl, Sum.elim_inr, wt_zero, zero_add]
  simp only [wt, trN, k]

variable {A}
lemma first_expansion_with_flags (h0 : IsBlindIndependentOfFaces A) (h1 : Supp A) (h2 : ThreePartCondition A D i p) :
    Exp D i p (card J) 0 (fun z : InstanceVariable J Kt x w → F => PairCheckIndicator (fun j => z (.inl j)) *
      ind (∀ j, z (.inr (false, j)) = z (.inr (true, j)))) (FirstExpansionTerm A) fun _ a c => wt fun j => a (.inr (c, j)) := by
  refine exp_flags (f' := fun (z : InstanceVariable J Kt x w → F) v => F1 A (fun j k => z (.inl (j, .inl k)))
    (fun j k => z (.inl (j, .inr k))) (fun j q => z (.inr (q.1, j, q.2))) fun j k => v (j, k))
    (g := fun (z : InstanceVariable J Kt x w → F) v => fl1 (fun j k => z (.inl (j, .inl k))) fun j k => v (j, .inl (.inl k)))
    (exp_pt fun z => ?_)
  refine (exp_one h0 h1 h2 (fun j k => z (.inl (j, .inl k))) (fun j k => z (.inl (j, .inr k)))
    fun j q => z (.inr (q.1, j, q.2))).congr (fun _ => ?_) fun _ k => ?_
  · simp only [FacesEqualIndicator, prod_ind, Prod.forall (α := J)]; rfl
  · simp only [weight_firstFlags]
    exact sum_curry fun v : J → MaskAndAuxiliaryIndex x w ⊕ HalfAxisShareIndex x w → F =>
      ind ((fun b => wt fun j => v j (flag b) * z (.inl (j, .inl (.inl false)))) = k) * F1 A _ _ _ v

lemma second_expansion_with_flags (h1 : Supp A) (hA : ∀ b y, VariablesInRange i (i + 1) (A b y) ∧ nrm D (A b y) ≤ 2 ^ (2 * s))
    (h3 : TrExp Lc D (i + 1) p u m) :
    Exp D (i + 1) p (card (TransferKind₂ x) * u) (card J * (2 * s) + card (TransferKind₂ x) * m)
      (fun z : (InstanceVariable J Kt x w → F) × (A1 J x w → F) => FirstExpansionTerm A z.1 z.2)
      (fun z a => LL A Lc (Sum.elim (Sum.elim z.1 z.2) a) * PairCheckIndicator (rr et em e (Sum.elim (Sum.elim z.1 z.2) a)))
      fun _ a c => wt fun j => a (.inr (c, j)) := by
  simp only [LL, pairCheck_rr_eq, mul_assoc]
  refine exp_flags (f' := fun (z : (InstanceVariable J Kt x w → F) × (A1 J x w → F)) (Y : TransferKind₂ x × TransferAuxiliaryIndex J T x w → F) => ok1 z.1 z.2 *
    (Net A Lc (fun j k => z.1 (.inl (j, .inl k))) (fun j k => z.1 (.inl (j, .inr k)))
      (fun j q => z.1 (.inr (q.1, j, q.2))) (fun j k => z.2 (.inl (j, .inl k))) (fun j k => z.2 (.inl (j, .inr k)))
      (fun κ k => Y (κ, k)) * AuxiliaryPairCheckWeight et em (fun j k => z.1 (.inl (j, .inl k))) (fun j k => z.2 (.inl (j, .inl k)))
      fun κ k => Y (κ, k))) (g := fun _ Y => fl2 fun κ k => Y (κ, k)) (exp_pt fun z => ?_)
  refine ((exp_mul (m' := 0) (exp_two Lc et em h1 hA h3 fun j k => z.2 (.inl (j, k))) (fun _ => ok1 z.1 z.2)
    (fun _ => (IsSignOrZero.ind _).ep) fun _ => by simpa [ok1] using nrm_ind_le _).mono le_rfl (zero_add _).le).congr
    (fun _ => rfl) fun _ k => ?_
  simp only [weight_secondFlags]
  exact sum_curry fun Y : TransferKind₂ x → TransferAuxiliaryIndex J T x w → F => ind ((fun b => ∑ κ, trN (Y κ) b) = k) *
    (ok1 z.1 z.2 * (Net A Lc _ _ _ _ _ Y * AuxiliaryPairCheckWeight et em _ _ Y))

lemma name_fixes (z z' : InstanceBitIndex J Kt T x w → F) (h : (fun q => z (nmI q)) = fun q => z' (nmI q)) :
    (∀ j, rr et em e z (j, .inl (.inl true)) = rr et em e z' (j, .inl (.inl true))) ∧
    ∀ c j, z (.inl (.inr (.inr (c, j)))) = z' (.inl (.inr (.inr (c, j)))) ∧
      z (.inr (.inr (c, j))) = z' (.inr (.inr (c, j))) := by
  have h := congrFun h
  refine ⟨?_, fun c j => ⟨h (.inr (.inr (.inl (c, j)))), h (.inr (.inr (.inr (c, j))))⟩⟩
  rintro (⟨_ | r, j⟩ | q)
  exacts [h (.inl (.inl (j, .inl true))), h (.inl (.inr (j, .inl r))), h (.inr (.inl q))]

end
end AbcFoundations.Diagonal.InstanceStep
