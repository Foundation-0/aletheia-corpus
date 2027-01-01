import Erdos1183.TreeCompact
import Erdos1183.TerminalRunIncoming

/-! Apply the incoming form of the terminal band bound to an arbitrary
selected block. Its scope is exactly the translated product of the
active order and the restricted incoming order. -/

namespace Erdos1183.Tree.Incoming
open Finset Terminal Terminal.Run Terminal.Giant
open scoped Classical BigOperators
noncomputable section

variable {α β : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    [PartialOrder β] [Fintype β] [DecidableEq β]
    {wt : α → ℕ} {cw : β → ℕ} {S : Finset ℕ} {a b d h i k p r x : ℕ}
    {C : Cuts} {W : Finset (Finset β)} {ok : ℕ → Prop}

def Permitted (C : Cuts) (wt : α → ℕ) (cw : β → ℕ) (h k i r p : ℕ) :=
  ∀ (J : Extension α) (W : Finset (Finset β)),
    C.incomingBill J wt (sourceBands W cw h) k r i ≤ p

theorem permit {ι γ : Type*} [Fintype ι] {key : ℤ → γ} {M : ℤ}
    {U : Erdos1183.Angle.Frame ι M key} {σ : Scope} {R : Plan}
    {A : ℕ}
    (H : BandInputs R σ C i h wt cw U S a A)
    (hk : 3*R.base ≤ k) (hr : R.err ≤ r)
    (hs : ((σ.N+weight cw univ:ℕ):ℤ) ≤ M*σ.N) (hh : 0 < h) (hi : i ∈ C.bands)
    (hp : σ.bill (R.charge σ) (Fintype.card ι) R.gain ≤ p) :
    Permitted C wt cw h k i r p :=
  fun J V => (H.source_bill hk hr hs J hh hi V).trans hp

structure Approval (wt : α → ℕ) (cw : β → ℕ) (h d a : ℕ) (S : Finset ℕ) (x : ℕ) where
  cuts : Cuts
  err : ℕ → ℕ
  cost : ℕ → ℕ
  k : ℕ
  bands : ∀ e, 0 < e → e ≤ d → ∀ b, row b e h ⊆ S → Nat.log 2 e ∈ cuts.bands
  allowed : ∀ i ∈ cuts.bands, Permitted cuts wt cw h k i (err i) (cost i)
  total : (∑ i ∈ cuts.bands, cost i) + (∑ i ∈ cuts.bands, cuts.size (weight wt univ) i*err i)
           + (cuts.gap+1)*(k*weight wt univ) ≤ x*(weight wt univ+1)

omit [Fintype β] in
theorem Approval.bound (t : Approval wt cw h d a S x)
    (hs : ∀ I, IsIdeal I → a+weight cw I ∈ S)
    (hw : ∀ I ∈ W, ∃ e, 0 < e ∧ e ≤ d ∧ Rich cw e h I) :
    W.card * (ideals α).card ≤ x*(weight wt univ+1) := by
  let J : Extension α := (extension_exists _).some
  apply le_trans _ t.total
  refine incoming_of_bands (cw := cw) (h := h) J wt t.err t.cost ?_
    (fun i hi => t.allowed i hi J W)
  intro I hi
  obtain ⟨e,he,hd,G,hp,hc⟩ := hw _ hi
  exact ⟨e,he,⟨G,hp,hc⟩,t.bands _ he hd _ (hp.cube.row_shift hs hc)⟩



namespace Block
variable (D : Block cw W ok h)

omit [Fintype α] [DecidableEq α] in
theorem combined_support (hs : ∀ I J, IsIdeal I → IsIdeal J → a+weight cw J+weight wt I ∈ S) :
    ∀ I, IsIdeal I → a+weight cw D.C+weight (combined wt D.incoming) I ∈ S :=
  Run.disj_support (D.support hs)

theorem product (hs : ∀ I J, IsIdeal I → IsIdeal J → a+weight cw J+weight wt I ∈ S)
    (hd : ∀ e, ok e → e ≤ d)
    (t : Approval wt D.incoming h d (a+weight cw D.C) S x) :
    D.family.card * (ideals α).card ≤ x*(weight wt univ+1) := by
  refine t.bound ?_ ?_
  · intro I hi
    have hz : IsIdeal (∅ : Finset α) := by intro _ _ _;simp
    simpa only [weight,sum_empty,Nat.add_zero] using D.support hs _ I hz hi
  · intro J hj
    obtain ⟨e,he,hr,hh⟩ := D.visible hj
    exact ⟨e,he,hd _ hr,hh⟩

end Block

def Checked (wt : α → ℕ) (cw : β → ℕ) (a h d r x : ℕ) (S : Finset ℕ) :=
  ∀ (W : Finset (Finset β)) (ok : ℕ → Prop) (D : Block cw W ok h),
    (∀ e, ok e → e ≤ d) → weight D.incoming univ ≤ r →
    (∀ I, IsIdeal I → a+weight cw D.C+weight (combined wt D.incoming) I ∈ S) →
    Nonempty (Approval wt D.incoming h d (a+weight cw D.C) S x)

theorem Checked.product (t : Checked wt cw a h d r x S)
    (hs : ∀ I J, IsIdeal I → IsIdeal J → a+weight cw J+weight wt I ∈ S)
    (D : Block cw W ok h) (hd : ∀ e, ok e → e ≤ d)
    (hr : weight D.incoming univ ≤ r) :
    D.family.card * (ideals α).card ≤ x*(weight wt univ+1) := by
  obtain ⟨u⟩ := t W ok D hd hr (D.combined_support hs)
  exact D.product hs hd u

end
end Erdos1183.Tree.Incoming


