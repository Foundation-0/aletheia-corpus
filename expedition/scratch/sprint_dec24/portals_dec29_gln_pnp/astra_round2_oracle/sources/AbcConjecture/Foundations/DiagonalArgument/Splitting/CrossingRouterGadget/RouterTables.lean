module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.CrossingRouterGadget.RouterBlockNet

@[expose] public section

namespace AbcFoundations.Diagonal.WordRouter
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {H G Bl Nm L Y X : Type} [Fintype H] [Fintype G] [Fintype Bl] [Fintype Nm] [Fintype L] [Fintype Y]
  {J z lo hi κ : ℕ}

def BitWireImage (Y : Type) [Fintype Y] (fl : G → Equiv.Perm H) (toX : (H × L → F) → X) (t : X → ℤ) : Prop :=
  ∃ A : H → (L → F) → ((Bool × G) × Y → F) → SignType, ∀ y, t (toX y) =
    ∑ u : (H × G) × Y → F, ∏ v, (A v (fun l => y (v, l)) (fun p => u (inc fl v p.1, p.2)) : ℤ)

lemma bitWireImage_of {Λ : Type} {M : ℕ} {i2 : DecidableEq H} {i3 : Fintype (H × G)}
    {i4 : DecidableEq (H × G)} {fl : G → Equiv.Perm H} {t : (H → Λ) → ℤ}
    (h : @IsSignTensorNetworkContractionWire H (H × G) _ i2 i3 i4 (fun _ => Λ) (fun p c => cond c (fl p.2 p.1) p.1) (fun _ => M) t)
    (hM : card Y = M) (toV : (L → F) → Λ) : BitWireImage Y fl (fun y v => toV fun l => y (v, l)) t := by
  obtain ⟨A, h1, h2⟩ := h
  let eY : (Y → F) ≃ Fin (2 ^ M) := Fintype.equivFinOfCardEq (by simp [hM])
  refine ⟨fun v x w => A v (toV x) fun p => eY fun k => w ((decide (p.1 ≠ v), p.2), k), fun y => ?_⟩
  rw [h2]
  refine (sum_equiv ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => eY)) (by simp) fun u _ => ?_).symm
  refine prod_congr rfl fun v _ => congrArg _ (h1 v _ _ _ ?_)
  rintro ⟨a, i⟩ ⟨b, hb⟩
  refine congrArg eY (funext fun k => congrArg u (Prod.ext (Prod.ext ?_ rfl) rfl))
  by_cases ha : a = v
  · simp [inc, ha]
  · cases b
    · exact absurd hb ha
    · have : fl i a = v := hb
      subst this
      simp [inc, ha]

lemma mono_split (j : ℕ) (s : SignType) (a : ℤ) : mono j (s, a) = ((s : ℤ) : WeightRing) * mono j (1, a) := by
  rcases s with _ | _ | _ <;> simp [mono]
lemma mono_exp_zero (j : ℕ) (s : SignType) : mono j (s, 0) = ((s : ℤ) : WeightRing) := by
  rw [mono_split]; simp [mono, ← AddMonoidAlgebra.one_def]
def sgn (p : Prop) : SignType := if p then 1 else 0
lemma mono_ind (j : ℕ) (p : Prop) : mono j (sgn p, 0) = ind p := by
  by_cases h : p <;> simp [mono_exp_zero, sgn, h]
lemma extend_ind {α β γ : Type} (Q : γ → Prop) {f : α → β} {g : α → γ} {e : β → γ} (hg : ∀ a, Q (g a))
    (he : ∀ b, Q (e b)) (b : β) : Q (Function.extend f g e b) := by
  rw [Function.extend_def]
  split_ifs
  exacts [hg _, he _]

variable (B : Blk X J z) (lo hi) (I : X → Prop) (toX : (H × L → F) → X) (nm : BlockWordState J z ↪ (Nm → F)) (v₀ : H)
  (A : Fin J → H → (L → F) → ((Bool × G) × Y → F) → SignType)

def digitTable (u : (BlockStateFlag ⊕ Nm) ⊕ H × L → F) : SignType × ℤ :=
  if u (.inl fail) = 1 then Function.extend (enc nm) (Sum.elim (fun _ => (1, 0)) fun o =>
    o.elim (sgn (I (toX fun p => u (.inr p))), 0) fun d => B.digit lo hi d.1 d.2 (toX fun p => u (.inr p)))
    (fun _ => (0, 0)) fun k => u (.inl k) else (1, 0)
def vertexTable (v : H) (u : (BlockStateFlag ⊕ Nm) ⊕ L ⊕ (Bool × G) × Y → F) : SignType × ℤ :=
  Function.extend (enc nm) (Sum.elim
    (fun j => (A j v (fun l => u (.inr (.inl l))) fun p => u (.inr (.inr p)), if v = v₀ then -B.h j else 0))
    fun _ => (sgn (∀ p, u (.inr (.inr p)) = 0), 0)) (fun _ => (0, 0)) fun k => u (.inl k)

lemma digitTable_le {D : ℕ} (h1 : lo ≤ D) (h2 : hi + z ≤ D) (u) : |(digitTable lo hi B I toX nm u).2| ≤ D := by
  rw [digitTable]
  split_ifs
  · refine extend_ind (fun p : SignType × ℤ => |p.2| ≤ D) ?_ (by simp) _
    rintro (j | _ | ⟨c, k⟩)
    · simp
    · simp
    · have := k.2
      fin_cases c <;> simp [Blk.digit, abs_le] <;> omega
  · simp
lemma vertexTable_le {D : ℕ} (h : ∀ j, |B.h j| ≤ D) (v u) : |(vertexTable B nm v₀ A v u).2| ≤ D := by
  refine extend_ind (fun p : SignType × ℤ => |p.2| ≤ D) ?_ (by simp) _
  rintro (j | o)
  · simp only [Sum.elim_inl]
    split_ifs <;> simp [h]
  · simp

def tabs (j : ℕ) : Tabs H G Nm L Y where
  Td u := mono j (digitTable lo hi B I toX nm u)
  VertexTable₂ v u := mono j (vertexTable B nm v₀ A v u)
  good c y h := by simp [digitTable, h, mono_exp_zero]

variable (fl : G → Equiv.Perm H) (hA : ∀ j y, B.t j (toX y) =
    ∑ u : (H × G) × Y → F, ∏ v, (A j v (fun l => y (v, l)) (fun p => u (inc fl v p.1, p.2)) : ℤ))

include hA in
lemma sum_block_encoding_eq_term (j : ℕ) (st : BlockWordState J z) (y : H × L → F) :
    ∑ u, (tabs lo hi B I toX nm v₀ A j).blk fl (enc nm st) y u = B.term lo hi j I (toX y) st := by
  simp only [Tabs.blk, tabs, digitTable, vertexTable, Sum.elim_inl, Sum.elim_inr, (blockEncoding_injective nm).extend_apply, blockEncoding_flag_iff, ← mul_sum]
  rcases st with a | o
  · have : ¬ flag (J := J) (z := z) (.inl a) (.inr true) := fun h => h a rfl
    simp only [this, ite_false, mono_exp_zero, Sum.elim_inl, Blk.term, hA]
    push_cast
    rw [SignType.coe_one, one_mul, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [prod_congr rfl fun v _ => mono_split _ _ _, prod_mul_distrib,
      prod_eq_single (f := fun v => mono j (1, _)) v₀ (fun v _ hv => by simp [hv, mono_exp_zero]) (by simp)]
    simp
  · have : flag (J := J) (z := z) (.inr o) (.inr true) := nofun
    simp only [this, ite_true, Sum.elim_inr, mono_ind, prod_ind]
    have key : ∀ u : (H × G) × Y → F, (∀ v (p : (Bool × G) × Y), u (inc fl v p.1, p.2) = 0) ↔ u = 0 := fun u =>
      ⟨fun h => funext fun q => h q.1.1 ((false, q.1.2), q.2), fun h _ _ => by simp [h]⟩
    simp only [key]
    rw [sum_ind_uniq (p := True) (by simp) (by simp), ind_true, mul_one]
    rcases o with _ | d
    exacts [mono_ind _ _, rfl]

lemma blk_zero (j : ℕ) {c : BlockStateFlag ⊕ Nm → F} (hc : ¬ ∃ st, enc nm st = c) (y : H × L → F) :
    ∑ u, (tabs lo hi B I toX nm v₀ A j).blk fl c y u = 0 := by
  refine sum_eq_zero fun u _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ v₀) ?_)
  simp only [tabs, vertexTable, Sum.elim_inl]
  rw [Function.extend_apply' _ _ _ hc]
  simp [mono]

include hA in
lemma net_word (j : ℕ) (s : UseState) (x : Bl → H × L → F) :
    (tabs lo hi B I toX nm v₀ A j).net fl κ s x = B.word lo hi j κ I (fun b => toX (x b)) s := by
  rw [Tabs.net, sum_codes nm s (fun b c => ∑ u, (tabs lo hi B I toX nm v₀ A j).blk fl c (x b) u)
    fun b c hc => blk_zero lo hi B I toX nm v₀ A fl j hc _]
  simp only [sum_block_encoding_eq_term lo hi B I toX nm v₀ A fl hA, Blk.word]

end
end AbcFoundations.Diagonal.WordRouter
