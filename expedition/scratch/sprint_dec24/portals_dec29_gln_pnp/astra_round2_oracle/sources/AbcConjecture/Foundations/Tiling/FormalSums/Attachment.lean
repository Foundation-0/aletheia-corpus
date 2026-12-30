module

public import AbcConjecture.Foundations.Tiling.FormalSums.FrobeniusInequality

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.FormalSums

section tot
variable (a : WeightedPlacedTensor) {M : Type} [Fintype M] (v₀ : a.V)

theorem tot_labelExtension {Q : Type} [Fintype Q] [DecidableEq Q] (c : a.X v₀ → M) (q : Q → E2) (z) :
    (a.addLabelLegs v₀ c q).tot z = a.tot fun v => z (.inl v) := by
  have : (a.addLabelLegs v₀ c q).tot z = (∑ v, a.wt v (z (.inl v)) + ∑ _p : Q, 0) + a.w0 :=
    congrArg (· + a.w0) (Fintype.sum_sum_type _)
  simpa [WeightedPlacedTensor.tot] using this

theorem tot_addWt (g : a.X v₀ → ℝ) (x) : (a.addWt v₀ g).tot x = a.tot x + g (x v₀) := by
  have : (a.addWt v₀ g).tot x = ∑ v : a.V, (a.wt v (x v) + if h : v = v₀ then g (h ▸ x v) else 0) + a.w0 := by
    congr!
  rw [this, sum_add_distrib, Finset.sum_dite_eq']
  simp only [mem_univ, ite_true, WeightedPlacedTensor.tot]
  ring

theorem tot_attach (c : a.X v₀ → M) (Y : M → WeightedPlacedTensor) (z) : (a.attach v₀ c Y).tot z =
    a.tot (fun v => z (.inl v)) + (Y (c (z (.inl v₀)))).w0 +
      ∑ m, ∑ v, Option.elim (z (.inr ⟨m, v⟩)) 0 ((Y m).wt v) := by
  have : (a.attach v₀ c Y).tot z =
      (∑ v : a.V, (a.wt v (z (.inl v)) + if h : v = v₀ then (Y (c (h ▸ z (.inl v)))).w0 else 0) +
        ∑ p : Σ m, (Y m).V, Option.elim (z (.inr p)) 0 ((Y p.1).wt p.2)) + a.w0 := by
    refine (congrArg (· + a.w0) (Fintype.sum_sum_type _)).trans ?_
    congr!
  rw [this, sum_add_distrib, Finset.sum_dite_eq', Fintype.sum_sigma]
  simp only [mem_univ, ite_true, WeightedPlacedTensor.tot]
  ring
end tot

def triv : WeightedPlacedTensor := WeightedPlacedTensor.unit (V := Empty) Unit Empty.elim

theorem triv_T (x) : triv.T x = 1 := by simp [triv, WeightedPlacedTensor.unit]

theorem triv_ne_zero : triv.T ≠ 0 := fun h => one_ne_zero ((triv_T fun u : Empty => u.elim).symm.trans (congrFun h _))

namespace Sm
variable {H : Hid} {K K' : Type} [Fintype K] [Fintype K']

open Classical in
@[reducible] def plainWireSummand (H : Hid) (K : Type) [Fintype K] : Sm H K where
  O := Unit
  Z := K
  T _ b k x := if b = k ∧ x = H.blank then 1 else 0
  w _ := 0

variable (P : Sm H K') (Z : Sm H K) (h s : ℝ)

def fac : Bool → WeightedPlacedTensor := Bool.rec triv (P.toWeightedTensor h h)

def attachedSum : WeightedPlacedTensor := ((plainWireSummand H K ⊞ Z).toWeightedTensor h s).attach .o (lab (plainWireSummand H K) Z h s .o) (fac P h)

def markedAttachment : WeightedPlacedTensor := ((P.dbl K ⊞ Z).toWeightedTensor h s).addLabelLegs .o (lab (P.dbl K) Z h s .o) H.d

def tldLetters (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (k : K) (x : ∀ l, H.X l) (β : H.L → Bool) :
    ∀ v, (markedAttachment P Z h s).X v := Sum.rec (Leg.tuple a b k x) β

def attachLetters (a : Unit ⊕ Z.O) (b : K ⊕ Z.Z) (k : K) (x : ∀ l, H.X l) (y : ∀ v, Option ((P.toWeightedTensor h h).X v)) :
    ∀ v, (attachedSum P Z h s).X v :=
  Sum.rec (Leg.tuple a b k x) fun p => match p with
    | ⟨false, e⟩ => e.elim
    | ⟨true, v⟩ => y v

theorem exists_tldLetters (x : ∀ v, (markedAttachment P Z h s).X v) : ∃ a b k y β, x = tldLetters P Z h s a b k y β :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.hid l)), fun l => x (.inr l), by
    funext v; rcases v with (_ | _ | _ | _) | _ <;> rfl⟩

theorem exists_attachLetters (x : ∀ v, (attachedSum P Z h s).X v) : ∃ a b k x' y, x = attachLetters P Z h s a b k x' y :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.hid l)), fun v => x (.inr ⟨true, v⟩), by
    funext v
    rcases v with (_ | _ | _ | _) | ⟨_ | _, v⟩
    exacts [rfl, rfl, rfl, rfl, v.elim, rfl]⟩

def factorLegLetters (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (x : ∀ l, H.X l) (β : H.L → Bool) :
    ∀ v, Option ((P.toWeightedTensor h h).X v) :=
  Leg.rec a.getLeft? (b.getLeft?.map (·.1.1)) (b.getLeft?.map (·.1.2)) fun l => if β l then some (x l) else none

def remainingHiddenLetters (x : ∀ l, H.X l) (β : H.L → Bool) : ∀ l, H.X l := fun l => if β l then H.blank l else x l

def split (x : ∀ v, (markedAttachment P Z h s).X v) : ∀ v, (attachedSum P Z h s).X v :=
  attachLetters P Z h s (Sum.map (fun _ => ()) id (x (.inl .o))) (Sum.map (·.2) id (x (.inl .z))) (x (.inl .t))
    (remainingHiddenLetters (fun l => x (.inl (.hid l))) fun l => x (.inr l))
    (factorLegLetters P Z h (x (.inl .o)) (x (.inl .z)) (fun l => x (.inl (.hid l))) fun l => x (.inr l))

theorem split_tldLetters (a b k x β) : split P Z h s (tldLetters P Z h s a b k x β) =
    attachLetters P Z h s (a.map (fun _ => ()) id) (b.map (·.2) id) k (remainingHiddenLetters x β) (factorLegLetters P Z h a b x β) := rfl

theorem loc_split : Loc (markedAttachment P Z h s) (attachedSum P Z h s) (split P Z h s) := by
  rintro ((_ | _ | _ | l) | ⟨_ | _, v⟩) x₁ x₂ e
  · exact congrArg (Sum.map (fun _ => ()) id) (e (.inl .o) rfl)
  · exact congrArg (Sum.map Prod.snd id) (e (.inl .z) rfl)
  · exact e (.inl .t) rfl
  · exact congrArg₂ (fun (β : Bool) (x : H.X l) => if β then H.blank l else x) (e (.inr l) rfl)
      (e (.inl (.hid l)) rfl)
  · exact v.elim
  · rcases v with _ | _ | _ | l
    · exact congrArg Sum.getLeft? (e (.inl .o) rfl)
    · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.1)) (e (.inl .z) rfl)
    · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.2)) (e (.inl .z) rfl)
    · exact congrArg₂ (fun (β : Bool) (x : H.X l) => if β then some x else none) (e (.inr l) rfl)
        (e (.inl (.hid l)) rfl)

theorem split_injective : Function.Injective (split P Z h s) := by
  intro x x' e
  obtain ⟨a, b, k, x, β, rfl⟩ := exists_tldLetters P Z h s x
  obtain ⟨a', b', k', x', β', rfl⟩ := exists_tldLetters P Z h s x'
  have a1 : a.map (fun _ => ()) id = a'.map (fun _ => ()) id := congrFun e (.inl .o)
  have a2 : a.getLeft? = a'.getLeft? := congrFun e (.inr ⟨true, .o⟩)
  have b1 : b.map (·.2) id = b'.map (·.2) id := congrFun e (.inl .z)
  have b2 : b.getLeft?.map (·.1.1) = b'.getLeft?.map (·.1.1) := congrFun e (.inr ⟨true, .z⟩)
  have b3 : b.getLeft?.map (·.1.2) = b'.getLeft?.map (·.1.2) := congrFun e (.inr ⟨true, .t⟩)
  have k1 : k = k' := congrFun e (.inl .t)
  have x1 : ∀ l, β l = β' l ∧ x l = x' l := fun l => by
    have e1 : (if β l then H.blank l else x l) = if β' l then H.blank l else x' l := congrFun e (.inl (.hid l))
    have e2 : (if β l then some (x l) else none) = if β' l then some (x' l) else none :=
      congrFun e (.inr ⟨true, .hid l⟩)
    cases h1 : β l <;> cases h2 : β' l <;> simp_all
  obtain rfl : a = a' := by rcases a with a | a <;> rcases a' with a' | a' <;> simp_all
  obtain rfl : b = b' := by
    rcases b with ⟨⟨_, _⟩, _⟩ | b <;> rcases b' with ⟨⟨_, _⟩, _⟩ | b' <;> simp_all
  obtain rfl : β = β' := funext fun l => (x1 l).1
  obtain rfl : x = x' := funext fun l => (x1 l).2
  rw [k1]

open Classical in
theorem tld_tensor_apply (a b k x β) : (markedAttachment P Z h s).T (tldLetters P Z h s a b k x β) =
    if ∀ l, β l = a.isLeft then (P.dbl K ⊞ Z).T a b k x else 0 := by
  exact ite_congr rfl (fun _ => rfl) fun _ => rfl

theorem active_true {a b k x y a' b' k' x'} (hy : ∀ v, y v = some (Leg.tuple a' b' k' x' v)) :
    WeightedPlacedTensor.active (X := fun m => (fac P h m).X) true (fac P h true).T (fun p => attachLetters P Z h s a b k x y (.inr p)) =
      P.T a' b' k' x' :=
  active_eq (X := fun m => (fac P h m).X) (i := true) (x := Leg.tuple a' b' k' x')
    (by rintro (_ | _) l hj; exacts [l.elim, absurd rfl hj]) hy

theorem active_false {a b k x y} (hy : ∀ v, y v = none) :
    WeightedPlacedTensor.active (X := fun m => (fac P h m).X) false (fac P h false).T (fun p => attachLetters P Z h s a b k x y (.inr p)) = 1 :=
  (active_eq (x := fun e : Empty => e.elim) (by rintro (_ | _) l hj; exacts [absurd rfl hj, hy l])
    fun e : Empty => e.elim).trans (triv_T _)

theorem attachment_tensor_apply (a b k x y) : (attachedSum P Z h s).T (attachLetters P Z h s a b k x y) = (plainWireSummand H K ⊞ Z).T a b k x *
    WeightedPlacedTensor.active (X := fun m => (fac P h m).X) a.isLeft (fac P h a.isLeft).T fun p => attachLetters P Z h s a b k x y (.inr p) :=
  rfl

theorem attachment_support {a b k x y} (hx : (attachedSum P Z h s).T (attachLetters P Z h s a b k x y) ≠ 0) :
    (a = .inl () ∧ b = .inl k ∧ x = H.blank ∧ ∃ a' b' k' x', ∀ v, y v = some (Leg.tuple a' b' k' x' v)) ∨
      (∃ a' b', a = .inr a' ∧ b = .inr b' ∧ ∀ v, y v = none) := by
  classical
  rw [attachment_tensor_apply] at hx
  have h1 := left_ne_zero_of_mul hx
  have h2 := of_active_ne_zero (right_ne_zero_of_mul hx)
  rcases a with a | a <;> rcases b with b | b
  · obtain ⟨rfl, rfl⟩ := (ite_ne_right_iff.1 h1).1
    obtain ⟨-, y', hy, -⟩ := h2
    obtain ⟨a', b', k', x', rfl⟩ := Leg.exists_tuple y'
    exact .inl ⟨rfl, rfl, rfl, a', b', k', x', hy⟩
  · exact absurd rfl h1
  · exact absurd rfl h1
  · exact .inr ⟨a, b, rfl, rfl, fun v => h2.1 true v (by simp)⟩

theorem split_left (a b k' k x) : split P Z h s (tldLetters P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
    attachLetters P Z h s (.inl ()) (.inl k) k H.blank fun v => some (Leg.tuple a b k' x v) := by
  rw [split_tldLetters]
  congr 1
  funext v
  cases v <;> rfl

theorem split_right (a b k x) : split P Z h s (tldLetters P Z h s (.inr a) (.inr b) k x fun _ => false) =
    attachLetters P Z h s (.inr a) (.inr b) k x fun _ => none := by
  rw [split_tldLetters]
  congr 1
  funext v
  cases v <;> rfl

theorem split_onto (x) (hx : (attachedSum P Z h s).T x ≠ 0) : (∃ a b k' k y,
    x = split P Z h s (tldLetters P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true)) ∨
      ∃ a b k y, x = split P Z h s (tldLetters P Z h s (.inr a) (.inr b) k y fun _ => false) := by
  obtain ⟨a, b, k, x, y, rfl⟩ := exists_attachLetters P Z h s x
  rcases attachment_support P Z h s hx with ⟨rfl, rfl, rfl, a', b', k', x', hy⟩ | ⟨a', b', rfl, rfl, hy⟩
  · exact .inl ⟨a', b', k', k, x', by rw [split_left, funext hy]⟩
  · exact .inr ⟨a', b', k, x, by rw [split_right, funext hy]⟩

theorem markedAttachment_support (x) (hx : (markedAttachment P Z h s).T x ≠ 0) :
    (∃ a b k' k y, x = tldLetters P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true) ∨
      ∃ a b k y, x = tldLetters P Z h s (.inr a) (.inr b) k y fun _ => false := by
  classical
  obtain ⟨a, b, k, x, β, rfl⟩ := exists_tldLetters P Z h s x
  rw [tld_tensor_apply] at hx
  obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 hx
  obtain rfl : β = fun _ => a.isLeft := funext h1
  rcases a with a | a <;> rcases b with ⟨⟨b, k'⟩, k''⟩ | b
  · obtain rfl : k'' = k := (ite_ne_right_iff.1 h2).1
    exact .inl ⟨_, _, _, _, _, rfl⟩
  · exact absurd rfl h2
  · exact absurd rfl h2
  · exact .inr ⟨_, _, _, _, rfl⟩

theorem T_left (a b k' k x) : (markedAttachment P Z h s).T (tldLetters P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
    (attachedSum P Z h s).T (split P Z h s (tldLetters P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true)) := by
  rw [split_left, attachment_tensor_apply, tld_tensor_apply]
  exact Eq.trans (by simp) (congrArg _ (active_true P Z h s fun _ => rfl).symm)

theorem T_right (a b k x) : (markedAttachment P Z h s).T (tldLetters P Z h s (.inr a) (.inr b) k x fun _ => false) =
    (attachedSum P Z h s).T (split P Z h s (tldLetters P Z h s (.inr a) (.inr b) k x fun _ => false)) := by
  rw [split_right, attachment_tensor_apply, tld_tensor_apply]
  exact Eq.trans (by simp) (congrArg _ (active_false P Z h s fun _ => rfl).symm)

theorem T_split (x) : (markedAttachment P Z h s).T x = (attachedSum P Z h s).T (split P Z h s x) := by
  by_cases h1 : (markedAttachment P Z h s).T x = 0
  · by_contra hne
    rcases split_onto P Z h s _ fun h2 => hne (h1.trans h2.symm) with ⟨a, b, k', k, y, e⟩ | ⟨a, b, k, y, e⟩
    · exact hne (split_injective P Z h s e ▸ T_left P Z h s a b k' k y)
    · exact hne (split_injective P Z h s e ▸ T_right P Z h s a b k y)
  · rcases markedAttachment_support P Z h s x h1 with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
    exacts [T_left P Z h s a b k' k y, T_right P Z h s a b k y]

theorem tot_attachLetters (a b k x y) : (attachedSum P Z h s).tot (attachLetters P Z h s a b k x y) =
    (plainWireSummand H K ⊞ Z).w a + ∑ l, H.wt l (x l) + ∑ v, (y v).elim 0 ((P.toWeightedTensor h h).wt v) := by
  have h0 : ∀ m, (fac P h m).w0 = 0 := by rintro (_ | _) <;> rfl
  refine (tot_attach _ _ _ _ _).trans ?_
  rw [h0, add_zero, Fintype.sum_bool, ← tot_tuple (plainWireSummand H K ⊞ Z) h s a b k x]
  congr 1
  exact add_eq_left.2 (Fintype.sum_empty (ι := Empty) _)

theorem tot_split (x) (hx : (markedAttachment P Z h s).T x ≠ 0) : (markedAttachment P Z h s).tot x = (attachedSum P Z h s).tot (split P Z h s x) := by
  refine (tot_labelExtension _ _ _ _ _).trans ?_
  rcases markedAttachment_support P Z h s x hx with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
  · rw [split_left, tot_attachLetters]
    refine (tot_tuple (P.dbl K ⊞ Z) h s _ _ _ _).trans ?_
    have := tot_tuple P h h a b k' y
    simp only [WeightedPlacedTensor.tot, add_zero] at this
    simp [H.wt_blank, this]
  · rw [split_right, tot_attachLetters]
    refine (tot_tuple (P.dbl K ⊞ Z) h s _ _ _ _).trans ?_
    simp

theorem markedAttachment_img_attachment : (markedAttachment P Z h s).Img (attachedSum P Z h s) ∧ (attachedSum P Z h s).Img (markedAttachment P Z h s) :=
  img_of_embed (split P Z h s) (loc_split P Z h s) (split_injective P Z h s) (T_split P Z h s)
    (fun x hx => by rcases split_onto P Z h s x hx with ⟨_, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩ <;> exact ⟨_, e.symm⟩)
    (tot_split P Z h s)

end Sm
end AbcFoundations.Tiling.FormalSums
