module

public import AbcConjecture.Foundations.Tiling.PatternTensors.Basic
public import AbcConjecture.Foundations.Tiling.Hull

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.PatternTensors

variable {A B ι κ : Type}

def IsEndPattern (e : End A) (ψ : A → ∀ l, e.X l) : Prop :=
  ∀ ω z, e.T ω z = haveI := Classical.propDecidable (z = ψ ω); if z = ψ ω then 1 else 0

theorem isEndPattern_of {e : End A} {ψ : A → ∀ l, e.X l} (h1 : ∀ ω, e.T ω (ψ ω) = 1) (h0 : ∀ ω z, e.T ω z ≠ 0 → z = ψ ω) :
    IsEndPattern e ψ := fun ω z => by
  split_ifs with h
  · rw [h, h1]
  · exact not_not.1 fun hne => h (h0 ω z hne)

theorem IsEndPattern.one {e : End A} {ψ : A → ∀ l, e.X l} (h : IsEndPattern e ψ) (ω : A) : e.T ω (ψ ω) = 1 :=
  (h ω _).trans (ite_eq_left rfl)

theorem IsEndPattern.eq {e : End A} {ψ : A → ∀ l, e.X l} (h : IsEndPattern e ψ) {ω : A} {z} (hz : e.T ω z ≠ 0) : z = ψ ω :=
  not_not.1 fun hne => hz ((h ω z).trans (ite_eq_right hne))

section tell
variable {e : End A} {ψ : A → ∀ l, e.X l} {Q : Type} [Fintype Q] (M : Q → Type) [∀ p, Fintype (M p)]
  (lab : ∀ p, A → M p) (q : Q → E2)

def tellPattern (ψ : A → ∀ l, e.X l) (ω : A) : ∀ l, (e.tell M lab q).X l := Sum.rec (ψ ω) fun p => lab p ω

theorem IsEndPattern.tell (h : IsEndPattern e ψ) : IsEndPattern (e.tell M lab q) (tellPattern M lab q ψ) := by
  refine isEndPattern_of (fun ω => (ite_eq_left fun _ => rfl).trans (h.one ω)) fun ω z hz => ?_
  have h1 : ∀ p, z (.inr p) = lab p ω := not_not.1 fun hne => hz (ite_eq_right hne)
  have h2 := h.eq fun h0 => hz ((ite_eq_left h1).trans h0)
  funext l
  rcases l with l | p
  exacts [congrFun h2 l, h1 p]

theorem tot_tell (ω : A) : (e.tell M lab q).tot (tellPattern M lab q ψ ω) = e.tot (ψ ω) :=
  congrArg (· + e.w0) <| (Fintype.sum_sum_type _).trans <| (congrArg (_ + ·) sum_const_zero).trans (add_zero _)
end tell

section blk
variable [Fintype ι] {a : ι → End A} {ψ : ∀ i, A → ∀ l, (a i).X l}

open Classical in
def blockPattern (a : ι → End A) (ψ : ∀ i, A → ∀ l, (a i).X l) (s : ι × A) : ∀ l, (End.blk a).X l :=
  Option.rec s.1 fun p => if p.1 = s.1 then some (ψ p.1 s.2 p.2) else none

theorem blockPattern_self (i : ι) (ω : A) (l : (a i).L) : blockPattern a ψ (i, ω) (some ⟨i, l⟩) = some (ψ i ω l) :=
  ite_eq_left rfl

theorem blockPattern_ne {i j : ι} (h : j ≠ i) (ω : A) (l : (a j).L) : blockPattern a ψ (i, ω) (some ⟨j, l⟩) = none :=
  ite_eq_right h

theorem isEndPattern_blk (h : ∀ i, IsEndPattern (a i) (ψ i)) : IsEndPattern (End.blk a) (blockPattern a ψ) := by
  classical
  refine isEndPattern_of (fun ⟨i, ω⟩ => ?_) fun ⟨i, ω⟩ z hz => ?_
  · refine (ite_eq_left rfl).trans ((ite_eq_left fun j l hj => blockPattern_ne hj ω l).trans ?_)
    refine (sum_eq_single (ψ i ω) (fun x _ hne => ?_) (by simp)).trans
      ((ite_eq_left fun l => blockPattern_self i ω l).trans ((h i).one ω))
    exact ite_eq_right fun hx => hne (funext fun l => Option.some.inj ((hx l).symm.trans (blockPattern_self i ω l)))
  · have h1 : z none = i := not_not.1 fun hne => hz (ite_eq_right hne)
    have hz1 := fun h0 => hz ((ite_eq_left h1).trans h0)
    have h2 : ∀ j l, j ≠ i → z (some ⟨j, l⟩) = none := not_not.1 fun hne => hz1 (ite_eq_right hne)
    obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero fun h0 => hz1 ((ite_eq_left h2).trans h0)
    have h3 : ∀ l, z (some ⟨i, l⟩) = some (x l) := not_not.1 fun hne => hx (ite_eq_right hne)
    obtain rfl := (h i).eq fun h0 => hx ((ite_eq_left h3).trans h0)
    funext l
    rcases l with _ | ⟨j, l⟩
    · exact h1
    · by_cases hj : j = i
      · subst hj
        exact (h3 l).trans (blockPattern_self j ω l).symm
      · exact (h2 j l hj).trans (blockPattern_ne hj ω l).symm

theorem tot_blk (i : ι) (ω : A) : (End.blk a).tot (blockPattern a ψ (i, ω)) = (a i).tot (ψ i ω) := by
  classical
  refine (add_zero _).trans ((Fintype.sum_option _).trans ((add_comm _ _).trans (congrArg (· + (a i).w0) ?_)))
  rw [Fintype.sum_sigma, sum_eq_single i (fun j _ hj => sum_eq_zero fun l _ => ?_) (by simp)]
  · exact sum_congr rfl fun l _ => congrArg (fun o : Option _ => o.elim 0 ((a i).wt l)) (blockPattern_self i ω l)
  · exact congrArg (fun o : Option _ => o.elim 0 ((a j).wt l)) (blockPattern_ne hj ω l)

theorem blockPattern_eq {i : ι} {ω : A} {s' : ι × A} {l : (a i).L}
    (h : blockPattern a ψ (i, ω) (some ⟨i, l⟩) = blockPattern a ψ s' (some ⟨i, l⟩)) : i = s'.1 ∧ ψ i ω l = ψ i s'.2 l := by
  obtain ⟨j, ω'⟩ := s'
  obtain rfl : i = j := not_not.1 fun hne => by
    cases ((blockPattern_self i ω l).symm.trans h).trans (blockPattern_ne hne ω' l)
  exact ⟨rfl, Option.some.inj (((blockPattern_self i ω l).symm.trans h).trans (blockPattern_self i ω' l))⟩

theorem blockPattern_read {a' : ι → End A} {ψ' : ∀ i, A → ∀ l, (a' i).X l} {j : ι} {l : (a j).L} {l' : (a' j).L}
    (hl : ∀ ω ω', ψ' j ω l' = ψ' j ω' l' → ψ j ω l = ψ j ω' l) {s s' : ι × A}
    (h : blockPattern a' ψ' s (some ⟨j, l'⟩) = blockPattern a' ψ' s' (some ⟨j, l'⟩)) :
    blockPattern a ψ s (some ⟨j, l⟩) = blockPattern a ψ s' (some ⟨j, l⟩) := by
  obtain ⟨i, ω⟩ := s
  obtain ⟨i', ω'⟩ := s'
  by_cases hi : j = i
  · subst hi
    obtain ⟨rfl, h2⟩ : j = i' ∧ _ := blockPattern_eq h
    exact (blockPattern_self j ω l).trans ((congrArg some (hl _ _ h2)).trans (blockPattern_self j ω' l).symm)
  · have hi' : j ≠ i' := by
      rintro rfl
      exact hi (blockPattern_eq h.symm).1
    exact (blockPattern_ne hi ω l).trans (blockPattern_ne hi' ω' l).symm
end blk

section link
variable [Fintype A] [Fintype B] (s : ℝ) {t : End B} {u : End A} {χ : B → ∀ l, t.X l} {ψ : A → ∀ l, u.X l}

def linkPattern (k : B → A → ℚ) (χ : B → ∀ l, t.X l) (ψ : A → ∀ l, u.X l) (σ : B × A) : ∀ v, (link s t u k).X v :=
  Sum.rec (χ σ.1) (ψ σ.2)

theorem isPatternTensor_link (k : B → A → ℚ) (ht : IsEndPattern t χ) (hu : IsEndPattern u ψ) :
    IsPatternTensor (link s t u k) (fun σ => k σ.1 σ.2) (linkPattern s k χ ψ) := fun z => by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun β _ => sum_congr rfl fun α _ => ?_
  split_ifs with h
  · subst h
    exact (congrArg₂ (k β α * · * ·) (ht.one β) (hu.one α)).trans (by ring)
  · by_contra hne
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
    refine h (funext ?_)
    rintro (v | v)
    exacts [congrFun (ht.eq (right_ne_zero_of_mul h1)) v, congrFun (hu.eq h2) v]

theorem tot_link (k : B → A → ℚ) (σ : B × A) :
    (link s t u k).tot (linkPattern s k χ ψ σ) = t.tot (χ σ.1) + u.tot (ψ σ.2) :=
  (congrArg (· + (t.w0 + u.w0)) (Fintype.sum_sum_type _)).trans (add_add_add_comm _ _ _ _)
end link

section pair
variable [Fintype A] (s : ℝ) {t u : End A} {χ : A → ∀ l, t.X l} {ψ : A → ∀ l, u.X l}

def pairPattern (χ : A → ∀ l, t.X l) (ψ : A → ∀ l, u.X l) (ω : A) : ∀ v, (pair s t u).X v := Sum.rec (χ ω) (ψ ω)

theorem isPatternTensor_pair (ht : IsEndPattern t χ) (hu : IsEndPattern u ψ) : IsPatternTensor (pair s t u) (fun _ => 1) (pairPattern s χ ψ) := by
  classical
  have h := (isPatternTensor_link s (fun β α => if β = α then 1 else 0) ht hu).restrict (f := fun ω : A => (ω, ω))
    (fun _ _ h => congrArg Prod.fst h) fun σ hσ => ite_eq_right fun h => hσ ⟨σ.1, Prod.ext rfl h⟩
  have hμ : ((fun σ : A × A => if σ.1 = σ.2 then (1 : ℚ) else 0) ∘ fun ω : A => (ω, ω)) = fun _ => 1 :=
    funext fun _ => ite_eq_left rfl
  rw [hμ] at h
  exact h

theorem tot_pair (ω : A) :
    (pair s t u).tot (pairPattern s χ ψ ω) = t.tot (χ ω) + u.tot (ψ ω) - s * Real.log (Fintype.card A) :=
  (tot_up _ _ _).trans (congrArg (· + _) (tot_link s _ (ω, ω)))
end pair

section pencil
variable [Fintype A] [Fintype ι] [Fintype κ] (s : ℝ) {b : κ → End A} {a : ι → End A} (m : Matrix κ ι ℚ)
  {χ : ∀ k, A → ∀ l, (b k).X l} {ψ : ∀ i, A → ∀ l, (a i).X l}

def pencilPattern (χ : ∀ k, A → ∀ l, (b k).X l) (ψ : ∀ i, A → ∀ l, (a i).X l) (σ : (κ × ι) × A) :
    ∀ v, (pencil s b a m).X v := Sum.rec (blockPattern b χ (σ.1.1, σ.2)) (blockPattern a ψ (σ.1.2, σ.2))

theorem isPatternTensor_pencil (hb : ∀ k, IsEndPattern (b k) (χ k)) (ha : ∀ i, IsEndPattern (a i) (ψ i)) :
    IsPatternTensor (pencil s b a m) (fun σ => m σ.1.1 σ.1.2) (pencilPattern s m χ ψ) := by
  classical
  have h := (isPatternTensor_link s (fun β α => if β.2 = α.2 then m β.1 α.1 else 0) (isEndPattern_blk hb) (isEndPattern_blk ha)).restrict
    (f := fun σ : (κ × ι) × A => ((σ.1.1, σ.2), (σ.1.2, σ.2)))
    (fun _ _ h => by simp only [Prod.ext_iff] at h ⊢; exact ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩)
    fun σ hσ => ite_eq_right fun h => hσ ⟨((σ.1.1, σ.2.1), σ.1.2), Prod.ext rfl (Prod.ext rfl h)⟩
  have hμ : ((fun σ : (κ × A) × ι × A => if σ.1.2 = σ.2.2 then m σ.1.1 σ.2.1 else 0) ∘
      fun σ : (κ × ι) × A => ((σ.1.1, σ.2), (σ.1.2, σ.2))) = fun σ => m σ.1.1 σ.1.2 :=
    funext fun _ => ite_eq_left rfl
  rw [hμ] at h
  exact h

theorem tot_pencil (σ : (κ × ι) × A) : (pencil s b a m).tot (pencilPattern s m χ ψ σ) =
    (b σ.1.1).tot (χ _ σ.2) + (a σ.1.2).tot (ψ _ σ.2) - s * Real.log (Fintype.card A) := by
  rw [← tot_blk (ψ := χ), ← tot_blk (ψ := ψ)]
  exact (tot_up _ _ _).trans (congrArg (· + _) (tot_link s _ ((σ.1.1, σ.2), (σ.1.2, σ.2))))

theorem knowsAt_col {M : Type} {lab : A → M} {p : E2}
    (h : ∀ i, ∃ l, (a i).d l = p ∧ ∀ ω ω', ψ i ω l = ψ i ω' l → lab ω = lab ω') :
    KnowsAt (pencil s b a m) (pencilPattern s m χ ψ) p fun σ => (σ.1.2, lab σ.2) := fun σ σ' hσ => by
  obtain ⟨l, hl, hlab⟩ := h σ.1.2
  obtain ⟨h1, h2⟩ := blockPattern_eq (hσ (.inr (some ⟨σ.1.2, l⟩)) hl)
  exact Prod.ext h1 (hlab _ _ h2)

theorem knowsAt_row {M : Type} {lab : A → M} {p : E2}
    (h : ∀ k, ∃ l, (b k).d l = p ∧ ∀ ω ω', χ k ω l = χ k ω' l → lab ω = lab ω') :
    KnowsAt (pencil s b a m) (pencilPattern s m χ ψ) (p + !₂[0, s]) fun σ => (σ.1.1, lab σ.2) := fun σ σ' hσ => by
  obtain ⟨l, hl, hlab⟩ := h σ.1.1
  obtain ⟨h1, h2⟩ := blockPattern_eq (hσ (.inl (some ⟨σ.1.1, l⟩)) (congrArg (· + _) hl))
  exact Prod.ext h1 (hlab _ _ h2)
end pencil

end AbcFoundations.Tiling.PatternTensors
