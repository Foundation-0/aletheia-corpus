module

public import AbcConjecture.Foundations.DiagonalArgument.Windows.ComputedFunctions

@[expose] public section

namespace AbcFoundations.Diagonal.Wins
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section
attribute [local instance] Val.nil

variable {R X It V : Type} [Fintype X] [Fintype It] [Fintype V] {J γ : ℕ}

lemma nth_ex {S : It → Prop} {n : ℕ} (h : cn S ≤ n) (j : It) : S j ↔ ∃ s : Fin n, nth S s = some j :=
  ⟨fun a => ⟨⟨_, (rk_lt a).trans_le h⟩, nth_eq.2 ⟨a, rfl⟩⟩, fun ⟨_, a⟩ => (nth_eq.1 a).1⟩

lemma nth_inj {S : It → Prop} {i i' : ℕ} {j : It} (h : nth S i = some j) (h' : nth S i' = some j) : i = i' :=
  (nth_eq.1 h).2.symm.trans (nth_eq.1 h').2

def Fit (γ : ℕ) (ac : Bool → It → Prop) (j : ℕ) : Prop := ∀ b, cn (ac b) ≤ 2 ^ j * cond b 1 γ
def Cls (γ : ℕ) (ac : X → Bool → It → Prop) (j : ℕ) (v : X) : Prop :=
  Fit γ (ac v) j ∧ (j = 0 ∨ ¬ Fit γ (ac v) (j - 1))
def occ (γ : ℕ) (ac : X → Bool → It → Prop) (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)] (p : Σ j, Pl j) :
    Option X := nth (Cls γ ac p.1) (Fintype.equivFin _ p.2)

lemma Fit.mono {ac : Bool → It → Prop} {i j : ℕ} (H : Fit γ ac i) (h : i ≤ j) : Fit γ ac j := fun b =>
  (H b).trans (Nat.mul_le_mul_right _ (p2 h))

variable {ac : X → Bool → It → Prop} {Pl : Fin (J + 1) → Type} [∀ j, Fintype (Pl j)]

lemma Cls.unique {i j : ℕ} {v : X} (hi : Cls γ ac i v) (hj : Cls γ ac j v) : i = j := by
  have k : ∀ i j, Cls γ ac i v → Cls γ ac j v → j ≤ i := fun i j a b => not_lt.1 fun l =>
    b.2.resolve_left (by omega) (a.1.mono (by omega))
  exact (k _ _ hj hi).antisymm (k _ _ hi hj)

lemma exists_cls (hγ : 1 ≤ γ) (h1 : card It ≤ 2 ^ J) (v : X) : ∃ j : Fin (J + 1), Cls γ ac j v := by
  have e : Fit γ (ac v) J := fun b => ((card_le_univ _).trans h1).trans
    (Nat.le_mul_of_pos_right _ (by cases b <;> simp; omega))
  exact ⟨⟨Nat.find ⟨J, e⟩, Nat.lt_succ_of_le (Nat.find_min' _ e)⟩, Nat.find_spec ⟨J, e⟩,
    (Nat.eq_zero_or_pos _).imp id fun h => Nat.find_min ⟨J, e⟩ (Nat.sub_lt h one_pos)⟩

lemma Cls.room {j : ℕ} {v : X} (h : Cls γ ac j v) :
    2 ^ j * γ ≤ 2 * (γ * (1 + cn (ac v true)) + cn (ac v false)) := by
  rcases j with _ | j
  · rw [mul_add γ]; omega
  obtain ⟨b, hb⟩ := not_forall.1 (h.2.resolve_left (by omega))
  cases b <;> simp [pow_succ] at hb ⊢ <;> nlinarith [Nat.zero_le (γ * cn (ac v true))]

lemma cn_sizeClass_mul_le (j : ℕ) :
    cn (Cls γ ac j) * (2 ^ j * γ) ≤ 2 * ∑ v, (γ * (1 + cn (ac v true)) + cn (ac v false)) := by
  rw [cn, card_filter, sum_mul, mul_sum]
  refine sum_le_sum fun u _ => ?_
  split_ifs with hu
  · simpa using hu.room
  · simp

lemma cn_le_of_occupant_eq_some {p : Σ j, Pl j} {v : X} (h : occ γ ac Pl p = some v) (b : Bool) :
    cn (ac v b) ≤ 2 ^ p.1.1 * cond b 1 γ := (nth_eq.1 h).1.1 b

lemma existsUnique_place_of_piece (hγ : 1 ≤ γ) (h1 : card It ≤ 2 ^ J)
    (h3 : ∀ j, 2 * ∑ v, (γ * (1 + cn (ac v true)) + cn (ac v false)) ≤ card (Pl j) * (2 ^ j.1 * γ)) (v : X) :
    ∃! p, occ γ ac Pl p = some v := by
  obtain ⟨j, hj⟩ := exists_cls (ac := ac) hγ h1 v
  have hcap : cn (Cls γ ac j) ≤ card (Pl j) :=
    Nat.le_of_mul_le_mul_right ((cn_sizeClass_mul_le j).trans (h3 j)) (by positivity)
  refine ⟨⟨j, (Fintype.equivFin _).symm ⟨_, (rk_lt hj).trans_le hcap⟩⟩, nth_eq.2 ⟨hj, by simp⟩, ?_⟩
  rintro ⟨i, p⟩ h
  obtain ⟨hi, hp⟩ := nth_eq.1 h
  obtain rfl : i = j := Fin.ext (hi.unique hj)
  exact congrArg _ ((Equiv.eq_symm_apply _).2 (Fin.ext hp.symm))

lemma fn_occupant_lists {N q σ : ℕ} [Fact (2 ≤ q)] (ac : (R → F) → X → Bool → It → Prop) (vl : (R → F) → X → It → V → F)
    (ha : ∀ v b j, Fn q fun κ (_ : Unit) => ind (ac κ v b j)) (hv : ∀ v j k, Fn q fun κ (_ : Unit) => vl κ v j k)
    (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)] (hγ : 1 ≤ γ) (h1 : card It ≤ 2 ^ J) (h2 : ∀ j, card (Pl j) ≤ N)
    (h4 : card X ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q) (h6 : card V ≤ q) (h7 : σ ≤ q) (h8 : 10 ^ 5 ≤ q)
    (h9 : 2 * N ≤ 2 ^ σ) (h10 : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    Fn (N * q ^ 100) fun κ (y : (Σ j, Pl j) × Bool × Fin (2 ^ J * γ + 1) × V) =>
      (occ γ (ac κ) Pl y.1).elim 0 fun v => (nth (ac κ v y.2.1) y.2.2.1).elim 0 (vl κ v) y.2.2.2 := by
  have hc : ∀ j ≤ J, ∀ b, 2 ^ j * cond b 1 γ < 2 ^ J * γ + 1 := fun j hj b =>
    Nat.lt_succ_of_le (Nat.mul_le_mul (p2 hj) (by cases b <;> simp [hγ]))
  have hJ := Nat.le_mul_of_pos_right (2 ^ J) hγ
  have g1 := Fn.bits (s := q) (g := fun κ (y : X × It × (Bool ⊕ Option V)) => y.2.2.elim
    (fun b => ind (ac κ y.1 b y.2.1)) fun o => o.elim 1 (vl κ y.1 y.2.1)) (by
      rintro ⟨v, j, b | _ | k⟩
      exacts [ha .., (Fn.fn_junta Empty.elim fun _ => 1).le (by simp; omega) fun _ => rfl, hv ..])
  have g2 := g1.comp (Fn.pi fun y : X × Bool => Fn.pack (σ := σ) (n := 2 ^ J * γ + 1) (by omega)
    (fun j => (y.1, j, .inl y.2)) fun j k => (y.1, j, .inr k))
  have g3 := g2.comp (Fn.bits (s := 256) (g := fun x (y : X × (Fin (J + 1) ⊕ Bool × Fin (2 ^ J * γ + 1) × V)) =>
    y.2.elim (fun j : Fin (J + 1) => ind ((∀ b, x ((y.1, b), (Fin.mk _ (hc j (by omega) b)), none) = 0) ∧
      (j.1 = 0 ∨ ¬ ∀ b, x ((y.1, b), (Fin.mk _ (hc (j - 1) (by omega) b)), none) = 0)))
      fun z => x ((y.1, z.1), z.2.1, some z.2.2)) (by
    rintro ⟨v, j | z⟩
    · exact Fn.fn_junta (fun z : Bool × Bool => ((v, z.2), cond z.1 (Fin.mk _ (hc j (by omega) z.2))
        (Fin.mk _ (hc (j - 1) (by omega) z.2)), none)) fun x => ind ((∀ b, x (true, b) = 0) ∧
        (j.1 = 0 ∨ ¬ ∀ b, x (false, b) = 0))
    · exact (Fn.fn_junta (fun _ : Unit => _) fun x => x ()).le (by simp) fun _ => rfl))
  have g4 := g3.comp (Fn.pi fun j : Fin (J + 1) => Fn.pack (σ := σ) (n := N) (by omega)
    (fun v => (v, .inl j)) fun v k => (v, .inr k))
  have g5 := g4.comp (Fn.bits fun y : (Σ j, Pl j) × Bool × Fin (2 ^ J * γ + 1) × V => Fn.fn_junta
    (fun _ : Unit => (y.1.1, (Fintype.equivFin _ y.1.2).castLE (h2 _), y.2)) fun x => x ())
  refine g5.le ?_ fun κ => funext fun y => ?_
  · have a1 : J + 1 ≤ q := by have := Nat.lt_two_pow_self (n := J); omega
    have a2 : card (Σ j, Pl j) ≤ N * q ^ 1 := by
      rw [Fintype.card_sigma]
      exact (sum_le_card_nsmul _ _ _ fun j _ => h2 j).trans (by simp; rw [mul_comm]; gcongr)
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_unit]
    have a3 : card It ≤ q := by omega
    clear g1 g2 g3 g4 g5
    generalize 2 ^ J * γ + 1 = K, card (Σ j, Pl j) = P at *
    nb
  have e : ∀ v b i, ((nth (ac κ v b) i).elim (0 : Option V → F) (fun j o => o.elim 1 (vl κ v j)) none = 0) =
      (cn (ac κ v b) ≤ i) := fun v b i => by rw [← nth_none]; cases nth (ac κ v b) i <;> simp
  simp only [pack_nth, Sum.elim_inl, Sum.elim_inr, ind_eq_one', e, Fin.val_castLE]
  change (nth (Cls γ (ac κ) _) _).elim _ _ = Option.elim (β := _ → F) (nth (Cls γ (ac κ) _) _) _ _ _
  cases nth (Cls γ (ac κ) _) _
  · rfl
  · simp only [Option.elim_some]; cases nth (ac κ _ _) _ <;> rfl

end
end AbcFoundations.Diagonal.Wins
