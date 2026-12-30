module

public import AbcConjecture.NumberFields.HeightInequalities.Towers.ChartModel.AlgebraicStatements

public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Gate
open MvPolynomial AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.TorusTowers
open Fintype (card)

namespace ChartSizes

section Laws
variable {ι : Type} (hB : BoundedLaws)
include hB

theorem bounded_mono {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded g P) (hg : g ≤ g') : Bounded g' P :=
  (hB ι ι g g' P 0).1 hg h

theorem bounded_zero (g : ℕ) : Bounded g (0 : MvPolynomial ι ℤ) := (hB ι ι g g 0 0).2.1

theorem bounded_X (i : ι) : Bounded 1 (X i : MvPolynomial ι ℤ) := (hB ι ι 1 1 0 0).2.2.1 i

theorem bounded_intCast {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : Bounded g (m : MvPolynomial ι ℤ) := by
  rw [← eq_intCast C m]
  exact (hB ι ι g g 0 0).2.2.2.1 m hm

theorem bounded_one (g : ℕ) : Bounded g (1 : MvPolynomial ι ℤ) := by
  simpa using bounded_intCast hB (g := g) 1 (by simpa using Nat.one_le_two_pow)

theorem bounded_neg {g : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded g P) : Bounded g (-P) :=
  (hB ι ι g g P 0).2.2.2.2.1 h

theorem bounded_add {g : ℕ} {P Q : MvPolynomial ι ℤ} (hP : Bounded g P) (hQ : Bounded g Q) :
    Bounded (g + 1) (P + Q) :=
  (hB ι ι g g P Q).2.2.2.2.2.1 hP hQ

theorem bounded_mul {g g' : ℕ} {P Q : MvPolynomial ι ℤ} (hP : Bounded g P) (hQ : Bounded g' Q) :
    Bounded (g + g') (P * Q) :=
  (hB ι ι g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem bounded_pow {g : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded g P) (k : ℕ) : Bounded (k * g) (P ^ k) :=
  (hB ι ι g g P 0).2.2.2.2.2.2.2.1 h k

theorem bounded_lead {κ : Type} {n g : ℕ} (M : Matrix κ (Fin n) (MvPolynomial ι ℤ)) (hM : ∀ l j, Bounded g (M l j))
    (τ : Fin n → κ) (i : Fin (n + 1)) : Bounded (n * (g + n)) (lead M τ i) := by
  have h := (hB ι (Fin i) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (M.submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le)) fun _ _ => hM _ _
  rw [Fintype.card_fin] at h
  have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.is_lt
  exact bounded_mono hB h (Nat.mul_le_mul hi (Nat.add_le_add_left hi g))
end Laws

variable {σ : Type} [DecidableEq σ] {s s' r r' W : ℕ} (hB : BoundedLaws)
include hB

theorem bounded_forms (κ : Chart σ s s' r) (hL : κ.Legal W) (l : σ ⊕ Fin r) (c : Fin (s + r)) :
    Bounded (W + 2) (κ.forms (genericColumns (σ ⊕ Fin r) s s' r') l c) := by
  have hcol : ∀ l, Bounded 1 (Fin.append ((genericColumns (σ ⊕ Fin r) s s' r').V l)
      (fun j => if l = .inr j then (1 : MvPolynomial (Slot (σ ⊕ Fin r) s s' r') ℤ) else 0) c) := by
    intro l
    induction c using Fin.addCases with
    | left a => rw [Fin.append_left]; exact bounded_X hB _
    | right j =>
      rw [Fin.append_right]
      split_ifs
      · exact bounded_one hB 1
      · exact bounded_zero hB 1
  have he : ∀ l, Bounded W ((κ.e l : ℤ) : MvPolynomial (Slot (σ ⊕ Fin r) s s' r') ℤ) := fun l =>
    bounded_intCast hB _ ((hL.1 l).trans Nat.lt_two_pow_self.le)
  simp only [Chart.forms]
  split_ifs
  · rw [sub_eq_add_neg]
    exact bounded_add hB (bounded_mul hB (he _) (hcol _)) (bounded_neg hB (bounded_mul hB (he _) (hcol _)))
  · exact bounded_mono hB (hcol l) (by omega)

theorem bounded_minors (κ : Chart σ s s' r) (hL : κ.Legal W) :
    (∀ i, Bounded ((s + r) * (W + 2 + (s + r))) (κ.pivot (genericColumns (σ ⊕ Fin r) s s' r') i)) ∧
    ∀ i l, Bounded ((s + r) * (W + 2 + (s + r))) (minor (κ.forms (genericColumns (σ ⊕ Fin r) s s' r')) κ.τ i l) :=
  ⟨fun i => bounded_lead hB _ (bounded_forms hB κ hL) _ i,
    fun i _ => bounded_lead hB _ (bounded_forms hB κ hL) _ i.succ⟩

omit [DecidableEq σ] in
theorem bounded_base (κ : Chart σ s s' r) :
    Bounded (s' * (1 + s')) (κ.base (genericColumns (σ ⊕ Fin r) s s' r')) := by
  have h := (hB (Slot (σ ⊕ Fin r) s s' r') (Fin s') 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Matrix.of fun i j => (genericColumns (σ ⊕ Fin r) s s' r').A (κ.B i) j) fun _ _ => bounded_X hB _
  rwa [Fintype.card_fin] at h

omit [DecidableEq σ] in
theorem bounded_bordered (κ : Chart σ s s' r) (a : Fin r') (l : σ ⊕ Fin r) :
    Bounded ((s' + 1) * (1 + (s' + 1))) (lead (Matrix.of fun l' => Fin.snoc (α := fun _ => MvPolynomial
      (Slot (σ ⊕ Fin r) s s' r') ℤ) ((genericColumns (σ ⊕ Fin r) s s' r').A l')
        ((genericColumns (σ ⊕ Fin r) s s' r').ν l' a)) (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l) (Fin.last _)) := by
  refine bounded_lead hB _ (fun l' j => ?_) _ _
  induction j using Fin.lastCases with
  | last => simp only [Matrix.of_apply, Fin.snoc_last]; exact bounded_X hB _
  | cast j => simp only [Matrix.of_apply, Fin.snoc_castSucc]; exact bounded_X hB _

theorem sizes [Fintype σ] (κ : Chart σ s s' r) (D l' : ℕ) (hs : s' ≤ s + r) (hN : card (σ ⊕ Fin r) = s + r)
    (hL : κ.Legal W) :
    let z := genericColumns (σ ⊕ Fin r) s s' r'
    let b := chartSize (s + r) W D l'
    (∀ i, Bounded b (κ.pivot z i)) ∧ Bounded b (κ.base z) ∧
      (∀ i, Bounded b (κ.entry z i).1 ∧ Bounded b (κ.entry z i).2.1) ∧
      Bounded b (κ.gain z D W l').1 ∧ Bounded b (κ.gain z D W l').2.1 := by
  intro z b
  set N := s + r with hNdef
  have hQ : (N + 2) * (W + N + 2) ≤ b := Nat.le_mul_of_pos_right _ (by omega)
  have hP : N * (W + 2 + N) ≤ b := le_trans (Nat.mul_le_mul (by omega) (by omega)) hQ
  have h1 : 1 ≤ b := le_trans (by nlinarith) hQ
  have hbase : s' * (1 + s') ≤ b := le_trans (Nat.mul_le_mul hs (by omega)) hP
  have hbord : W + (s' + 1) * (1 + (s' + 1)) ≤ b := by
    have : (s' + 1) * (1 + (s' + 1)) ≤ (N + 2) * (N + 2) := Nat.mul_le_mul (by omega) (by omega)
    exact le_trans (by nlinarith) hQ
  have hreal : N + N * (W + 2 + N) ≤ b := le_trans (by nlinarith) hQ
  have hgain : D * (N * 1) + l' * (N * (W + 2 + N)) ≤ b := by
    have h2 : N * (W + 2 + N) ≤ (N + 2) * (W + N + 2) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : N * 1 ≤ (N + 2) * (W + N + 2) := by nlinarith
    have hb : b = (N + 2) * (W + N + 2) * (D + l' + 2) := rfl
    rw [hb]
    nlinarith [Nat.mul_le_mul_left D h3, Nat.mul_le_mul_left l' h2]
  have hden : l' * (N * (W + 2 + N)) ≤ b := le_trans (by omega) hgain
  obtain ⟨hpiv, hmin⟩ := bounded_minors (r' := r') hB κ hL
  have hone : Bounded b (1 : MvPolynomial (Slot (σ ⊕ Fin r) s s' r') ℤ) := bounded_one hB b
  have hx : ∀ l, Bounded b (z.x l) := fun l => bounded_mono hB (bounded_X hB _) h1
  refine ⟨fun i => bounded_mono hB (hpiv i) hP, bounded_mono hB (bounded_base hB κ) hbase, fun i => ?_, ?_, ?_⟩
  · rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | _ | j
    · exact ⟨hone, hone⟩
    · exact ⟨hx l, hone⟩
    · exact ⟨hone, hx l⟩
    · exact ⟨bounded_zero hB b, hone⟩
    · refine ⟨?_, bounded_mono hB (hpiv _) hP⟩
      dsimp only [Chart.entry]
      split_ifs
      · exact bounded_mono hB (hmin _ _) hP
      · exact bounded_zero hB b
    · refine ⟨bounded_mono hB (bounded_mul hB (g := W) ?_ (bounded_bordered hB κ a l)) hbord,
        bounded_mono hB (bounded_base hB κ) hbase⟩
      split_ifs
      · exact bounded_intCast hB _ ((hL.1 _).trans Nat.lt_two_pow_self.le)
      · exact bounded_one hB W
    · refine ⟨?_, bounded_mono hB (hpiv _) hP⟩
      dsimp only [Chart.entry]
      split_ifs
      · exact bounded_zero hB b
      · exact bounded_mono hB (hmin _ _) hP
    · exact ⟨hone, hone⟩
    · refine ⟨bounded_mono hB (hpiv _) hP, bounded_mono hB (bounded_mul hB (g := N) ?_ (hpiv _)) hreal⟩
      split_ifs
      · have h := bounded_intCast hB (ι := Slot (σ ⊕ Fin r) s s' r') (g := N) (2 ^ N) (by simp)
        push_cast at h
        exact h
      · exact bounded_one hB N
  · have hprod := ((hB (Slot (σ ⊕ Fin r) s s' r') (σ ⊕ Fin r) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      Finset.univ (fun l => z.x l) fun l _ => bounded_X hB _).2
    rw [Finset.card_univ, hN] at hprod
    exact bounded_mono hB (bounded_mul hB (bounded_pow hB hprod D) (bounded_pow hB (hpiv _) l')) hgain
  · exact bounded_mono hB (bounded_pow hB (hpiv _) l') hden

end ChartSizes

theorem chartSizes : ChartSizes := by
  intro hB σ _ _ s s' r r' D W l' κ hs hL
  have hN : card (σ ⊕ Fin r) = s + r := by
    simpa using (Fintype.card_congr κ.τ).symm
  have hN' : card σ + r = s + r := by simpa using hN
  rw [hN']
  exact ChartSizes.sizes hB κ D l' (by omega) hN hL

end AbcNumberFields.Extra.Towers.Gate
