import Erdos1183.CleanCard
import Erdos1183.CleanFiber

/-!
Uniform four-site estimate on every interval at least one period long.
All constants, row-length losses, and activity factors are explicit.
-/
namespace Erdos1183.Fast
open Finset

variable {P Q M V g s d n m k : ℕ} {t : Fin k → Fin s}

def site (t : Fin k → Fin s) (i : Fin k) : ℕ := (t i).val

theorem site_mono (ht : StrictMono t) : StrictMono (site t) :=
  fun _ _ h => ht h

abbrev CarryLabel (s k : ℕ) := Fin k → Fin (coordBudget s k)

def interpBudget (s k : ℕ) := ((s^k)^k)^k

theorem interp_card (_ht : StrictMono t) (hs : 1 ≤ s) :
    Fintype.card (Fin k → Fin (spacing (site t))) ≤ interpBudget s k := by
  simp only [Fintype.card_fun, Fintype.card_fin, interpBudget]
  exact Nat.pow_le_pow_left (spacing_le hs (fun j => (t j).isLt.le)) k

def frequencyBudget (s : ℕ) := wordBudget s 4 * interpBudget s 4

def massScale (P Q M V g d : ℕ) := Q^(level P d) * V * min M g

section Four
variable {t : Fin 4 → Fin s}

def freqTag (P Q M V g d : ℕ) [NeZero Q] (ht : StrictMono t) (n : ℕ) :
    CarryLabel s 4 × (Fin 4 → Fin (spacing (site t))) × Fin (g/M+1) :=
  (phaseTag P Q s n d, vectorTag (site_mono ht) (coeff P Q d n),
    residueTag V g M ((n + site t 0 * d) % Q))

theorem freqTag_eq [NeZero Q] (hp : 0 < P) (hq : 0 < Q) (hm : 0 < M)
    (hs : Q = V*g) (hd : V.Coprime (4*d^3)) (ht : StrictMono t)
    (hw : ∀ i, row P Q M s n d (t i) = row P Q M s m d (t i))
    (hc : freqTag P Q M V g d ht n = freqTag P Q M V g d ht m) :
    n ≡ m [MOD Q] ∧ coeff P Q d n = coeff P Q d m := by
  obtain ⟨h₀,h₁⟩ := Prod.mk.inj hc
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h₁
  have he : coeff P Q d n = coeff P Q d m := by
    apply observe_inj (site_mono ht) _ h₁
    funext i
    rw [observe_eq_sum, observe_eq_sum]
    have h := congrArg Prod.fst (hw i)
    rw [row_first hp, row_first hp, phaseCarry_eq h₀] at h
    exact add_left_cancel (add_right_cancel h)
  refine ⟨?_,he⟩
  exact quartic_recover hq hm hs hd (site t 0*d) ((Q*phase3 P d / P^2 : ℕ) : ZMod Q)
    (congrFun he 3) (row_bin (congrArg Prod.snd (hw 0))) h₂

theorem residue_budget (g M : ℕ) : (g/M+1)*min M g ≤ 2*g := by
  rw [add_mul, one_mul, two_mul]
  exact Nat.add_le_add ((Nat.mul_le_mul_left _ (min_le_left _ _)).trans
    (Nat.div_mul_le_self _ _)) (min_le_right _ _)

variable [Fact P.Prime]

theorem four_period (hp : 3 < P) (hq : 0 < Q) (hm : 0 < M)
    (hb : Q^4 ≤ P) (hc : Q.Coprime P)
    (hs : Q = V*g) (hd : V.Coprime (4*d^3)) (ht : StrictMono t)
    (T : Finset ℕ) (hr : ∀ n ∈ T, n < period P Q)
    (hw : ∀ n ∈ T, ∀ m ∈ T, ∀ i, row P Q M s n d (t i) = row P Q M s m d (t i)) :
    massScale P Q M V g d * T.card ≤ (106 * frequencyBudget s) * period P Q := by
  let _ : NeZero Q := ⟨hq.ne'⟩
  have hm_param := hm
  have hsp : 1 ≤ s := Nat.zero_lt_of_lt (t 0).isLt
  have hf := card_by_tag (a := Q^(level P d)) (b := 53*P^2)
    T univ (freqTag P Q M V g d ht) (fun _ _ => mem_univ _) (by
      intro X hx he
      apply phase_fiber hp hq hb hc d X (fun n hn => hr n (hx hn))
      intro n hn m hm
      exact freqTag_eq (by omega) hq hm_param hs hd ht (hw n (hx hn) m (hx hm)) (he n hn m hm))
  have hg : Q^(level P d)*T.card ≤
      frequencyBudget s * (g/M+1) * (53*P^2) := by
    rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin] at hf
    refine hf.trans (Nat.mul_le_mul_right _ ?_)
    rw [frequencyBudget, Nat.mul_assoc]
    exact Nat.mul_le_mul (momentTag_card _ _).le (Nat.mul_le_mul_right _ (interp_card ht hsp))
  calc
    _ = (Q^(level P d)*T.card) * (V*min M g) := by unfold massScale; ring
    _ ≤ (frequencyBudget s * (g/M+1) * (53*P^2)) * (V*min M g) :=
      Nat.mul_le_mul_right _ hg
    _ = (frequencyBudget s * 53 * P^2 * V) * ((g/M+1)*min M g) := by ring
    _ ≤ (frequencyBudget s * 53 * P^2 * V) * (2*g) :=
      Nat.mul_le_mul_left _ (residue_budget _ _)
    _ = _ := by rw [period, hs]; ring

theorem four_interval (hp : 3 < P) (hq : 0 < Q) (hm : 0 < M)
    (hb : Q^4 ≤ P) (hc : Q.Coprime P)
    (hs : Q = V*g) (hd : V.Coprime (4*d^3)) (ht : StrictMono t)
    {a L : ℕ} (hL : period P Q ≤ L) (T : Finset ℕ)
    (hr : ∀ n ∈ T, a ≤ n ∧ n < a+L)
    (hw : ∀ n ∈ T, ∀ m ∈ T, ∀ i, row P Q M s n d (t i) = row P Q M s m d (t i)) :
    massScale P Q M V g d * T.card ≤ 212 * frequencyBudget s * L := by
  have hper : 0 < period P Q := by unfold period; positivity
  let X := T.image (· % period P Q)
  have he : ∀ x ∈ X, ∀ y ∈ X, ∀ i, row P Q M s x d (t i) = row P Q M s y d (t i) := by
    intro x hx y hy i
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
    obtain ⟨m, hm', rfl⟩ := mem_image.mp hy
    rw [row_period (Nat.mod_modEq n (period P Q)), row_period (Nat.mod_modEq m (period P Q))]
    exact hw n hn m hm' i
  have hx : ∀ x ∈ X, x < period P Q := by
    intro x h
    obtain ⟨n,_,rfl⟩ := mem_image.mp h
    exact Nat.mod_lt n hper
  have h := interval_transfer hL T hr (four_period hp hq hm hb hc hs hd ht X hx he)
  rwa [← mul_assoc 2 106, show (2:ℕ)*106=212 by decide] at h

end Four
end Erdos1183.Fast
