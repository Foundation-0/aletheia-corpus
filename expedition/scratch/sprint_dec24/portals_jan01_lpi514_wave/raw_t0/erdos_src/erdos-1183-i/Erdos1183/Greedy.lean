import Erdos1183.Moment

/-! Pruned moments. The next query may depend on the ordered list of
previous ones. All one-step rejections combined cost at most e on each
outcome. The comparison bound for an entire tuple is needed only at leaves. -/
namespace Erdos1183.Law
open Finset
open scoped Classical
noncomputable section

variable {ι : Type*} {κ : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)]
variable {ν : Type*} [DecidableEq ν] {Ω : Type*} [Fintype Ω]


section Lists
variable {τ : Type*} {μ : Law Ω} {X : Ω → ℝ} {e b : ℝ} {k : ℕ}
    {r : List τ → Finset τ} {F : List τ → Ω → ℝ} {price : List τ → ℝ}

def Prunes (r : List τ → Finset τ) (X : Ω → ℝ) (e : ℝ)
    (F : List τ → Ω → ℝ) (k : ℕ) : Prop :=
  ∀ h : List τ, h.length < k → ∀ x, F h x * max (X x - e) 0 ≤
    ∑ a ∈ r h, F (a::h) x

def Prices (r : List τ → Finset τ) (price : List τ → ℝ) (b : ℝ) (k : ℕ) : Prop :=
  ∀ h : List τ, h.length < k → ∑ a ∈ r h, price (a::h) ≤ price h * b

theorem pruned_integral (pr : Prunes r X e F k) (co : Prices r price b k)
    (hb : 0 ≤ b) (leaf : ∀ h : List τ, h.length = k → μ.E (F h) ≤ price h)
    (l : ℕ) (h : List τ) (hl : h.length + l = k) :
    μ.E (fun x => F h x * (max (X x - e) 0)^l) ≤ price h * b^l := by
  induction l generalizing h with
  | zero =>
    simpa using leaf h hl
  | succ l ih =>
    have hh : h.length < k := by omega
    calc
      _ ≤ μ.E (fun x => ∑ a ∈ r h, F (a::h) x * (max (X x - e) 0)^l) := by
        apply μ.E_mono
        intro x
        rw [← sum_mul, pow_succ', ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (pr h hh x) (pow_nonneg (le_max_right _ _) _)
      _ ≤ (∑ a ∈ r h, price (a::h)) * b^l := by
        rw [μ.E_sum (r h) (fun a x => F (a::h) x * (max (X x - e) 0)^l),sum_mul]
        exact sum_le_sum fun a _ => ih (a::h) (by rw [List.length_cons]; omega)
      _ ≤ price h * b * b^l := mul_le_mul_of_nonneg_right (co h hh) (pow_nonneg hb _)
      _ = _ := by rw [pow_succ',mul_assoc]

theorem pruned_tail {B : Set Ω} {t : ℝ} (ht : 0 ≤ t)
    (bad : ∀ x ∈ B, e + t ≤ X x) (root : ∀ x, ind B x ≤ F [] x)
    (pr : Prunes r X e F k) (co : Prices r price b k)
    (hb : 0 ≤ b) (leaf : ∀ h : List τ, h.length = k → μ.E (F h) ≤ price h) :
    μ.P B * t^k ≤ price [] * b^k := by
  refine le_trans ?_ (pruned_integral pr co hb leaf k [] (by simp))
  rw [mul_comm, P, ← μ.E_mul]
  apply μ.E_mono
  intro x
  have nn := (ind_nn B x).trans (root x)
  rw [mul_comm (t^k)]
  by_cases hx : x ∈ B
  · have hxt : t ≤ max (X x - e) 0 :=
      le_max_of_le_left (by linarith only [bad x hx])
    exact mul_le_mul (root x) (pow_le_pow_left₀ ht hxt k) (pow_nonneg ht _) nn
  · rw [ind_of_notMem hx,zero_mul]
    exact mul_nonneg nn (pow_nonneg (le_max_right _ _) _)

theorem Prices.scale (h : Prices r price b k) {c : ℝ} (hc : 0 ≤ c) :
    Prices r (fun l => c * price l) b k := by
  intro l hl
  rw [← mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h l hl) hc

omit [Fintype Ω] in
theorem Prunes.cut (h : Prunes r X e F k) (A : Set Ω) :
    Prunes r X e (fun l => Law.cut A (F l)) k := by
  intro l hl x
  by_cases hx : x ∈ A
  · simpa [Law.cut,hx] using h l hl x
  · simp [Law.cut,hx]

omit [Fintype Ω] in
/-- Rejections can use a different set for each ordered tuple. -/
theorem prunes_sdiff [DecidableEq τ] (s : Finset τ) (Y : τ → Ω → ℝ)
    (nn : ∀ h x, 0 ≤ F h x)
    (hm : ∀ h : List τ, h.length < k → r h ⊆ s)
    (reject : ∀ h : List τ, h.length < k → ∀ x, ∑ a ∈ s \ r h, Y a x ≤ e)
    (ext : ∀ h : List τ, h.length < k → ∀ a ∈ r h, ∀ x, F h x * Y a x ≤ F (a::h) x) :
    Prunes r (fun x => ∑ a ∈ s, Y a x) e F k := by
  intro h hl x
  by_cases hz : 0 ≤ (∑ a ∈ s, Y a x) - e
  · rw [max_eq_left hz]
    have eq := sum_sdiff (f := fun a => Y a x) (hm h hl)
    have le : (∑ a ∈ s, Y a x) - e ≤ ∑ a ∈ r h, Y a x := by
      linarith only [eq,reject h hl x]
    refine le_trans (mul_le_mul_of_nonneg_left le (nn h x)) ?_
    rw [mul_sum]
    exact sum_le_sum fun a ha => ext h hl a ha x
  · rw [max_eq_right (le_of_not_ge hz),mul_zero]
    exact sum_nonneg fun a _ => nn (a::h) x

theorem prunedRisk {X : (∀ i, κ i) → ℝ} {B : Set (∀ i, κ i)}
    {F : List τ → (∀ i, κ i) → ℝ} {μ : Law (∀ i, κ i)}
    {t δ d : ℝ} {L : ℕ}
    (ht : 0 < t) (hd : 0 ≤ δ)
    (bad : ∀ x ∈ B, e + t ≤ X x) (root : ∀ x, ind B x ≤ F [] x)
    (pr : Prunes r X e F k) (co : Prices r price b k) (hb : 0 ≤ b)
    (leaf : ∀ h : List τ, h.length = k →
      (∃ q : Finset ι, q.card ≤ L ∧ Reads q (F h)) ∧
      (∀ x, 0 ≤ F h x) ∧ μ.E (F h) ≤ price h)
    (hp : Real.exp (δ*L) * price [] * b^k ≤ (1 - Real.exp (-d))*t^k) :
    Risk μ δ B d := by
  intro A hA
  let c := μ.P A * Real.exp (δ*L)
  have hc : 0 ≤ c := mul_nonneg (μ.P_nn _) (Real.exp_pos _).le
  have root' : ∀ x, ind (A ∩ B) x ≤ Law.cut A (F []) x := by
    intro x
    by_cases hx : x ∈ A
    · simpa [ind,Law.cut,hx] using root x
    · simp [ind,Law.cut,hx]
  have leaf' : ∀ h : List τ, h.length = k → μ.E (Law.cut A (F h)) ≤ c * price h := by
    intro h hl
    obtain ⟨⟨q,hq,hr⟩,hn,he⟩ := leaf h hl
    refine (hA q _ hr hn).trans (mul_le_mul ?_ he (μ.E_nn hn) hc)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hq) hd)) (μ.P_nn _)
  apply le_of_mul_le_mul_right _ (pow_pos ht k)
  refine (pruned_tail (B := A ∩ B) ht.le (fun x hx => bad x hx.2) root' (pr.cut A)
    (co.scale hc) hb leaf').trans ?_
  unfold c
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hp (μ.P_nn A)

end Lists
end
end Erdos1183.Law
