import Erdos1183.CleanHamming

/-!
The G signs in a fresh term may meet previous signs on at most d
sites. A mask of further free sites is chosen without the fresh signs.
Its price is exactly one factor two per site, with no entropy term.
-/
namespace Erdos1183.Near
open Finset Law
open scoped Classical
noncomputable section

def hammingFee (n : ℝ) (m : ℕ) : ℝ := if m = 0 then 1 else n^m * Real.exp 1

def freshPrice (n : ℝ) (s m d : ℕ) : ℝ := hammingFee n m * (1/2:ℝ)^s * 2^d

theorem hammingFee_nn {n : ℝ} (hn : 1 ≤ n) (m : ℕ) : 0 ≤ hammingFee n m := by
  have : 0 < n := zero_lt_one.trans_le hn
  unfold hammingFee
  split <;> positivity

theorem freshPrice_nn {n : ℝ} (hn : 1 ≤ n) (s m d : ℕ) : 0 ≤ freshPrice n s m d :=
  mul_nonneg (mul_nonneg (hammingFee_nn hn m) (by positivity)) (by positivity)

theorem freshPrice_bound {n : ℝ} {s d c : ℕ} (hn : 1 ≤ n) (m : ℕ) (h : s ≤ c+d) :
    hammingFee n m * (1/2:ℝ)^c ≤ freshPrice n s m d := by
  have ht := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) h
  rw [pow_add] at ht
  have he : (1/2:ℝ)^c ≤ (1/2:ℝ)^s * 2^d := by
    rw [show (1/2:ℝ)^d = (2^d)⁻¹ by rw [one_div,inv_pow],← div_eq_mul_inv,div_le_iff₀ (by positivity : (0:ℝ) < 2^d)] at ht
    exact ht
  rw [freshPrice,mul_assoc]
  exact mul_le_mul_of_nonneg_left he (hammingFee_nn hn m)

structure Fresh (s : ℕ) (ι : Type*) where
  key : Fin s → ι
  stale : Sites s

namespace Fresh

variable {s m d : ℕ} {ι : Type*} [DecidableEq ι] (a : Fresh s ι)

def known (M : Sites s) := (univ \ a.stale) \ M

def scope := (univ \ a.stale).image a.key

def near (x : ι → Bool) (req : Word s) (M : Sites s) (m : ℕ) :=
  (select (a.known M) (fun i => ask (a.key i) (req i)) x).card ≤ m

structure Valid (p : Bank ι) (d : ℕ) : Prop where
  small : a.stale.card ≤ d
  unique : ∀ i ∉ a.stale, ∀ j ∉ a.stale, i ≠ j → a.key i ≠ a.key j
  fair : ∀ i ∉ a.stale, (p (a.key i)).1 = 1/2

omit [DecidableEq ι] in
theorem from_errors {x : ι → Bool} {w z : Word s} {M : Sites s}
    (h : (errors (flip w (draw a.key x)) z \ M).card ≤ m) :
    a.near x (opposite w z) M m := by
  refine le_trans (card_le_card ?_) h
  intro i hi
  obtain ⟨hi,hx⟩ := mem_filter.mp hi
  have he : i ∈ select univ (fun i => ask (a.key i) (opposite w z i)) x :=
    mem_filter.mpr ⟨mem_univ _,hx⟩
  rw [ask_mismatch,univ_inter,univ_inter] at he
  exact mem_sdiff.mpr ⟨he,(mem_sdiff.mp hi).2⟩

theorem near_renew (x y : ι → Bool) (req : Word s) (M : Sites s) (m : ℕ) :
    a.near (renew a.scope x y) req M m = a.near y req M m := by
  have he : select (a.known M) (fun i => ask (a.key i) (req i)) (renew a.scope x y) =
      select (a.known M) (fun i => ask (a.key i) (req i)) y := by
    apply filter_congr
    intro i hi
    have hk : a.key i ∈ a.scope := mem_image_of_mem _ (mem_sdiff.mp hi).1
    simp only [ask,Set.mem_ofPred_eq,renew_inside hk]
  rw [near,near,he]

variable {a} {p : Bank ι} {n : ℝ} {M : Sites s} {req : Word s} {B : Set (ι → Bool)}

omit [DecidableEq ι] in
theorem Valid.size (h : a.Valid p d) (M : Sites s) : s ≤ (a.known M).card + (d+M.card) := by
  have h₁ := cut_cost (A := (univ:Sites s)) (I := a.stale)
  have h₂ := cut_cost (A := univ \ a.stale) (I := M)
  have hs := h.small
  simp only [card_univ,Fintype.card_fin] at h₁
  unfold known
  omega

variable [Fintype ι]

theorem Valid.price (h : a.Valid p d) (hn : 1 ≤ n) (hs : (s:ℝ) ≤ n)
    (hb : ∀ x ∈ B, a.near x req M m) :
    p.law.P B ≤ freshPrice n s m d * 2^M.card := by
  let J := a.known M
  let A := fun i => ask (a.key i) (req i)
  let q := fun i => ({a.key i} : Finset ι)
  have open₀ : ∀ i ∈ J, i ∉ a.stale :=
    fun _ hi => (mem_sdiff.mp (mem_sdiff.mp hi).1).2
  have hr : ∀ i ∈ J, Reads (κ := fun _ : ι => Bool) (q i) (fun x => x ∈ A i) :=
    fun _ _ => ask_reads _ _
  have hd : Separate J q := by
    intro i hi j hj he
    simpa [q] using h.unique i (open₀ i hi) j (open₀ j hj) he
  have hp : ∀ i ∈ J, (product p.trial).P (A i) = 1/2 := by
    intro i hi
    change p.law.P (ask (a.key i) _) = _
    rw [p.asks,h.fair i (open₀ i hi)]
    split <;> norm_num
  have hc : (J.card:ℝ) ≤ n := le_trans (Nat.cast_le.mpr
    (show J.card ≤ s from (card_le_univ J).trans_eq (Fintype.card_fin _))) hs
  have hbad : ∀ x ∈ B, (select J A x).card ≤ m := hb
  calc
    _ ≤ hammingFee n m * (1/2:ℝ)^J.card := by
      by_cases he : m = 0
      · rw [he,hammingFee,ite_eq_left rfl,one_mul]
        subst m
        exact hamming_zero p.trial hr hd hp hbad
      · rw [hammingFee,ite_eq_right he]
        exact hamming p.trial hn hc hr hd hp hbad
    _ ≤ freshPrice n s m (d+M.card) := freshPrice_bound hn _ (h.size M)
    _ = _ := by simp only [freshPrice,pow_add,mul_assoc]



theorem Valid.price_trim (h : a.Valid p d) (hn : 1 ≤ n) (hs : (s:ℝ) ≤ n)
    (hb : ∀ x ∈ B, a.near x req M m) :
    p.law.P B ≤ freshPrice n s m d * 2^(M \ a.stale).card := by
  have he : a.known (M \ a.stale) = a.known M := by
    ext i
    simp only [known,mem_sdiff,mem_univ]
    tauto
  refine h.price (req := req) hn hs ?_
  intro x hx
  rw [near,he]
  exact hb x hx

end Fresh
end
end Erdos1183.Near
