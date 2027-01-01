import Erdos1183.Bernoulli
import Erdos1183.CleanMasks

/-!
Rows with a repeated key. Each key class contains at most two sites.
Coincident sites may ask for different outcomes. The lower tail uses
their actual weighted contribution, not half the expected count.
-/
namespace Erdos1183.Near
open Finset Law
open scoped Classical
noncomputable section

variable {s : ℕ} {K : Type*} [DecidableEq K]
    {Ω : Type*} {ι : Type*} {κ : ι → Type*}

def bucket (I : Sites s) (key : Fin s → K) (k : K) := I.filter fun i => key i = k

def Double (key : Fin s → K) : Prop := ∀ k, (bucket univ key k).card ≤ 2

theorem Double.bound {key : Fin s → K} (h : Double key) (I : Sites s) (k : K) :
    (bucket I key k).card ≤ 2 :=
  (card_le_card (filter_subset_filter _ (subset_univ I))).trans (h k)

theorem Double.image {key : Fin s → K} (h : Double key) (I : Sites s) :
    I.card ≤ (I.image key).card * 2 := by
  rw [card_eq_sum_card_image key I]
  refine (sum_le_sum fun k _ => h.bound I k).trans_eq ?_
  simp

def select (I : Sites s) (A : Fin s → Set Ω) (x : Ω) : Sites s :=
  I.filter fun i => x ∈ A i

def tally (I : Sites s) (A : Fin s → Set Ω) (x : Ω) : ℝ :=
  ∑ i ∈ I, ind (A i) x

theorem tally_eq (I : Sites s) (A : Fin s → Set Ω) (x : Ω) :
    tally I A x = ((select I A x).card : ℝ) := by
  unfold tally select
  simp only [ind,cut,sum_boole]

theorem tally_split (I : Sites s) (key : Fin s → K) (A : Fin s → Set Ω) (x : Ω) :
    (∑ k ∈ I.image key, tally (bucket I key k) A x) = tally I A x := by
  unfold bucket tally
  have hm : Set.MapsTo key ↑I ↑(I.image key) := fun _ hi => mem_image_of_mem _ hi
  exact sum_fiberwise_of_maps_to hm (fun i => ind (A i) x)

theorem tally_mean [Fintype Ω] (μ : Law Ω) (I : Sites s) (A : Fin s → Set Ω) :
    μ.E (tally I A) = ∑ i ∈ I, μ.P (A i) :=
  μ.E_sum I (fun i => ind (A i))

theorem bucket_read {I : Sites s} {key : Fin s → K}
    {A : Fin s → Set (∀ i, κ i)} {q : K → Finset ι}
    (hr : ∀ i ∈ I, Reads (q (key i)) (ind (A i))) (k : K) :
    Reads (q k) (tally (bucket I key k) A) := by
  intro x y he
  apply sum_congr rfl
  intro i hi
  obtain ⟨hi',hk⟩ := mem_filter.mp hi
  rw [← hk] at he
  exact hr i hi' x y he

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)]

theorem bucket_lower (p : ∀ i, Law (κ i)) {I : Sites s} {key : Fin s → K}
    {A : Fin s → Set (∀ i, κ i)} {q : K → Finset ι} {B : Set (∀ i, κ i)}
    {rate m e : ℝ} (hk : Double key) (he : 0 ≤ e) (he' : e ≤ 1)
    (hr : ∀ i ∈ I, Reads (q (key i)) (ind (A i)))
    (hd : Separate (I.image key) q) (hl : ∀ i ∈ I, rate ≤ (product p).P (A i))
    (hm : m ≤ I.card * rate)
    (bad : ∀ x ∈ B, ((select I A x).card : ℝ) ≤ (1-e)*m) :
    (product p).P B ≤ Real.exp (-(e^2)*m/8) := by
  let f := fun k => tally (bucket I key k) A
  have hf : ∀ k ∈ I.image key, ∀ x, 0 ≤ f k x ∧ f k x ≤ 2 := by
    intro k _ x
    rw [show f k x = _ from tally_eq _ _ _]
    have hu : (select (bucket I key k) A x).card ≤ 2 :=
      (card_filter_le _ _).trans (hk.bound I k)
    exact ⟨Nat.cast_nonneg _,by exact_mod_cast hu⟩
  have hμ : m ≤ ∑ k ∈ I.image key, (product p).E (f k) := by
    rw [← (product p).E_sum]
    have hsum : (fun x => ∑ k ∈ I.image key, f k x) = tally I A :=
      funext (tally_split I key A)
    rw [hsum, tally_mean]
    calc
      _ ≤ I.card * rate := hm
      _ = ∑ _ ∈ I, rate := by simp
      _ ≤ _ := sum_le_sum hl
  have hb : ∀ x ∈ B, ∑ k ∈ I.image key, f k x ≤ (1-e)*m := by
    intro x hx
    rw [show (∑ k ∈ I.image key, f k x) = _ from tally_split I key A x, tally_eq]
    exact bad x hx
  simpa only [show (4:ℝ)*2=8 by norm_num] using lower_tail p (M := 2) (by norm_num) he he'
    (fun k _ => bucket_read hr k) hd hf hμ hb

theorem bucket_upper (p : ∀ i, Law (κ i)) {I : Sites s} {key : Fin s → K}
    {H : K → Set (∀ i, κ i)} {q : K → Finset ι} {B : Set (∀ i, κ i)}
    {rate t u : ℝ} (hk : Double key) (ht : 0 ≤ t) (ha : 0 ≤ rate)
    (hr : ∀ k ∈ I.image key, Reads (q k) (ind (H k)))
    (hd : Separate (I.image key) q)
    (hl : ∀ k ∈ I.image key, (product p).P (H k) ≤ rate)
    (bad : ∀ x ∈ B, u ≤ ((select I (H ∘ key) x).card : ℝ)) :
    (product p).P B ≤ Real.exp (Real.exp (t*2)*(I.card*rate) - t*u) := by
  let f := fun k => tally (bucket I key k) (H ∘ key)
  have hread : ∀ k ∈ I.image key, Reads (q k) (f k) := by
    intro k _
    exact bucket_read (fun i hi => hr _ (mem_image_of_mem _ hi)) k
  have hf : ∀ k ∈ I.image key, ∀ x, f k x ≤ 2 * ind (H k) x := by
    intro k _ x
    have he : f k x = ∑ _ ∈ bucket I key k, ind (H k) x := by
      apply sum_congr rfl
      intro i hi
      rw [Function.comp_apply, (mem_filter.mp hi).2]
    rw [he, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk.bound I k) (ind_nn _ _)
  have hμ : ∑ k ∈ I.image key, (product p).P (H k) ≤ I.card * rate := by
    refine (sum_le_sum hl).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_image_le (s := I) (f := key))) ha
  apply weighted_upper_tail p ht hread hd hf hμ
  intro x hx
  rw [show (∑ k ∈ I.image key, f k x) = _ from tally_split I key (H ∘ key) x, tally_eq]
  exact bad x hx

end
end Erdos1183.Near
