import Erdos1183.CleanChain
import Erdos1183.CleanFreshCharge

/-!
A late charge occurs once at each affected fresh site. The intervening
height events at a single site need not be independent. The earlier
row weights are read on a disjoint set of coordinates.
-/
namespace Erdos1183.Near
open Finset Law
open scoped Classical
noncomputable section

variable {s d m b : ℕ} {Ω ι T : Type*} {I : Sites s} {H : Fin s → Set Ω}

def toll (I : Sites s) (H : Fin s → Set Ω) (x : Ω) :=
  ∏ i ∈ I, (1 + ind (H i) x)

theorem toll_nn (I : Sites s) (H : Fin s → Set Ω) (x : Ω) : 0 ≤ toll I H x :=
  prod_nonneg fun _ _ => add_nonneg zero_le_one (ind_nn _ _)

theorem toll_eq (I : Sites s) (H : Fin s → Set Ω) (x : Ω) :
    toll I H x = 2^(select I H x).card := by
  rw [← tilt_prod (2:ℝ)]
  apply prod_congr rfl
  intro i _
  by_cases he : x ∈ H i <;> simp [he,tilt]
  norm_num

variable [Fintype ι] [DecidableEq ι] {p : Bank ι}
    {loss : Fin s → Set (ι → Bool)} {slots : Fin s → Finset ι}
    {f : (ι → Bool) → ℝ} {old : Finset ι} {fee : Fin s → ℝ}

omit [Fintype ι] in
theorem toll_reads (hr : ∀ i ∈ I, Reads (κ := fun _ : ι => Bool) (slots i)
    (fun x => x ∈ loss i)) :
    Reads (I.biUnion slots) (toll I loss) := by
  refine reads_prod (f := fun i x => 1 + ind (loss i) x) ?_
  intro i hi x y he
  exact congrArg (fun t => (1:ℝ) + t) (readInd (hr i hi) x y he)

theorem toll_price (hf : Reads old f) (hn : ∀ x, 0 ≤ f x)
    (ha : Disjoint old (I.biUnion slots))
    (hr : ∀ i ∈ I, Reads (κ := fun _ : ι => Bool) (slots i) (fun x => x ∈ loss i))
    (hs : Separate I slots)
    (hp : ∀ i ∈ I, p.law.P (loss i) ≤ fee i) :
    p.law.E (fun x => f x * toll I loss x) ≤ (∏ i ∈ I, (1 + fee i)) * p.law.E f := by
  rw [mul_comm, Bank.law, factor p.trial hf (toll_reads hr) ha]
  refine mul_le_mul_of_nonneg_left ?_ ((product p.trial).E_nn hn)
  let h := fun i x => 1 + ind (loss i) x
  have hh : ∀ i ∈ I, Reads (κ := fun _ : ι => Bool) (slots i) (h i) := by
    intro i hi x y he
    unfold h
    rw [readInd (hr i hi) x y he]
  unfold toll
  rw [factors p.trial hh hs]
  apply prod_le_prod₀ (fun _ _ => (product p.trial).E_nn
    (fun _ => add_nonneg zero_le_one (ind_nn _ _)))
  intro i hi
  rw [Law.E_add, Law.E_const]
  exact add_le_add le_rfl (hp i hi)

def potential (ts : Finset T) (openY : T → Prop) (gates : T → Finset ι) : Set (ι → Bool) :=
  someHit ts fun t => {x | openY t ∧ x ∈ passes (gates t)}

theorem potential_price (p : Bank ι) (ts : Finset T) (openY : T → Prop) (gates : T → Finset ι) :
    p.law.P (potential ts openY gates) ≤
      ∑ t ∈ ts, (if openY t then (∏ k ∈ gates t, (p k).1) else 0) := by
  apply hit_price
  intro t _
  by_cases he : openY t
  · simp only [he,true_and,↓reduceIte]
    exact (p.passes_price _).le
  · simp only [he,false_and,↓reduceIte]
    change p.law.P ∅ ≤ 0
    exact (empty_mass _).le

omit [Fintype ι] in
theorem potential_reads (ts : Finset T) (openY : T → Prop) (gates : T → Finset ι) :
    Reads (κ := fun _ : ι => Bool) (ts.biUnion gates)
      (fun x => x ∈ potential ts openY gates) := by
  apply hit_reads
  intro t ht x y he
  have h : (x ∈ passes (gates t)) = (y ∈ passes (gates t)) :=
    reads_passes _ x y fun _ hk => he _ (mem_biUnion.mpr ⟨t,ht,hk⟩)
  simp only [Set.mem_ofPred_eq,h]

end
end Erdos1183.Near
