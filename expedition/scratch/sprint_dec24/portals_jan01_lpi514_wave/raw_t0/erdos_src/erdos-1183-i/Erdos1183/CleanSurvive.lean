import Erdos1183.CleanBuckets

/-!
An initiating disagreement is certified either deterministically or by
a private coin. At its own site it is independent of every later gate.
Different sites with the same W key can be dependent throughout.
-/
namespace Erdos1183.Near
open Finset Law
open scoped Classical
noncomputable section

variable {s m : ℕ} {Ω : Type*} {T : Type*} {ι : Type*} {κ : ι → Type*}
  {K : Type*} [DecidableEq K] {r : Finset ι} {A : Set (∀ i, κ i)}

theorem readInd (hr : Reads r (fun x => x ∈ A)) : Reads r (ind A) := by
  intro x y he
  have h : (x ∈ A) = (y ∈ A) := hr x y he
  by_cases hx : x ∈ A
  · rw [ind_of_mem hx, ind_of_mem (h.mp hx)]
  · rw [ind_of_notMem hx, ind_of_notMem (fun hy => hx (h.mpr hy))]

def someHit (ts : Finset T) (H : T → Set Ω) := {x | ∃ t ∈ ts, x ∈ H t}

theorem hit_price [Fintype Ω] (μ : Law Ω) {ts : Finset T} {H : T → Set Ω}
    {cost : T → ℝ} (h : ∀ t ∈ ts, μ.P (H t) ≤ cost t) :
    μ.P (someHit ts H) ≤ ∑ t ∈ ts, cost t := by
  refine le_trans ?_ (sum_le_sum h)
  change μ.E _ ≤ ∑ t ∈ ts, μ.E (ind (H t))
  rw [← μ.E_sum]
  apply μ.E_mono
  intro x
  by_cases hx : x ∈ someHit ts H
  · obtain ⟨t,ht,hx'⟩ := hx
    exact le_trans (ind_le _ _) (by
      rw [← ind_of_mem hx']
      exact single_le_sum (fun j _ => ind_nn (H j) x) ht)
  · rw [ind_of_notMem hx]
    exact sum_nonneg fun _ _ => ind_nn _ _

theorem hit_reads {ts : Finset T} {H : T → Set (∀ i, κ i)}
    (h : ∀ t ∈ ts, Reads r (fun x => x ∈ H t)) :
    Reads r (fun x => x ∈ someHit ts H) := by
  intro x y he
  exact propext ⟨fun ⟨t,ht,hx⟩ => ⟨t,ht,(h t ht x y he).mp hx⟩,
    fun ⟨t,ht,hy⟩ => ⟨t,ht,(h t ht x y he).mpr hy⟩⟩

theorem readSaved [DecidableEq ι] {u : Finset ι} {B : Set (∀ i, κ i)}
    (ha : Reads r (fun x => x ∈ A)) (hb : Reads u (fun x => x ∈ B)) :
    Reads (r ∪ u) (fun x => x ∈ A \ B) := by
  intro x y he
  have ea : (x ∈ A) = (y ∈ A) := ha x y fun i hi => he _ (mem_union_left _ hi)
  have eb : (x ∈ B) = (y ∈ B) := hb x y fun i hi => he _ (mem_union_right _ hi)
  simp only [Set.mem_sdiff,ea,eb]

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)]

theorem saved_price (p : ∀ i, Law (κ i)) {u : Finset ι} {B : Set (∀ i, κ i)}
    (ha : Reads r (fun x => x ∈ A)) (hb : Reads u (fun x => x ∈ B))
    (hd : Disjoint r u) :
    (product p).P (A \ B) = (product p).P A * (1 - (product p).P B) := by
  have he : ind (A ∩ B) = fun x => ind A x * ind B x := by
    ext x
    by_cases h : x ∈ A <;> by_cases k : x ∈ B <;> simp [ind,cut,h,k]
  have hh := (product p).P_split A B
  have hf : (product p).P (A ∩ B) = (product p).P A * (product p).P B := by
    rw [P,he,factor p (readInd ha) (readInd hb) hd]
    rfl
  linarith only [hh,hf]

theorem saved_lower (p : ∀ i, Law (κ i)) {I : Sites s}
    {key : Fin s → K} {q : K → Finset ι}
    {seed loss : Fin s → Set (∀ i, κ i)} {start stop : Fin s → Finset ι}
    {B : Set (∀ i, κ i)} {rate u : ℝ}
    (hk : Double key) (hd : Separate (I.image key) q)
    (hscope : ∀ i ∈ I, start i ∪ stop i ⊆ q (key i))
    (hf : ∀ i ∈ I, Disjoint (start i) (stop i))
    (hseed : ∀ i ∈ I, Reads (start i) (fun x => x ∈ seed i))
    (hloss : ∀ i ∈ I, Reads (stop i) (fun x => x ∈ loss i))
    (ha : ∀ i ∈ I, rate ≤ (product p).P (seed i))
    (hb : ∀ i ∈ I, (product p).P (loss i) ≤ 1/2)
    (hu : u ≤ I.card * (rate/2)) (hm : (m:ℝ) ≤ u/2)
    (bad : ∀ x ∈ B, (select I (fun i => seed i \ loss i) x).card ≤ m) :
    (product p).P B ≤ Real.exp (-u/32) := by
  rw [show -u/32 = -(1/2:ℝ)^2*u/8 by ring]
  refine bucket_lower (A := fun i => seed i \ loss i) p hk
    (by norm_num) (by norm_num) ?_ hd ?_ hu ?_
  · intro i hi
    exact (readInd (readSaved (hseed i hi) (hloss i hi))).mono (hscope i hi)
  · intro i hi
    rw [saved_price p (hseed i hi) (hloss i hi) (hf i hi),div_eq_mul_one_div]
    exact mul_le_mul (ha i hi) (by linarith only [hb i hi]) (by norm_num)
      ((product p).P_nn _)
  · intro x hx
    exact (Nat.cast_le.mpr (bad x hx)).trans (by linarith only [hm])

end
end Erdos1183.Near
