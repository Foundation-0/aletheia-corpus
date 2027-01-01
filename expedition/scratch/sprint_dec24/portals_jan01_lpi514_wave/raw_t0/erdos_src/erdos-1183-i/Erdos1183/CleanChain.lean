import Erdos1183.CleanFresh

/-!
All post-supermask thinnings through the current trial. Each site
queries a finite intersection of independent table entries. Reused
entries *within* such a conjunction are counted once.
-/
namespace Erdos1183.Near
open Finset Law
open scoped Classical
noncomputable section

variable {s b : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι] {p : Bank ι}
  {I D : Sites s} {rate e u : ℝ} {slots : Fin s → Finset ι}
  {B : Set (ι → Bool)}

def passes (q : Finset ι) : Set (ι → Bool) := {x | ∀ k ∈ q, x k = true}

omit [DecidableEq ι] [Fintype ι] in
theorem reads_passes (q : Finset ι) :
    Reads (κ := fun _ : ι => Bool) q (fun x => x ∈ passes q) := by
  intro x y he
  exact propext ⟨fun hx k hk => (he k hk).symm.trans (hx k hk),
    fun hy k hk => (he k hk).trans (hy k hk)⟩

omit [DecidableEq ι] [Fintype ι] in
theorem passes_ind (q : Finset ι) (x : ι → Bool) :
    ind (passes q) x = ∏ i ∈ q, ind {b : Bool | b = true} (x i) := by
  by_cases hx : x ∈ passes q
  · rw [ind_of_mem hx]
    exact (prod_eq_one (fun i hi => ind_of_mem (hx i hi))).symm
  · rw [ind_of_notMem hx]
    change ¬ ∀ k ∈ q, x k = true at hx
    push Not at hx
    obtain ⟨k,hk,he⟩ := hx
    have hz : ind {b : Bool | b = true} (x k) = 0 :=
      ind_of_notMem (show x k ∉ {b : Bool | b = true} from he)
    exact (prod_eq_zero (f := fun i => ind {b : Bool | b = true} (x i)) hk hz).symm

theorem Bank.passes_price (p : Bank ι) (q : Finset ι) :
    p.law.P (passes q) = ∏ k ∈ q, (p k).1 := by
  have he := funext (passes_ind q)
  rw [P,he, Bank.law, E_prod p.trial q (fun _ => ind {b : Bool | b = true})]
  exact prod_congr rfl fun _ _ => coin_yes _

theorem chain_lower (p : Bank ι) (he : 0 ≤ e) (he' : e ≤ 1)
    (hs : Separate I slots) (hr : ∀ i ∈ I, rate ≤ ∏ k ∈ slots i, (p k).1)
    (hu : u ≤ I.card*rate) (hb : (b:ℝ) ≤ (1-e)*u)
    (bad : ∀ x ∈ B, (select I (fun i => passes (slots i)) x).card < b) :
    p.law.P B ≤ Real.exp (-(e^2)*u/4) := by
  let A := fun i => passes (slots i)
  let f := fun i => ind (A i)
  have hread : ∀ i ∈ I, Reads (κ := fun _ : ι => Bool) (slots i) (f i) :=
    fun i _ => readInd (reads_passes _)
  have hm : u ≤ ∑ i ∈ I, p.law.E (f i) := by
    calc
      _ ≤ I.card*rate := hu
      _ = ∑ _ ∈ I, rate := by simp
      _ ≤ _ := by
        refine sum_le_sum fun i hi => ?_
        change rate ≤ p.law.P (passes (slots i))
        rw [p.passes_price]
        exact hr i hi
  have hbad : ∀ x ∈ B, (∑ i ∈ I, f i x) ≤ (1-e)*u := by
    intro x hx
    change tally I A x ≤ _
    rw [tally_eq]
    exact (Nat.cast_le.mpr (bad x hx).le).trans hb
  unfold Bank.law
  simpa only [mul_one] using lower_tail p.trial (M := 1) (by norm_num) he he' hread hs
    (fun _ _ _ => ⟨ind_nn _ _,ind_le _ _⟩) hm hbad

theorem empty_mass {Ω : Type*} [Fintype Ω] (μ : Law Ω) : μ.P ∅ = 0 := by
  simp [P,Law.E,ind,cut]

/-- The entering mask can be the actual Z mask, with arbitrary
dependence on the already frozen Y process and old observations. -/
theorem chain_charge {old ext : Finset ι} {f : (ι → Bool) → ℝ}
    {Z M : (ι → Bool) → Sites s}
    (hf : Reads old f) (hn : ∀ x, 0 ≤ f x) (ha : Avoids slots D old)
    (hz : Reads ext Z) (hd : Avoids slots D ext)
    (he : 0 ≤ e) (he' : e ≤ 1) (hb : (b:ℝ) ≤ (1-e)*u)
    (hs : Separate (univ \ D) slots) (hr : ∀ i ∉ D, rate ≤ ∏ k ∈ slots i, (p k).1)
    (hu : ∀ x ∈ B, u ≤ ((Z x \ D).card:ℝ)*rate)
    (hm : ∀ x ∈ B, select (Z x \ D) (fun i => passes (slots i)) x ⊆ M x)
    (bad : ∀ x ∈ B, (M x).card < b) :
    p.law.E (fun x => f x * ind B x) ≤ Real.exp (-(e^2)*u/4) * p.law.E f := by
  refine slice_flat p.trial hf ha.fresh hn ?_
  intro x _
  let q := openSlots slots D
  by_cases hne : (sectionAt B q x).Nonempty
  · obtain ⟨y,hy⟩ := hne
    have h₀ := hu (renew q x y) hy
    rw [fixed hz hd.fresh] at h₀
    have hsub : Z x \ D ⊆ univ \ D := by
      intro i hi
      exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hi).2⟩
    refine chain_lower p he he' (hs.mono hsub) (fun i hi => hr i (mem_sdiff.mp hi).2)
      h₀ hb ?_
    intro v hv
    refine lt_of_le_of_lt (card_le_card ?_) (bad (renew q x v) hv)
    apply Subset.trans _ (hm _ hv)
    intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨?_,?_⟩
    · rwa [fixed hz hd.fresh]
    · exact (redrawn (reads_passes (slots i))
        (openSlots.mem (mem_sdiff.mp hi).2) x v).mpr hp
  · change p.law.P (sectionAt B q x) ≤ _
    rw [Set.not_nonempty_iff_eq_empty.mp hne]
    rw [empty_mass]
    exact (Real.exp_pos _).le

end
end Erdos1183.Near
