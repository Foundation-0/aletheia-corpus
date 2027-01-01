import Erdos1183.Exposure

namespace Erdos1183.Law
open Finset
open scoped Classical
noncomputable section

variable {ι : Type*} {κ : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)]
variable {ν : Type*} [DecidableEq ν] {Ω : Type*} [Fintype Ω]

/-- Restore any deleted set of constraints at their additive log prices. -/
def Ratio (μ : Law Ω) (B : ν → Set Ω) (d : ν → ℝ) (s : Finset ν) : Prop :=
  ∀ t ⊆ s, μ.P (avoid B t) ≤ μ.P (avoid B s) * Real.exp (∑ a ∈ s \ t, d a)

/-- Total log price charged to any one variable. -/
def Load (s : Finset ν) (read : ν → Finset ι) (d : ν → ℝ) (δ : ℝ) : Prop :=
  ∀ i, ∑ a ∈ s with i ∈ read a, d a ≤ δ

omit [Fintype ι] [DecidableEq ν] in
theorem Load.subset {s t : Finset ν} {read : ν → Finset ι} {d : ν → ℝ} {δ : ℝ}
    (h : Load s read d δ) (hn : ∀ a ∈ s, 0 ≤ d a) (ht : t ⊆ s) :
    Load t read d δ := by
  intro i
  refine le_trans ?_ (h i)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ ht)
    (fun a ha _ => hn a (mem_filter.mp ha).1)

omit [Fintype ι] in
theorem Load.touch {s : Finset ν} {read : ν → Finset ι} {d : ν → ℝ} {δ : ℝ}
    (h : Load s read d δ) (hn : ∀ a ∈ s, 0 ≤ d a) (q : Finset ι) :
    ∑ a ∈ s \ s.filter (fun a => Disjoint (read a) q), d a ≤ δ * q.card := by
  let T := s.filter (fun a => Disjoint (read a) q)
  let z (a : ν) (i : ι) : ℝ := if i ∈ read a then d a else 0
  have nz : ∀ a ∈ s, ∀ i, 0 ≤ z a i := by
    intro a ha i
    unfold z
    split
    · exact hn a ha
    · exact le_rfl
  calc
    _ ≤ ∑ a ∈ s \ T, ∑ i ∈ q, z a i := by
      apply sum_le_sum
      intro a ha
      obtain ⟨hs,ht⟩ := mem_sdiff.mp ha
      have hnd : ¬Disjoint (read a) q := fun dh => ht (mem_filter.mpr ⟨hs,dh⟩)
      obtain ⟨i,hi,hq⟩ := not_disjoint_iff.mp hnd
      exact le_trans (by simp [z,hi] : d a ≤ z a i)
        (single_le_sum (f := z a) (fun j _ => nz a hs j) hq)
    _ ≤ ∑ a ∈ s, ∑ i ∈ q, z a i := by
      apply sum_le_sum_of_subset_of_nonneg sdiff_subset
      exact fun a ha _ => sum_nonneg fun j _ => nz a ha j
    _ ≤ ∑ _i ∈ q, δ := by
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      simpa only [sum_filter,z] using h i
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

variable {p : ∀ i, Law (κ i)} {B : ν → Set (∀ i, κ i)} {read : ν → Finset ι}
    {δ : ℝ} {d : ν → ℝ} {s : Finset ν}

omit [Fintype ι] [∀ i, Fintype (κ i)] [DecidableEq ν] in
theorem reads_avoid (hr : ∀ a ∈ s, Reads (κ := κ) (read a) (fun x => x ∈ B a)) :
    Reads (s.biUnion read) (ind (avoid B s)) := by
  intro x y h
  have he : x ∈ avoid B s ↔ y ∈ avoid B s := by
    simp only [avoid,Set.mem_ofPred_eq]
    refine forall_congr' fun a => forall_congr' fun ha => ?_
    have hxy : (x ∈ B a) = (y ∈ B a) := hr a ha x y
      (fun i hi => h i (mem_biUnion.mpr ⟨a,ha,hi⟩))
    rw [hxy]
  simp only [ind,cut,he]

theorem Ratio.control (h : Ratio (product p) B d s)
    (hr : ∀ a ∈ s, Reads (κ := κ) (read a) (fun x => x ∈ B a))
    (hn : ∀ a ∈ s, 0 ≤ d a) (hl : Load s read d δ) :
    Controlled (product p) (avoid B s) δ := by
  intro q f hf hnn
  let T := s.filter fun a => Disjoint (read a) q
  have ht : T ⊆ s := filter_subset _ _
  have hd : Disjoint (T.biUnion read) q := by
    rw [disjoint_left]
    intro i hi hq
    obtain ⟨a,ha,hra⟩ := mem_biUnion.mp hi
    exact disjoint_left.mp (mem_filter.mp ha).2 hra hq
  calc
    _ ≤ (product p).E (cut (avoid B T) f) :=
      (product p).cut_mono (avoid_anti _ ht) hnn
    _ = (product p).P (avoid B T) * (product p).E f := by
      rw [E_cut]
      exact factor p (reads_avoid (fun a ha => hr a (ht ha))) hf hd
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ ((product p).E_nn hnn)
      refine (h T ht).trans ?_
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hl.touch hn q))
        ((product p).P_nn _)

theorem ratio_of_risk (hr : ∀ a ∈ s, Reads (κ := κ) (read a) (fun x => x ∈ B a))
    (hn : ∀ a ∈ s, 0 ≤ d a) (hl : Load s read d δ)
    (hb : ∀ a ∈ s, Risk (product p) δ (B a) (d a)) :
    Ratio (product p) B d s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro t ht
    by_cases eq : t = s
    · subst t
      simp
    obtain ⟨a,ha,hna⟩ :=
      (ssubset_iff_of_subset ht).mp (Finset.ssubset_iff_subset_ne.mpr ⟨ht,eq⟩)
    let r := s.erase a
    have hrs : r ⊆ s := erase_subset _ _
    have htr : t ⊆ r := by
      intro x hx
      exact mem_erase.mpr ⟨fun he => hna (he ▸ hx), ht hx⟩
    have hsr : insert a r = s := insert_erase ha
    have hrr := ih r (erase_ssubset ha) (fun x h => hr x (hrs h))
      (fun x h => hn x (hrs h)) (hl.subset hn hrs) (fun x h => hb x (hrs h))
    have hctrl := hrr.control (fun x h => hr x (hrs h))
      (fun x h => hn x (hrs h)) (hl.subset hn hrs)
    have hprob := hb a ha _ hctrl
    let μ := product p
    have hh : μ.P (avoid B r) * Real.exp (-(d a)) ≤ μ.P (avoid B s) := by
      have eqp : μ.P (avoid B s) + μ.P (avoid B r ∩ B a) = μ.P (avoid B r) := by
        rw [← hsr, avoid_insert]
        exact μ.P_split _ _
      change μ.P _ ≤ μ.P _ * (1 - Real.exp (-d a)) at hprob
      linarith only [eqp,hprob]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at hh
    have hsum : ∑ j ∈ s \ t, d j = d a + ∑ j ∈ r \ t, d j := by
      have hset : s \ t = insert a (r \ t) := by
        ext x
        by_cases h : x = a
        · subst x
          simp [ha,hna]
        · simp [r,h]
      rw [hset,sum_insert]
      simp [r]
    calc
      _ ≤ _ := hrr t htr
      _ ≤ (μ.P (avoid B s) * Real.exp (d a)) * Real.exp (∑ j ∈ r \ t, d j) :=
        mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
      _ = _ := by rw [hsum,Real.exp_add,mul_assoc]

theorem Ratio.positive {μ : Law Ω} {B : ν → Set Ω}
    (h : Ratio μ B d s) : 0 < μ.P (avoid B s) := by
  have hh := h ∅ (empty_subset _)
  rw [avoid_empty, P_univ] at hh
  exact lt_of_le_of_ne (μ.P_nn _) (by
    intro e
    rw [← e, zero_mul] at hh
    exact (not_le.mpr (by norm_num : (0 : ℝ) < 1)) hh)

theorem Controlled.query {μ : Law (∀ i, κ i)} {A : Set (∀ i, κ i)}
    (h : Controlled μ A δ) (hpos : 0 < μ.P A)
    {q : Finset ι} {f : (∀ i, κ i) → ℝ} (hr : Reads q f) (hnn : ∀ x, 0 ≤ f x) :
    (μ.cond hpos).E f ≤ Real.exp (δ*q.card) * μ.E f := by
  rw [μ.E_cond,div_le_iff₀ hpos,mul_comm _ (μ.P A), ← mul_assoc]
  exact h q f hr hnn

/-- Local lemma including the distortion bound for every nonnegative query. -/
theorem localLemma (hr : ∀ a ∈ s, Reads (κ := κ) (read a) (fun x => x ∈ B a))
    (hn : ∀ a ∈ s, 0 ≤ d a) (hl : Load s read d δ)
    (hb : ∀ a ∈ s, Risk (product p) δ (B a) (d a)) :
    ∃ μ : Law (∀ i, κ i),
      (∀ x, 0 < μ.mass x → x ∈ avoid B s) ∧
      (∀ (q : Finset ι) (f : (∀ i, κ i) → ℝ), Reads q f → (∀ x, 0 ≤ f x) →
           μ.E f ≤ Real.exp (δ*q.card) * (product p).E f) := by
  have h := ratio_of_risk hr hn hl hb
  exact ⟨(product p).cond h.positive, fun _ => (product p).cond_support h.positive,
    fun _ _ => (h.control hr hn hl).query h.positive⟩

end
end Erdos1183.Law
