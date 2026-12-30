module

public import AbcConjecture.Foundations.HarderNarasimhan.RankTwoSections.Splitting

@[expose] public section

open Polynomial
noncomputable section
namespace AbcFoundations.JetTheory.RankTwoSections

variable {k : Type} [Field k] {ι : Type}

open Classical in
def lack (a : ℕ) (b l : OnePoint k) (f g : k[X]) : ℕ :=
  if lineVanishingForm l f g = 0 then 0 else a - ordAt b (lineDegree₂ f g) (lineVanishingForm l f g)

def secDeg (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) : ℕ :=
  ∑ v ∈ N, lack (a v) (b v) (l v) f g + lineDegree₂ f g

theorem contact_eq (a : ℕ) (b l : OnePoint k) (f g : k[X]) : contact a b l f g = a - 2 * lack a b l f g := by
  unfold contact lack
  split_ifs
  · simp
  · omega

theorem gapAt_eq (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    gapAt a N b l f g = (∑ v ∈ N, a v : ℕ) - 2 * secDeg a N b l f g := by
  simp only [gapAt, secDeg, contact_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
  push_cast
  ring

theorem natDegree_lineVanishingForm_le_lineDegree (l : OnePoint k) (f g : k[X]) : (lineVanishingForm l f g).natDegree ≤ lineDegree₂ f g :=
  natDegree_lineVanishingForm l (le_max_left _ _) (le_max_right _ _)

variable {a : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' f g : k[X]}

theorem sec_line (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    ∃ c : k[X], c ≠ 0 ∧ Sec a N b l (secDeg a N b l f g) (c * f) (c * g) := by
  classical
  have h : Sec (fun v => a v - lack (a v) (b v) (l v) f g) N b l (lineDegree₂ f g) f g := by
    refine ⟨le_max_left _ _, le_max_right _ _, fun v _ => (van_iff (natDegree_lineVanishingForm_le_lineDegree _ f g)).2 ?_⟩
    unfold lack
    split_ifs with h0
    · exact Or.inl h0
    · exact Or.inr (by omega)
  exact ⟨_, nodeForm_ne_zero _ N b, h.mul (natDegree_nodeForm _ N b) (fun v hv => van_nodeForm _ b hv)
    fun v _ => by omega⟩

theorem sum_le_secDeg_add (hb : Set.InjOn b N) (h : Sec a N b l D x y) (hne : f * y ≠ g * x) :
    ∑ v ∈ N, a v ≤ secDeg a N b l f g + D := by
  obtain ⟨c, hc, hs⟩ := sec_line a N b l f g
  refine hs.sum_le hb h fun e => mul_ne_zero hc (sub_ne_zero.2 hne) ?_
  rw [← e]
  ring

theorem exists_eq_mul_of_parallel (hfg : IsCoprime f g) (e : f * y = g * x) : ∃ c, x = c * f ∧ y = c * g := by
  obtain ⟨p, q, hpq⟩ := hfg
  exact ⟨p * x + q * y, by linear_combination (-x) * hpq - q * e, by linear_combination (-y) * hpq + p * e⟩

theorem lineDegree_mul {c : k[X]} (hc : c ≠ 0) (hfg : IsCoprime f g) :
    lineDegree₂ (c * f) (c * g) = c.natDegree + lineDegree₂ f g := by
  unfold lineDegree₂
  by_cases hf : f = 0
  · have hg : g ≠ 0 := hfg.ne_zero_or_ne_zero.resolve_left (not_not.2 hf)
    simp [hf, natDegree_mul hc hg]
  by_cases hg : g = 0
  · simp [hg, natDegree_mul hc hf]
  rw [natDegree_mul hc hf, natDegree_mul hc hg]
  omega

theorem secDeg_le (hb : Set.InjOn b N) (hfg : IsCoprime f g) {c : k[X]} (hc : c ≠ 0)
    (h : Sec a N b l D (c * f) (c * g)) : secDeg a N b l f g ≤ D := by
  have hD : c.natDegree + lineDegree₂ f g ≤ D := lineDegree_mul hc hfg ▸ max_le h.dx h.dy
  obtain ⟨E, rfl⟩ : ∃ E, D = E + lineDegree₂ f g := ⟨D - lineDegree₂ f g, by omega⟩
  have hE : c.natDegree ≤ E := by omega
  have hv : ∀ v ∈ N, Van (b v) E (lack (a v) (b v) (l v) f g) c := fun v hv => by
    unfold lack
    split_ifs with h0
    · exact van_zero_order _ _ _
    · have h1 := (van_iff_le_ordAt (lineVanishingForm_mul (l v) c f g ▸ mul_ne_zero hc h0) (h.dl v)).1 (h.van v hv)
      rw [lineVanishingForm_mul, ordAt_mul _ hE (natDegree_lineVanishingForm_le_lineDegree _ f g) hc h0] at h1
      exact (van_iff_le_ordAt hc hE).2 (by omega)
  obtain ⟨e, -, he, -⟩ := exists_eq_nodeForm_mul _ b N hb hc hE hv
  unfold secDeg
  omega

theorem secDeg_of_parallel (hb : Set.InjOn b N) (h : Sec a N b l D x y) (h' : Sec a N b l D' x' y')
    (hD : D + D' = ∑ v ∈ N, a v) (hd : x * y' - y * x' ≠ 0) (hfg : IsCoprime f g) (e : f * y = g * x) :
    secDeg a N b l f g = D := by
  obtain ⟨c, rfl, rfl⟩ := exists_eq_mul_of_parallel hfg e
  have hc : c ≠ 0 := fun e => hd (by simp [e])
  have hne : f * y' ≠ g * x' := fun e => hd (by linear_combination c * e)
  have h1 := sum_le_secDeg_add hb h' hne
  have h2 := secDeg_le hb hfg hc h
  omega

theorem exists_line (x y : k[X]) : ∃ f g : k[X], IsCoprime f g ∧ f * y = g * x := by
  classical
  obtain ⟨f, g, hf, hg, hu⟩ := extract_gcd x y
  exact ⟨f, g, (gcd_isUnit_iff f g).1 hu, by linear_combination f * hg - g * hf⟩

theorem ratio_mul {u : k} (hu : u ≠ 0) (s t : k) : ratio (u * s) (u * t) = ratio s t := by
  unfold ratio
  by_cases hs : s = 0
  · simp [hs]
  · rw [ite_eq_right hs, ite_eq_right (mul_ne_zero hu hs), mul_div_mul_left _ _ hu]

theorem lineVal_C_mul {u : k} (hu : u ≠ 0) (f g : k[X]) : lineVal (C u * f) (C u * g) = lineVal f g := by
  funext s
  induction s using OnePoint.rec with
  | infty => simp [lineVal, lineDegree₂, natDegree_C_mul hu, ratio_mul hu]
  | coe v => simp [lineVal, ratio_mul hu]

theorem contact_lip (a a' : ℕ) (b l : OnePoint k) (f g : k[X]) :
    |contact a b l f g - contact a' b l f g| ≤ |(a : ℤ) - a'| := by
  unfold contact
  split_ifs
  · exact le_rfl
  · rw [abs_le]
    rcases abs_cases ((a : ℤ) - a') with h | h <;> omega

end AbcFoundations.JetTheory.RankTwoSections
