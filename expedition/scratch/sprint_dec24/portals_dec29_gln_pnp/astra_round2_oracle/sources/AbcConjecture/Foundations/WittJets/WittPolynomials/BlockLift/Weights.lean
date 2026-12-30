module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.DistributionDefs
public import AbcConjecture.Foundations.WittJets.WittPolynomials.BlockLift.Families

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials.BlockLift

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem p_pos : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos

theorem one_lt_p : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt

omit [Fact p.Prime] [DecidableEq ι] in
theorem weight_eq (w : Var dep → ℝ) (s : Mon dep) : Finsupp.weight w s = ∑ β, s β * w β := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem generatorDegree_add (ω : ι → ℝ) (s s' : Mon dep) : generatorDegree₂ p ω (s + s') = generatorDegree₂ p ω s + generatorDegree₂ p ω s' := map_add _ _ _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem height_add₂ (s s' : Mon dep) : hgt p (s + s') = hgt p s + hgt p s' := map_add _ _ _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem blockDeg_single (ω : ι → ℝ) (β : Var dep) (e : ℕ) :
    generatorDegree₂ p ω (Finsupp.single β e) = e * (ω β.1.1 / (p : ℝ) ^ β.1.2) := by
  simp [generatorDegree₂, Finsupp.weight_single]

omit [Fact p.Prime] [Fintype ι] in
theorem towerIndicator_singleton (l l' : ι) : towerIndicator {l} l' = if l' = l then 1 else 0 := by simp [towerIndicator]

omit [Fact p.Prime] [Fintype ι] in
theorem towerIndicator_singleton_nonneg (l l' : ι) : 0 ≤ towerIndicator {l} l' := by
  rw [towerIndicator_singleton]
  split_ifs <;> norm_num

theorem inv_pow_le_blockDeg_of_ne_zero {s : Mon dep} {β : Var dep} (h : s β ≠ 0) : 1 / (p : ℝ) ^ β.1.2 ≤ generatorDegree₂ p (towerIndicator {β.1.1}) s := by
  have hp := p_pos (p := p)
  rw [generatorDegree₂, weight_eq]
  refine le_trans ?_ (Finset.single_le_sum (f := fun γ : Var dep => s γ * (towerIndicator {β.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2))
    (fun γ _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (towerIndicator_singleton_nonneg _ _) (by positivity))) (Finset.mem_univ β))
  rw [towerIndicator_singleton, ite_eq_left rfl]
  exact le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (Nat.pos_of_ne_zero h))

variable (p) in
def Tow (u : ι → ℕ) (s : Mon dep) : Prop := ∀ l, generatorDegree₂ p (towerIndicator {l}) s = (u l : ℝ) * p / (p : ℝ) ^ dep l

variable (p) in
def Tow₂ (u : ι → ℕ) (s : Mon dep) : Prop := Tow p u s ∧ 2 ≤ s.degree

omit [Fact p.Prime] [Fintype ι] in
theorem addRel_tow : AddRel (Tow p (dep := dep)) where
  zero l := by simp [generatorDegree₂]
  add u u' s s' h h' l := by
    rw [generatorDegree_add, h l, h' l, Pi.add_apply, Nat.cast_add]
    ring

omit [Fintype ι] in
theorem Tow.one_le_degree {u : ι → ℕ} {s : Mon dep} (h : Tow p u s) (hu : u ≠ 0) : 1 ≤ s.degree := by
  have hp := p_pos (p := p)
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hu
  rw [Nat.one_le_iff_ne_zero, Ne, Finsupp.degree_eq_zero_iff]
  rintro rfl
  have h1 : (0 : ℝ) < (u l : ℝ) * p / (p : ℝ) ^ dep l := by
    have : (0 : ℝ) < u l := Nat.cast_pos.2 (Nat.pos_of_ne_zero hl)
    positivity
  rw [← h l] at h1
  simp [generatorDegree₂] at h1

omit [Fintype ι] in
theorem tow₂_add (u u' : ι → ℕ) (s s' : Mon dep) (hu : u ≠ 0) (hu' : u' ≠ 0) (h : Tow p u s) (h' : Tow p u' s') :
    Tow₂ p (u + u') (s + s') :=
  ⟨addRel_tow.add _ _ _ _ h h', by
    rw [map_add]
    exact add_le_add (h.one_le_degree hu) (h'.one_le_degree hu')⟩

omit [Fintype ι] in
theorem tow_single (β : Var dep) {k : ℕ} (hk : k ≤ β.1.2) :
    Tow p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - k))) (Finsupp.single β (p ^ (β.1.2 - k))) := by
  have hp := p_pos (p := p)
  intro l
  rw [blockDeg_single, towerIndicator_singleton]
  split_ifs with h
  · subst h
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hk
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_lt β.2
    have e1 : β.1.2 - k = a := by omega
    have e2 : dep β.1.1 - 1 - k = a + b := by omega
    rw [Pi.single_eq_same, e1, e2, hb, ha]
    push_cast
    field_simp
    ring
  · rw [Pi.single_eq_of_ne' h]
    simp

variable (p) in
def SameDegreeHigher (a s : Mon dep) : Prop := (∀ l, generatorDegree₂ p (towerIndicator {l}) s = generatorDegree₂ p (towerIndicator {l}) a) ∧ hgt p a ≤ hgt p s

variable (p) in
def Ld' (a s : Mon dep) : Prop := (∀ l, generatorDegree₂ p (towerIndicator {l}) s = generatorDegree₂ p (towerIndicator {l}) a) ∧ hgt p a < hgt p s

omit [Fact p.Prime] [Fintype ι] in
theorem addRel_sameDegreeHigher : AddRel (SameDegreeHigher p (dep := dep)) where
  zero := ⟨fun _ => rfl, le_rfl⟩
  add a b s s' h h' := ⟨fun l => by rw [generatorDegree_add, generatorDegree_add, h.1, h'.1], by
    rw [height_add₂, height_add₂]
    exact add_le_add h.2 h'.2⟩

omit [Fact p.Prime] [Fintype ι] in
theorem ld'_add (a b s s' : Mon dep) (h : Ld' p a s) (h' : SameDegreeHigher p b s') : Ld' p (a + b) (s + s') :=
  ⟨fun l => by rw [generatorDegree_add, generatorDegree_add, h.1, h'.1], by
    rw [height_add₂, height_add₂]
    exact add_lt_add_of_lt_of_le h.2 h'.2⟩

theorem Tow₂.ld' {β : Var dep} {s : Mon dep} (h : Tow₂ p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - β.1.2))) s) :
    Ld' p (Finsupp.single β 1) s := by
  have hp := p_pos (p := p)
  have hdeg : ∀ l, generatorDegree₂ p (towerIndicator {l}) s = generatorDegree₂ p (towerIndicator {l}) (Finsupp.single β 1) := fun l => by
    have := tow_single (p := p) β le_rfl l
    rw [Nat.sub_self, pow_zero] at this
    rw [h.1 l, this]
  have hβ : generatorDegree₂ p (towerIndicator {β.1.1}) s = 1 / (p : ℝ) ^ β.1.2 := by
    rw [hdeg, blockDeg_single, towerIndicator_singleton, ite_eq_left rfl, Nat.cast_one, one_mul]
  have hocc : ∀ γ, s γ ≠ 0 → γ.1.1 = β.1.1 ∧ β.1.2 ≤ γ.1.2 := fun γ hγ => by
    have h1 := inv_pow_le_blockDeg_of_ne_zero (p := p) hγ
    have hl : γ.1.1 = β.1.1 := by
      by_contra hne
      rw [hdeg, blockDeg_single, towerIndicator_singleton, ite_eq_right (Ne.symm hne), zero_div, mul_zero] at h1
      exact absurd h1 (not_le.2 (by positivity))
    rw [hl, hβ, one_div_le_one_div (by positivity) (by positivity), pow_le_pow_iff_right₀ one_lt_p] at h1
    exact ⟨hl, h1⟩
  obtain ⟨γ, hγ, hlt⟩ : ∃ γ, s γ ≠ 0 ∧ β.1.2 < γ.1.2 := by
    by_contra hn
    have hs : s = Finsupp.single β (s β) := by
      ext γ
      by_cases e : γ = β
      · simp [e]
      · rw [Finsupp.single_eq_of_ne e]
        by_contra hγ
        exact e (Subtype.ext (Prod.ext (hocc γ hγ).1 (le_antisymm (not_lt.1 fun hlt => hn ⟨γ, hγ, hlt⟩)
          (hocc γ hγ).2)))
    have h2 := h.2
    rw [hs, Finsupp.degree_single] at h2
    rw [hs, blockDeg_single, towerIndicator_singleton, ite_eq_left rfl, mul_eq_right₀ (by positivity), Nat.cast_eq_one] at hβ
    omega
  refine ⟨hdeg, ?_⟩
  have e : hgt p (Finsupp.single β 1) = β.1.2 * generatorDegree₂ p (towerIndicator {β.1.1}) s := by
    rw [hβ, hgt, Finsupp.weight_single, one_smul, mul_one_div]
  have key : ∀ γ : Var dep, s γ ≠ 0 → (β.1.2 : ℝ) * (s γ * (towerIndicator {β.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2)) =
      s γ * (β.1.2 / (p : ℝ) ^ γ.1.2) := fun γ hγ => by
    rw [towerIndicator_singleton, ite_eq_left (hocc γ hγ).1]
    ring
  rw [e, generatorDegree₂, hgt, weight_eq, weight_eq, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun γ _ => ?_) ⟨γ, Finset.mem_univ _, ?_⟩
  · by_cases h0 : s γ = 0
    · simp [h0]
    · rw [key γ h0]
      gcongr
      exact (hocc γ h0).2
  · rw [key γ hγ]
    have : (0 : ℝ) < s γ := Nat.cast_pos.2 (Nat.pos_of_ne_zero hγ)
    gcongr

theorem Tow.le_sum {l : ι} {n : ℕ} {s : Mon dep} (h : Tow p (Pi.single l n) s) (hn : p ^ dep l ≤ n) (D : ℕ) :
    (p : ℝ) ≤ ∑ β, ((p ^ D * s β : ℕ) : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
  have hp := p_pos (p := p)
  have h1 : (p : ℝ) ≤ generatorDegree₂ p (towerIndicator {l}) s := by
    rw [h l, Pi.single_eq_same, le_div_iff₀ (by positivity), mul_comm]
    gcongr
    exact_mod_cast hn
  rw [generatorDegree₂, weight_eq] at h1
  refine h1.trans (Finset.sum_le_sum fun β _ => ?_)
  have e : ((p ^ D * s β : ℕ) : ℝ) / (p : ℝ) ^ (D + β.1.2) = s β * (1 / (p : ℝ) ^ β.1.2) := by
    push_cast
    rw [pow_add]
    field_simp
  rw [e, towerIndicator_singleton]
  gcongr
  split_ifs <;> norm_num

theorem sum_pow_le (D j : ℕ) : ∑ i ∈ Finset.range D, p ^ (j + 1) * p ^ i ≤ 2 * p ^ (D + j) := by
  induction D with
  | zero => simp
  | succ D ih =>
    have h2 : 2 * p ^ (D + j) ≤ p * p ^ (D + j) := Nat.mul_le_mul_right _ (Fact.out : p.Prime).two_le
    have e1 : p ^ (j + 1) * p ^ D = p * p ^ (D + j) := by ring
    have e2 : p ^ (D + 1 + j) = p * p ^ (D + j) := by ring
    rw [Finset.sum_range_succ, e1, e2]
    omega

end AbcFoundations.WittJets.WittPolynomials.BlockLift
