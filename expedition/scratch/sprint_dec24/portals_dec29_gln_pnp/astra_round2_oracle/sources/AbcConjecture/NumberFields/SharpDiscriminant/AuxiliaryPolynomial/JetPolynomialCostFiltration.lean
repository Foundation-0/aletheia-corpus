module
public import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.Statements

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Aux
open MvPolynomial WittJetsTheory

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem slopeDegreeSlackCost_add {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x y : ℤ) (b₁ b₂ : Fin s × Fin m →₀ ℕ) :
    slopeDegreeSlackCost p g α i₀ (x + y) (b₁ + b₂) = slopeDegreeSlackCost p g α i₀ x b₁ + slopeDegreeSlackCost p g α i₀ y b₂ := by
  simp only [slopeDegreeSlackCost, map_add, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  ring

theorem slopeDegreeSlackCost_eq_add_sub {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x y : ℤ) (b : Fin s × Fin m →₀ ℕ) :
    slopeDegreeSlackCost p g α i₀ y b = slopeDegreeSlackCost p g α i₀ x b + (y - x) := by
  simp only [slopeDegreeSlackCost]
  ring

theorem slopeDegreeSlackCost_zero {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) :
    slopeDegreeSlackCost p g α i₀ x (0 : Fin s × Fin m →₀ ℕ) = x := by
  simp [slopeDegreeSlackCost]

theorem slopeDegreeSlackCost_single {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) (v : Fin s × Fin m) :
    slopeDegreeSlackCost p g α i₀ x (Finsupp.single v 1) =
      x - α * (((v.2 : ℕ) + 1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) +
        (exchangeRadius g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp [slopeDegreeSlackCost, Finsupp.weight_apply, Finsupp.sum_single_index, wW, wD]

def slopeDegreeCostSubgroup {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : Deg K R s H) (m g α : ℕ) (i₀ : Fin s)
    (x : ℤ) : AddSubgroup (JetPolynomial₂ R s m) where
  carrier := {Q | HasSlopeDegreeLECost p K Φ g α i₀ x Q}
  zero_mem' := by
    intro b
    have e : (0 : JetPolynomial₂ R s m).coeff b = 0 := by simp
    exact ⟨fun _ => e, by rw [e]; exact zero_mem _⟩
  add_mem' := by
    intro Q₁ Q₂ h₁ h₂ b
    have e : (Q₁ + Q₂).coeff b = Q₁.coeff b + Q₂.coeff b := by simp
    refine ⟨fun h => by rw [e, (h₁ b).1 h, (h₂ b).1 h, add_zero], ?_⟩
    rw [e]
    exact add_mem (h₁ b).2 (h₂ b).2
  neg_mem' := by
    intro Q h b
    have e : (-Q).coeff b = -Q.coeff b := by simp
    refine ⟨fun hb => by rw [e, (h b).1 hb, neg_zero], ?_⟩
    rw [e]
    exact neg_mem (h b).2

variable {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : Deg K R s H) (m g α : ℕ) (i₀ : Fin s)

theorem mem_slopeDegreeCostSubgroup (x : ℤ) (Q : JetPolynomial₂ R s m) :
    Q ∈ slopeDegreeCostSubgroup (p := p) Φ m g α i₀ x ↔ HasSlopeDegreeLECost p K Φ g α i₀ x Q :=
  Iff.rfl

theorem C_mem_slopeDegreeCostSubgroup (D : ℕ) (r : R) (hr : r ∈ Φ.F D) :
    (C r : JetPolynomial₂ R s m) ∈ slopeDegreeCostSubgroup (p := p) Φ m g α i₀ D := by
  rw [mem_slopeDegreeCostSubgroup]
  intro b
  rw [MvPolynomial.coeff_C]
  split_ifs with h
  · subst h
    rw [slopeDegreeSlackCost_zero]
    exact ⟨fun h' => absurd h' (by omega), by simpa using hr⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩

theorem X_mem_slopeDegreeCostSubgroup (v : Fin s × Fin m) :
    (X v : JetPolynomial₂ R s m) ∈ slopeDegreeCostSubgroup (p := p) Φ m g α i₀
      ((α * ((v.2 : ℕ) + 1) - exchangeRadius g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) := by
  rw [mem_slopeDegreeCostSubgroup]
  intro b
  rw [coeff_X']
  split_ifs with h
  · subst h
    have e : slopeDegreeSlackCost p g α i₀ ((α * ((v.2 : ℕ) + 1) - exchangeRadius g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1))
        (Finsupp.single v 1) = 0 := by
      rw [slopeDegreeSlackCost_single]
      ring
    rw [e]
    exact ⟨fun h' => absurd h' (lt_irrefl 0), by simpa using Φ.one⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩

theorem slopeDegreeCostSubgroup_mono : Monotone (slopeDegreeCostSubgroup (p := p) Φ m g α i₀) := by
  intro x y hxy Q hQ
  rw [mem_slopeDegreeCostSubgroup] at hQ ⊢
  intro b
  have e := slopeDegreeSlackCost_eq_add_sub (p := p) g α i₀ x y b
  exact ⟨fun h => (hQ b).1 (by omega),
    Φ.mono (by omega : (slopeDegreeSlackCost p g α i₀ x b).toNat ≤ (slopeDegreeSlackCost p g α i₀ y b).toNat) (hQ b).2⟩

theorem mul_mem_slopeDegreeCostSubgroup {x y : ℤ} {a b : JetPolynomial₂ R s m} (ha : a ∈ slopeDegreeCostSubgroup (p := p) Φ m g α i₀ x)
    (hb : b ∈ slopeDegreeCostSubgroup (p := p) Φ m g α i₀ y) : a * b ∈ slopeDegreeCostSubgroup (p := p) Φ m g α i₀ (x + y) := by
  rw [mem_slopeDegreeCostSubgroup] at ha hb ⊢
  intro c
  rw [MvPolynomial.coeff_mul]
  have key : ∀ q : (Fin s × Fin m →₀ ℕ) × (Fin s × Fin m →₀ ℕ), q.1 + q.2 = c → (slopeDegreeSlackCost p g α i₀ (x + y) c < 0 → a.coeff q.1 * b.coeff q.2 = 0) ∧
      a.coeff q.1 * b.coeff q.2 ∈ Φ.F (slopeDegreeSlackCost p g α i₀ (x + y) c).toNat := by
    rintro ⟨c₁, c₂⟩ hq
    dsimp only at hq ⊢
    subst hq
    rw [slopeDegreeSlackCost_add]
    by_cases h₁ : slopeDegreeSlackCost p g α i₀ x c₁ < 0
    · rw [(ha c₁).1 h₁, zero_mul]
      exact ⟨fun _ => rfl, zero_mem _⟩
    by_cases h₂ : slopeDegreeSlackCost p g α i₀ y c₂ < 0
    · rw [(hb c₂).1 h₂, mul_zero]
      exact ⟨fun _ => rfl, zero_mem _⟩
    refine ⟨fun h => absurd h (by omega), ?_⟩
    have e : (slopeDegreeSlackCost p g α i₀ x c₁ + slopeDegreeSlackCost p g α i₀ y c₂).toNat =
        (slopeDegreeSlackCost p g α i₀ x c₁).toNat + (slopeDegreeSlackCost p g α i₀ y c₂).toNat := by omega
    rw [e]
    exact Φ.mul (ha c₁).2 (hb c₂).2
  exact ⟨fun h => Finset.sum_eq_zero fun q hq => (key q (by simpa using hq)).1 h,
    Submodule.sum_mem _ fun q hq => (key q (by simpa using hq)).2⟩

def slopeDegreeCostFiltration : Fil (JetPolynomial₂ R s m) where
  F := slopeDegreeCostSubgroup (p := p) Φ m g α i₀
  one := by
    simpa using C_mem_slopeDegreeCostSubgroup (p := p) Φ m g α i₀ 0 1 Φ.one
  mul := mul_mem_slopeDegreeCostSubgroup (p := p) Φ m g α i₀

theorem slopeDegreeCostFiltrationLaws_holds : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], SlopeDegreeCostFiltrationLaws p K := by
  intro p _ K _ _ s H m g α R _ _ Φ i₀
  exact ⟨slopeDegreeCostFiltration (p := p) Φ m g α i₀, slopeDegreeCostSubgroup_mono (p := p) Φ m g α i₀, fun x Q => Iff.rfl,
    fun D r hr => C_mem_slopeDegreeCostSubgroup (p := p) Φ m g α i₀ D r hr, fun v => X_mem_slopeDegreeCostSubgroup (p := p) Φ m g α i₀ v⟩

end AbcNumberFields.SharpDiscriminant.Aux
