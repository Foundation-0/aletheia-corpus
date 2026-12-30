module

public import AbcConjecture.Foundations.JetTheory.Bands.Adjoin
public import AbcConjecture.Foundations.JetTheory.Bands.SharpCurve
public import AbcConjecture.Foundations.JetTheory.Bands.MonotoneSystem
public import AbcConjecture.Foundations.JetTheory.Bands.Squeeze
import AbcConjecture.Foundations.JetTheory.Bands.Saturation.Limit

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open Member
theorem exists_sat (O : Obj K (FinitaryGL p)) (X : Member O.a) :
    ∃ (O' : Obj K (FinitaryGL p)) (d : EDegen O.a O'.a) (X' : Member O'.a) (𝒟 : Set (Member O'.a)), d.Carries X X' ∧
      X' ∈ 𝒟 ∧ (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, Compat Y Z) ∧
      (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟, IsSum ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W) ∧
      ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, IsUnstablePart Y P := by
  obtain ⟨τ, hτ⟩ := BandSaturation.exists_seq_frequently_eq
  obtain ⟨Ω, d, Y, car, compat, done⟩ := BandSaturation.exists_done O X τ
  refine ⟨Ω, d, Y 0, Set.range Y, car, ⟨0, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact compat i j
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ s t
    obtain ⟨n, hn, e⟩ := hτ (.comb i j s t) (max i j)
    exact ⟨_, ⟨n + 1, rfl⟩, (e ▸ done n : BandSaturation.Done Y n (.comb i j s t)) (le_of_max_le_left hn)
      (le_of_max_le_right hn)⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨n, hn, e⟩ := hτ (.adj i) i
    exact ⟨_, ⟨n + 1, rfl⟩, (e ▸ done n : BandSaturation.Done Y n (.adj i)) hn⟩
private theorem dense_nnrat : Dense (Set.range (NNRat.cast : ℚ≥0 → ℝ≥0)) := by
  refine dense_of_exists_between fun x y h => ?_
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  lift q to ℚ≥0 using by exact_mod_cast x.2.trans h₁.le
  exact ⟨q, ⟨q, rfl⟩, by exact_mod_cast h₁, by exact_mod_cast h₂⟩
section Mono
variable {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} (hM : M.mass = 1) {X Y P P' : Member a}
include hM
private theorem isP_congr (h : IsUnstablePart X P) (e : Eqv X Y) : IsUnstablePart Y P :=
  ⟨h.compat.congr e ⟨rfl, rfl⟩, h.unstable₂, by rw [← e.S hM, h.eq, gap, gap, e.leg]⟩
private theorem smul_le_smul_of_isP {l l' c c' : ℝ≥0} (h : IsUnstablePart (l • X) P) (h' : IsUnstablePart (l' • X) P') (hc : Compat P P')
    (e : c * (p * l) = c' * l') : MemberLe (c • P) (c' • P') := by
  have h₁ := (h.le hM).2.smul c
  have h₂ := (h'.le hM).1.smul c'
  rw [Member.smul_smul, Member.smul_smul, mul_assoc, e] at h₁
  rw [Member.smul_smul] at h₂
  exact h₁.trans h₂ (hc.smul c c')
private theorem mono_of_sat {l l' : ℝ≥0} (h : IsUnstablePart (l • X) P) (h' : IsUnstablePart (l' • X) P') (hc : Compat P P')
    (sat : ∀ s t : ℚ≥0, ∃ Y Q : Member a, IsSum ((s : ℝ≥0) • P) ((t : ℝ≥0) • P') Y ∧ IsUnstablePart Y Q ∧
      Compat P Q ∧ Compat P' Q)
    (h0 : 0 < l) (h₁ : l < l') (h₂ : l' < p * l) : MemberLe P P' ∧ MemberLe P' ((p : ℝ≥0) • P) := by
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h0' : 0 < l' := h0.trans h₁
  have right : ∀ {W}, Compat P W → Compat ((p : ℝ≥0) • P) W := fun hW => by
    simpa only [Member.one_smul] using hW.smul p 1
  constructor
  · refine le_of_sat hM h'.unstable₂ h.unstable₂ hc sat (θ := l' / (p * l)) ?_ ?_
    · rwa [← mul_div_assoc, mul_div_mul_left _ _ hp, one_lt_div h0]
    · simpa only [Member.one_smul] using smul_le_smul_of_isP hM h h' hc (c := l' / (p * l)) (c' := 1)
        (by rw [div_mul_cancel₀ _ (mul_ne_zero hp h0.ne'), one_mul])
  · refine le_of_sat hM ((unstable_p_smul hM).2 h.unstable₂) h'.unstable₂ (right hc).symm (fun s t => ?_) (θ := l / l') ?_ ?_
    · obtain ⟨Y, Q, hY, hQ, c, c'⟩ := sat (t * p) s
      refine ⟨Y, Q, ?_, hQ, c', right c⟩
      rw [Member.smul_smul]
      simpa using hY.symm
    · rwa [← mul_div_assoc, one_lt_div h0']
    · exact smul_le_smul_of_isP hM h' h hc.symm (by field_simp)
end Mono
theorem nonempty_pSystem_of_saturated {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} (hM : M.mass = 1) {X : Member a} {𝒟 : Set (Member a)}
    (hX : X ∈ 𝒟) (hc : ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, Compat Y Z)
    (hs : ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟, IsSum ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W)
    (hP : ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, IsUnstablePart Y P) : Nonempty (PSystem X) := by
  have ex : ∀ l : ℝ≥0, ∃ P ∈ 𝒟, l ∈ Set.range (NNRat.cast : ℚ≥0 → ℝ≥0) → IsUnstablePart (l • X) P := fun l => by
    by_cases hl : l ∈ Set.range (NNRat.cast : ℚ≥0 → ℝ≥0)
    · obtain ⟨q, rfl⟩ := hl
      obtain ⟨W, hW, sum⟩ := hs X hX X hX q 0
      obtain ⟨P, hP, isP⟩ := hP W hW
      have e := isSum_smul X q ((0 : ℚ≥0) : ℝ≥0)
      rw [show (q : ℝ≥0) + ((0 : ℚ≥0) : ℝ≥0) = q by simp] at e
      exact ⟨P, hP, fun _ => isP_congr hM isP ⟨sum.2.1.trans e.2.1.symm, sum.2.2.trans e.2.2.symm⟩⟩
    · exact ⟨X, hX, fun h => absurd h hl⟩
  choose P mem isP using ex
  refine ⟨⟨Set.range NNRat.cast, dense_nnrat, P, isP, fun l _ => hc X hX _ (mem l),
    fun l _ l' _ => hc _ (mem l) _ (mem l'), fun l hl l' hl' => ?_⟩⟩
  refine mono_of_sat hM (isP l hl) (isP l' hl') (hc _ (mem l) _ (mem l')) fun s t => ?_
  obtain ⟨W, hW, sum⟩ := hs _ (mem l) _ (mem l') s t
  obtain ⟨Q, hQ, isQ⟩ := hP W hW
  exact ⟨W, Q, sum, isQ, hc _ (mem l) _ hQ, hc _ (mem l') _ hQ⟩
theorem exists_degeneration_bandSystem (O : Obj K (FinitaryGL p)) (X : Member O.a) :
    ∃ (O' : Obj K (FinitaryGL p)) (d : EDegen O.a O'.a) (X' : Member O'.a), d.Carries X X' ∧ Nonempty (BandSystem X') := by
  obtain ⟨O', d, X', 𝒟, h, hX, hc, hs, hP⟩ := exists_sat O X
  obtain ⟨P⟩ := nonempty_pSystem_of_saturated O'.one hX hc hs hP
  exact ⟨O', d, X', h, P.bands O'.one⟩

end AbcFoundations.JetTheory
