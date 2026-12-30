module

public import AbcConjecture.Foundations.WittJets.Definitions.Exact
public import AbcConjecture.Foundations.WittJets.Definitions.RelativeDimension
public import AbcConjecture.Foundations.WittJets.LengthDimension.Main
public import AbcConjecture.Foundations.WittJets.LengthDimension.JointProduct
public import AbcConjecture.Foundations.WittJets.LengthDimension.BlockWords

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open AutomorphicFormDictionary

private theorem all_map {α β : Type} {q : β → Prop} {f : α → β} {x : LatticeWord α} (h : x.All fun a => q (f a)) :
    (x.map f).All q := LatticeWord.All.bind (q := fun a => q (f a)) (q' := q) (g := fun a => .atom (f a)) (fun _ ha => ha) h

private theorem admissible_map₂ {V V' : Type} (f : V → V') {a : Letter V} (h : a.IsAdmissibleLetter) : (a.map f).IsAdmissibleLetter := by
  cases a <;> exact h

private theorem large {ρ a : ℝ} : ∃ σ₁ : ℝ, ∀ σ, σ₁ ≤ σ → ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  refine ⟨max 2 (|ρ + a| + 2), fun σ h => ?_⟩
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : JetTheory.ResData p} {n : ℕ} {ζ : Heights.Comb W n} {σ : ℝ}
  {E : BlockName₂ n → JetTheory.NameSampleSpace → ZMod (p ^ n)} (d : Dat ζ (σ ^ 2) (blockOrder₂ (WittJets.WittPolynomials.sevenTowerDepth n)) (nmV E)) {P : Par}

private theorem exists_data (ok : P.Ok (blockOrder₂ (WittJets.WittPolynomials.sevenTowerDepth n)) (σ ^ 2)) (hcut : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : Mod d.geo P D), Nonempty (Head p (dep := WittJets.WittPolynomials.sevenTowerDepth n) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.exists_wData hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (exists_mod d.geo ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.big)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.Δ_eq ▸ hΔ)
  exact ⟨D, m, exists_head (dep := WittJets.WittPolynomials.sevenTowerDepth n) m.a.rep (fun I β => m.cut hcut I β) (by linarith [ok.R_ge])⟩

variable (ok : P.Ok (blockOrder₂ (WittJets.WittPolynomials.sevenTowerDepth n)) (σ ^ 2)) (hcut : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : Mod d.geo P D}
  (h : Head p (dep := WittJets.WittPolynomials.sevenTowerDepth n) m.a.T D P.N)
abbrev AutomorphicFormDictionary.primeBlockData : BlockActionData (WittJets.WittPolynomials.sevenTowerDepth n) := ⟨p, W.M, σ ^ 2, d.geo, P, ok, D, m, hcut, h⟩

private theorem pair (hn : 0 < n) {s : Scale} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N)
    (a : Letter (Pt (ZMod (p ^ n)))) (ha : a.IsAdmissibleLetter) :
    (primeBlockData d ok hcut h).Pair ((s.S n a).eval (atP ζ E σ)) (mir p (JetTheory.Kb p) n P.N a) := by
  cases a with
  | t z T θ => exact .inl ⟨fun l => ((z l).val : ℤ), T, θ * P.N, above_nonempty hn ha.1, val_t d hA hN hΔ z T θ, rfl⟩
  | c ω γ =>
    obtain ⟨l, hl⟩ := ha.2.1
    obtain ⟨β, rfl⟩ := exists_block hn l
    exact .inr ⟨ω, γ * P.N, ha.1, ⟨β, hl⟩, val_c d hA hN hΔ ω γ, rfl⟩
end Prime

theorem dic : RelLengthDimensionComparison ExactX normedRelativeDim := by
  intro n V 𝒲 η hn hok hη
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := abs_relativeLength_sub_relativeDim_le (WittPolynomials.sevenTowerDepth n)
  set k : ℝ := (𝒲.map fun q => ((wordSize₂ q.1 : ℝ) + wordSize₂ q.2)).sum with hk
  have hk₀ : ∀ x ∈ 𝒲.map fun q => ((wordSize₂ q.1 : ℝ) + wordSize₂ q.2), 0 ≤ x := by
    intro x hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    positivity
  have hkq : ∀ q ∈ 𝒲, ((wordSize₂ q.1 : ℝ) + wordSize₂ q.2) ≤ k := fun q hq =>
    List.single_le_sum hk₀ _ (List.mem_map_of_mem hq)
  have hk₁ : 0 ≤ k := List.sum_nonneg hk₀
  set b : ℝ := (Fintype.card (WittPolynomials.Var (WittPolynomials.sevenTowerDepth n)) : ℝ) with hb
  have hb₀ : 0 ≤ b := Nat.cast_nonneg _
  set ε := min ε₀ (min (1 / (100 * (b + 1))) (η / (C * k + 1))) with hε
  have εpos : 0 < ε := by positivity
  have εb : 100 * (b + 1) * ε ≤ 1 := by
    have : ε ≤ 1 / (100 * (b + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have εη : C * k * ε ≤ η := by
    have : ε ≤ η / (C * k + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨A, ρ, v₀, σ₀, hA, hv, par⟩ := exists_par (blockOrder₂ (WittPolynomials.sevenTowerDepth n)) εpos εb
  obtain ⟨σ₁, hσ₁⟩ := large (ρ := ρ) (a := ε * (ε / A))
  refine ⟨⟨A, ε, hA, εpos⟩, v₀ / 2, max σ₀ σ₁, by positivity, ?_⟩
  intro p _ _ W ζ σ E y ex unif hσ hp val ℓ₀
  obtain ⟨P, PA, PN, PR, Pε, ok, vol⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := hσ₁ σ ((le_max_right _ _).trans hσ)
  have PΔ : P.Δ = ε * P.N := Pε ▸ ok.Δ_eq
  have hcut : P.R + P.Δ + 3 ≤ p := by
    rw [PR, PΔ, PN, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  obtain ⟨bl⟩ := Exact.blocks ex (blockOrder₂ (WittJets.WittPolynomials.sevenTowerDepth n)) (nmV E) (jv_lt_of_pos hn) (unif_nmV unif)
  let d : Dat ζ (σ ^ 2) (blockOrder₂ (WittJets.WittPolynomials.sevenTowerDepth n)) (nmV E) := ⟨ex, jv_lt_of_pos hn, unif_nmV unif, bl⟩
  obtain ⟨D, m, ⟨h⟩⟩ := exists_data d ok hcut hp2
  let S := primeBlockData d ok hcut h
  have l0 : ℓ₀ = S.X.l0 S.P := congrArg₂ ValLat.rel (val_M d PA) (val_O d PA PN PΔ)
  have pair := pair d ok hcut h hn (s := ⟨A, ε, hA, εpos⟩) PA PN PΔ
  refine ⟨?_, fun q hq => ?_⟩
  · have near := (abs_le.1 S.l0_near).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [Pε]; nlinarith
    have pos : 0 ≤ P.r * volume.real (Spx (WittJets.WittPolynomials.Var (WittJets.WittPolynomials.sevenTowerDepth n)) P.N) := hv.le.trans vol
    rw [l0]
    change -(10 * b * P.ε * (P.r * volume.real (Spx _ P.N))) ≤ S.X.l0 S.P - P.r * volume.real (Spx _ P.N) at near
    nlinarith
  · have key := H S (Pε.le.trans (min_le_left _ _)) _ (fun a => (Scale.S ⟨A, ε, hA, εpos⟩ n a).eval (atP ζ E σ))
      (mir p (JetTheory.Kb p) n P.N) (q.1.map (Letter.map y)) (q.2.map (Letter.map y))
      (all_map ((hok q hq).1.mono fun a ha => pair _ (admissible_map₂ y ha)))
      (all_map ((hok q hq).2.mono fun a ha => pair _ (admissible_map₂ y ha)))
    have PN' : Scale.N ⟨A, ε, hA, εpos⟩ * σ = P.N := PN.symm
    simp only [val, LatticeWord.eval_bind]
    rw [PN', l0]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.l0_pos.le)
    rw [wordSize_map, wordSize_map]
    change C * _ * P.ε ≤ η
    rw [Pε]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hkq q hq) hC) εpos.le).trans εη

end AbcFoundations.WittJets
