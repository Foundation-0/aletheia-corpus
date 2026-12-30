import AbcConjecture.NumberFields.LiouvilleRule.Statements
import AbcConjecture.Foundations.WittJets.LengthDimension

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.G
open AbcFoundations AbcFoundations.Heights
open AbcFoundations.WittJets (LatticeWord ExactnessPredicate Scale relativeFinrank)
open AbcFoundations.WittJets.AutomorphicFormDictionary (Dat BlockActionData Par Mod Head blockOrder₂ above chi abs_relativeLength_sub_relativeDim_le exists_par exists_mod exists_head wordSize₂ wordSize_map
  one_le_wordSize₂)

structure BridgeG : Prop where
  val_M : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : JetTheory.ResData p} {n : ℕ} {ζ : Heights.Comb W n} {κ : ℝ} {E : BlockVariableName dep → JetTheory.NameSampleSpace → ZMod (p ^ n)}
    (d : Dat ζ κ (blockOrder₂ dep) E) {σ : ℝ} {s : Scale} {P : Par}, Nonempty (Blk dep) → P.A = s.A * σ →
      (Scale.M dep s (V := ι → ZMod (p ^ n))).eval (atP ζ E σ) = d.geo.M P
  val_O : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : JetTheory.ResData p} {n : ℕ} {ζ : Heights.Comb W n} {κ : ℝ} {E : BlockVariableName dep → JetTheory.NameSampleSpace → ZMod (p ^ n)}
    (d : Dat ζ κ (blockOrder₂ dep) E) {σ : ℝ} {s : Scale} {P : Par}, Nonempty (Blk dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
      (Scale.O dep s (V := ι → ZMod (p ^ n))).eval (atP ζ E σ) = d.geo.O P
  val_t : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : JetTheory.ResData p} {n : ℕ} {ζ : Heights.Comb W n} {κ : ℝ} {E : BlockVariableName dep → JetTheory.NameSampleSpace → ZMod (p ^ n)}
    (d : Dat ζ κ (blockOrder₂ dep) E) {σ : ℝ} {s : Scale} {P : Par}, Nonempty (Blk dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
    ∀ (z : ι → ZMod (p ^ n)) (T : Finset ι) (θ : ℝ),
      (Scale.S dep s (.t z T θ)).eval (atP ζ E σ) =
        d.geo.M P ⊓ d.geo.Y (fun β => ((z β.1.1).val : ℤ)) (chi (above dep T)) 0
          ((above dep T).card * P.A - θ * P.N) ⊔ d.geo.O P
  val_c : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : JetTheory.ResData p} {n : ℕ} {ζ : Heights.Comb W n} {κ : ℝ} {E : BlockVariableName dep → JetTheory.NameSampleSpace → ZMod (p ^ n)}
    (d : Dat ζ κ (blockOrder₂ dep) E) {σ : ℝ} {s : Scale} {P : Par}, Nonempty (Blk dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
    ∀ (ω : ι → ℝ≥0) (γ : ℝ),
      (Scale.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (atP ζ E σ) =
        d.geo.M P ⊓ d.geo.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.geo.O P
  ind_res : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] {n : ℕ},
    (∀ l, dep l ≤ n) → ∀ (y : ι → ℤ) (w : ι → ℝ) (θ : ℝ),
      WittJets.WittPolynomials.indGt dep (JetTheory.Kb p) (WittJets.WittPolynomials.auxiliaryPoint p (JetTheory.Kb p) y) w θ =
        WittJets.WittPolynomials.indGt dep (JetTheory.Kb p)
          (WittJets.WittPolynomials.auxiliaryPoint p (JetTheory.Kb p) fun l => (((y l : ZMod (p ^ n))).val : ℤ)) w θ

private theorem large {ρ a : ℝ} : ∃ σ₁ : ℝ, ∀ σ, σ₁ ≤ σ → ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  refine ⟨max 2 (|ρ + a| + 2), fun σ h => ?_⟩
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith

section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [NeZero p] {W : JetTheory.ResData p} {n : ℕ} {ζ : Heights.Comb W n} {κ : ℝ}
  {E : BlockVariableName dep → JetTheory.NameSampleSpace → ZMod (p ^ n)} (d : Dat ζ κ (blockOrder₂ dep) E) {P : Par}

private theorem exists_data (ok : P.Ok (blockOrder₂ dep) κ) (hcut : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : Mod d.geo P D), Nonempty (Head p (dep := dep) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.exists_wData hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (exists_mod d.geo ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.big)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.Δ_eq ▸ hΔ)
  exact ⟨D, m, exists_head (dep := dep) m.a.rep (fun I β => m.cut hcut I β) (by linarith [ok.R_ge])⟩

variable (ok : P.Ok (blockOrder₂ dep) κ) (hcut : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : Mod d.geo P D}
  (h : Head p (dep := dep) m.a.T D P.N)
abbrev situationAtPrime : BlockActionData dep := ⟨p, W.M, κ, d.geo, P, ok, D, m, hcut, h⟩

private theorem pair_of_letter (hB : BridgeG) (hdep : ∀ l, 0 < dep l ∧ dep l ≤ n) {s : Scale} {σ : ℝ}
    (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N) {k : ℕ} {V : Type} (y : V → ι → ℤ)
    (a : Letter ι V) (ha : a.IsBoundedAdmissibleLetter k) :
    (situationAtPrime d ok hcut h).Pair ((Scale.S dep s (mapPt (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (atP ζ E σ))
      (AbcNumberFields.mir p dep P.N y a) := by
  cases a with
  | t z T θ =>
    obtain ⟨l, hl⟩ := ha.1
    refine .inl ⟨fun l => (((y z l : ℤ) : ZMod (p ^ n)).val : ℤ), T, θ * P.N,
      ⟨⟨(l, 0), (hdep l).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩, hB.val_t d ⟨⟨(l, 0), (hdep l).1⟩⟩ hA hN hΔ _ T θ, ?_⟩
    change WittJets.WittPolynomials.ann p dep _ P.N _ = WittJets.WittPolynomials.ann p dep _ P.N _
    rw [hB.ind_res (n := n) (fun l => (hdep l).2)]
  | c ω γ =>
    obtain ⟨l, hl⟩ := ha.2.1
    exact .inr ⟨ω, γ * P.N, ha.1, ⟨⟨(l, 0), (hdep l).1⟩, hl⟩, hB.val_c d ⟨⟨(l, 0), (hdep l).1⟩⟩ hA hN hΔ ω γ, rfl⟩
end Prime

theorem dictionary_holds_of_bridge (hB : BridgeG) : LengthDimensionComparison WittJets.ExactX := by
  intro ι _ _ dep n k V 𝒲 η _hne hdep hok hη
  have hne' : Nonempty (Blk dep) := ⟨⟨(_hne.some, 0), (hdep _hne.some).1⟩⟩
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := abs_relativeLength_sub_relativeDim_le dep
  set kw : ℝ := (𝒲.map fun q => ((wordSize₂ q.1 : ℝ) + wordSize₂ q.2)).sum with hkw
  have hk₀ : ∀ x ∈ 𝒲.map fun q => ((wordSize₂ q.1 : ℝ) + wordSize₂ q.2), 0 ≤ x := by
    intro x hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    positivity
  have hkq : ∀ q ∈ 𝒲, ((wordSize₂ q.1 : ℝ) + wordSize₂ q.2) ≤ kw := fun q hq =>
    List.single_le_sum hk₀ _ (List.mem_map_of_mem hq)
  have hk₁ : 0 ≤ kw := List.sum_nonneg hk₀
  set b : ℝ := (Fintype.card (WittJets.WittPolynomials.Var dep) : ℝ) with hb
  have hb₀ : 0 ≤ b := Nat.cast_nonneg _
  set ε := min ε₀ (min (1 / (100 * (b + 1))) (η / (C * kw + 1))) with hε
  have εpos : 0 < ε := by positivity
  have εb : 100 * (b + 1) * ε ≤ 1 := by
    have : ε ≤ 1 / (100 * (b + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have εη : C * kw * ε ≤ η := by
    have : ε ≤ η / (C * kw + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨A, ρ, v₀, σ₀, hA, hv, par⟩ := exists_par (blockOrder₂ dep) εpos εb
  obtain ⟨σ₁, hσ₁⟩ := large (ρ := ρ) (a := ε * (ε / A))
  refine ⟨⟨A, ε, hA, εpos⟩, v₀ / 2, max σ₀ σ₁, by positivity, ?_⟩
  intro p _ _ W ζ σ E y ex unif hσ hp
  obtain ⟨P, PA, PN, PR, Pε, ok, vol⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := hσ₁ σ ((le_max_right _ _).trans hσ)
  have PΔ : P.Δ = ε * P.N := Pε ▸ ok.Δ_eq
  have hcut : P.R + P.Δ + 3 ≤ p := by
    rw [PR, PΔ, PN, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  have ex' : WittJets.Exact ζ (σ ^ 2) := ex
  have lt : ∀ β : WittJets.WittPolynomials.Var dep, blockOrder₂ dep β < n := fun β => lt_of_lt_of_le β.2 (hdep β.1.1).2
  obtain ⟨bl⟩ := ex'.blocks (blockOrder₂ dep) E lt unif
  let d : Dat ζ (σ ^ 2) (blockOrder₂ dep) E := ⟨ex', lt, unif, bl⟩
  obtain ⟨D, m, ⟨h⟩⟩ := exists_data d ok hcut hp2
  let S := situationAtPrime d ok hcut h
  have l0 : relLengthModPrime ⟨A, ε, hA, εpos⟩ ζ E σ = S.X.l0 S.P :=
    congrArg₂ ValLat.rel (hB.val_M d hne' PA) (hB.val_O d hne' PA PN PΔ)
  refine ⟨?_, fun q hq => ?_⟩
  · have near := (abs_le.1 S.l0_near).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [Pε]; nlinarith
    have pos : 0 ≤ P.r * volume.real (WittJets.AutomorphicFormDictionary.Spx (WittJets.WittPolynomials.Var dep) P.N) := hv.le.trans vol
    rw [l0]
    change -(10 * b * P.ε * (P.r * volume.real (WittJets.AutomorphicFormDictionary.Spx _ P.N))) ≤
      S.X.l0 S.P - P.r * volume.real (WittJets.AutomorphicFormDictionary.Spx _ P.N) at near
    nlinarith
  · have pr := pair_of_letter d ok hcut h hB hdep (s := ⟨A, ε, hA, εpos⟩) PA PN PΔ (k := k) y
    have key := H S (Pε.le.trans (min_le_left _ _)) (Letter ι V)
      (fun a => (Scale.S dep ⟨A, ε, hA, εpos⟩ (mapPt (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (atP ζ E σ))
      (AbcNumberFields.mir p dep P.N y) q.1 q.2
      ((hok q hq).1.mono fun a ha => pr a ha) ((hok q hq).2.mono fun a ha => pr a ha)
    have PN' : Scale.N ⟨A, ε, hA, εpos⟩ * σ = P.N := PN.symm
    simp only [evP, WittJets.LatticeWord.eval_bind]
    rw [PN', l0]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.l0_pos.le)
    change C * _ * P.ε ≤ η
    rw [Pε]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hkq q hq) hC) εpos.le).trans εη

end AbcNumberFields.G
