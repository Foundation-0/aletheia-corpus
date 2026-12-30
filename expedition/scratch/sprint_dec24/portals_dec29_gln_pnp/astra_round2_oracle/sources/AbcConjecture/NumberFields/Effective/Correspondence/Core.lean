import AbcConjecture.NumberFields.Effective.Correspondence.MainStatement

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.EffectiveCorrespondence
open AbcFoundations AbcFoundations.Heights
open AbcNumberFields.G
open AbcFoundations.WittJets (LatticeWord ExactnessPredicate Scale relativeFinrank)
open AbcFoundations.WittJets.AutomorphicFormDictionary (Dat BlockActionData Par Mod Head blockOrder₂ above chi exists_mod exists_head wordSize₂)

theorem coreLarge {ρ a : ℝ} (σ : ℝ) (h : max 2 (|ρ + a| + 2) ≤ σ) : ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith

section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [NeZero p] {W : JetTheory.ResData p} {n : ℕ} {ζ : Heights.Comb W n} {κ : ℝ}
  {E : BlockVariableName dep → JetTheory.NameSampleSpace → ZMod (p ^ n)} (d : Dat ζ κ (blockOrder₂ dep) E) {P : Par}

theorem coreData (ok : P.Ok (blockOrder₂ dep) κ) (hcut : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : Mod d.geo P D), Nonempty (Head p (dep := dep) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.exists_wData hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (exists_mod d.geo ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.big)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.Δ_eq ▸ hΔ)
  exact ⟨D, m, exists_head (dep := dep) m.a.rep (fun I β => m.cut hcut I β) (by linarith [ok.R_ge])⟩

variable (ok : P.Ok (blockOrder₂ dep) κ) (hcut : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : Mod d.geo P D}
  (h : Head p (dep := dep) m.a.T D P.N)

theorem corePair (hB : BridgeG) (hdep : ∀ l, 0 < dep l ∧ dep l ≤ n) {s : Scale} {σ : ℝ}
    (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N) {k : ℕ} {V : Type} (y : V → ι → ℤ)
    (a : Letter ι V) (ha : a.IsBoundedAdmissibleLetter k) :
    (AbcNumberFields.G.situationAtPrime d ok hcut h).Pair ((Scale.S dep s (mapPt (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (atP ζ E σ))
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

theorem dicCoreE : DictionaryCoreReduction := by
  intro hB ι _ _ dep n k hne hdep _hk C ε hε hC hsit hε1 εb hCk A ρ v₀ σ₀ hA hv par
  have hne' : Nonempty (Blk dep) := ⟨⟨(hne.some, 0), (hdep hne.some).1⟩⟩
  set b : ℝ := (Fintype.card (WittJets.WittPolynomials.Var dep) : ℝ) with hb
  have εb' : 100 * (b + 1) * ε ≤ 1 := εb
  intro p _ _ W ζ σ E V y ex unif hσ hp
  obtain ⟨P, PA, PN, PR, Pε, ok, vol⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := coreLarge (ρ := ρ) (a := ε * (ε / A)) σ ((le_max_right _ _).trans hσ)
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
  obtain ⟨D, m, ⟨h⟩⟩ := coreData d ok hcut hp2
  let S := AbcNumberFields.G.situationAtPrime d ok hcut h
  have l0 : relLengthModPrime ⟨A, ε, hA, hε⟩ ζ E σ = S.X.l0 S.P :=
    congrArg₂ ValLat.rel (hB.val_M d hne' PA) (hB.val_O d hne' PA PN PΔ)
  refine ⟨?_, fun x x' hx hx' hw => ?_⟩
  · have near := (abs_le.1 S.l0_near).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [Pε]; nlinarith
    have pos : 0 ≤ P.r * volume.real (WittJets.AutomorphicFormDictionary.Spx (WittJets.WittPolynomials.Var dep) P.N) := hv.le.trans vol
    rw [l0]
    change -(10 * b * P.ε * (P.r * volume.real (WittJets.AutomorphicFormDictionary.Spx _ P.N))) ≤
      S.X.l0 S.P - P.r * volume.real (WittJets.AutomorphicFormDictionary.Spx _ P.N) at near
    nlinarith
  · have pr := corePair d ok hcut h hB hdep (s := ⟨A, ε, hA, hε⟩) PA PN PΔ (k := k) y
    have key := hsit S ((le_of_eq Pε).trans hε1) (Letter ι V)
      (fun a => (Scale.S dep ⟨A, ε, hA, hε⟩ (mapPt (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (atP ζ E σ))
      (AbcNumberFields.mir p dep P.N y) x x'
      (hx.mono fun a ha => pr a ha) (hx'.mono fun a ha => pr a ha)
    have PN' : Scale.N ⟨A, ε, hA, hε⟩ * σ = P.N := PN.symm
    simp only [evP, WittJets.LatticeWord.eval_bind]
    rw [PN', l0]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.l0_pos.le)
    change C * _ * P.ε ≤ 1 / (k : ℝ)
    rw [Pε]
    have hw' : ((wordSize₂ x : ℝ) + wordSize₂ x') ≤ k := by exact_mod_cast hw
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' hC) hε.le).trans hCk

end AbcNumberFields.E.EffectiveCorrespondence
