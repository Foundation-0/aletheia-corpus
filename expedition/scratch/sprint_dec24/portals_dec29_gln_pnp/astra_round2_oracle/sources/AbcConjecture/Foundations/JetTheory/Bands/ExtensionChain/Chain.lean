module

public import AbcConjecture.Foundations.JetTheory.Bands.Opposites

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.OnObject
open HCone Hadamard

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open Member

theorem equivariantHom_ext {G : Type} [Group G] {M N : FiniteLengthSystem.{0} K} {a : Act G M} {b : Act G N} {i j : EquivariantHom a b}
    (h : ∀ ι [Fintype ι] A, i.hom.app ι A = j.hom.app ι A) : i = j := by
  obtain ⟨φ, _, _⟩ := i
  obtain ⟨ψ, _, _⟩ := j
  obtain rfl : φ = ψ := PP.Hom.ext h
  rfl

theorem exists_dense_noAtom (m : Measure ℝ) [IsFiniteMeasure m] :
    ∃ l : ℕ → ℝ≥0, DenseRange l ∧ ∀ n, NoAtom p m (l n) := by
  have dense : Dense {l : ℝ≥0 | NoAtom p m l} := dense_iff_exists_between.2 fun s t h => by
    obtain ⟨x, hx, h₁, h₂⟩ := (((countable_atoms (p := p) m).image NNReal.toReal).dense_compl ℝ).exists_between
      (NNReal.coe_lt_coe.2 h)
    lift x to ℝ≥0 using s.2.trans h₁.le
    exact ⟨x, by_contra fun hn => hx ⟨x, hn, rfl⟩, h₁, h₂⟩
  obtain ⟨t, sub, count, ht⟩ := dense.exists_countable_dense_subset
  obtain ⟨l, rfl⟩ := count.exists_eq_range ht.nonempty
  exact ⟨l, ht, fun n => sub ⟨n, rfl⟩⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
theorem isP_of_isP_prof {σ : BandedDegeneration K p} {Y P γ δ} (hY : σ.Has Y γ) (hP : σ.Has P δ) (hc : Compat Y P) (hu : P.Unstable)
    (h : IsUnstablePart (σ.B.prof γ) (σ.B.prof δ)) : IsUnstablePart Y P := by
  refine ⟨hc, hu, (sq_eq_sq₀ (nrm_nonneg _) dist_nonneg).1 ?_⟩
  change Y.S ^ 2 = gap Y P ^ 2
  rw [σ.S_sq hY, ← σ.B.S_sq_eq_profileDefectIntegral σ.S.tgt.one, h.eq, gap_sq h.compat, gap_sq hc, (hY.car.compat hP.car hc).2,
    hY.car.1, hP.car.1, EDegen.fil, EDegen.fil, degen_nrm, degen_nrm]

structure Over (σ τ : BandedDegeneration K p) (E : Ext σ.S τ.S) : Prop where
  X : τ.X = σ.X.mapH E.i
  prof : ∀ γ, τ.B.prof γ = (σ.B.prof γ).mapH E.i'
theorem over_push (σ : BandedDegeneration K p) {T} (E : Ext σ.S T) : Over σ (σ.push E) E :=
  ⟨rfl, σ.B.map_profile_eq_mapH σ.S.tgt.one _⟩
omit [IsAlgClosed K] in
theorem Over.has {σ τ : BandedDegeneration K p} {E : Ext σ.S τ.S} (h : Over σ τ E) {Y γ} (hY : σ.Has Y γ) :
    τ.Has (Y.mapH E.i) γ :=
  ⟨h.X ▸ (compat_mapEquivariant_iff E.i).2 hY.compat, h.prof γ ▸ E.carries hY.car⟩

theorem exists_over_chain (s : ℕ → BandedDegeneration K p) (E : ∀ n, Ext (s n).S (s (n + 1)).S)
    (h : ∀ n, Over (s n) (s (n + 1)) (E n)) :
    ∃ (Ω : BandedDegeneration K p) (L : ∀ n, Ext (s n).S Ω.S), (∀ n, Over (s n) Ω (L n)) ∧
      ∀ n (Y : Member (s n).S.src.a), (Y.mapH (E n).i).mapH (L (n + 1)).i = Y.mapH (L n).i := by
  obtain ⟨T, L, hL⟩ := exists_ext_chain (fun n => (s n).S) E
  have src : ∀ n (Y : Member (s n).S.src.a), (Y.mapH (E n).i).mapH (L (n + 1)).i = Y.mapH (L n).i := fun n Y =>
    congrArg Y.mapH (equivariantHom_ext (i := (E n).i.trans (L (n + 1)).i) (hL n).1)
  have tgt : ∀ n (Y : Member (s n).S.tgt.a), (Y.mapH (E n).i').mapH (L (n + 1)).i' = Y.mapH (L n).i' := fun n Y =>
    congrArg Y.mapH (equivariantHom_ext (i := (E n).i'.trans (L (n + 1)).i') (hL n).2)
  refine ⟨(s 0).push (L 0), L, fun n => ?_, src⟩
  induction n with
  | zero => exact over_push _ _
  | succ n ih => exact ⟨by rw [ih.X, (h n).X, src], fun γ => by rw [ih.prof, (h n).prof, tgt]⟩

end AbcFoundations.JetTheory.OnObject
