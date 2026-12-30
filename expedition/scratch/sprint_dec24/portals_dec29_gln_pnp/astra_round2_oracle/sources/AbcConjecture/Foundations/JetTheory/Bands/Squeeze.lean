module

public import AbcConjecture.Foundations.JetTheory.Bands.Plane
public import AbcConjecture.Foundations.JetTheory.Bands.Descent
import AbcConjecture.Foundations.JetTheory.Bands.Squeeze.ShiftedLabels
import AbcConjecture.Foundations.JetTheory.Bands.BandFibers.Fiber

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open Member
structure BandedDegeneration (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] :
    Type 1 where
  S : Stage K (FinitaryGL p)
  X : Member S.src.a
  X' : Member S.tgt.a
  car : S.d.Carries X X'
  B : BandSystem X'
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] in
theorem Ext.carries {S T : Stage K (FinitaryGL p)} (E : Ext S T) {X : Member S.src.a} {X' : Member S.tgt.a}
    (h : S.d.Carries X X') : T.d.Carries (X.mapH E.i) (X'.mapH E.i') :=
  ⟨by rw [f, f, mapEquivariant_F, mapEquivariant_F, E.comm]; exact congrArg _ h.1,
   by rw [Member.h, Member.h, mapEquivariant_H, mapEquivariant_H, E.comm]; exact congrArg _ h.2⟩
namespace BandedDegeneration
variable (σ : BandedDegeneration K p)
@[reducible] def push {T : Stage K (FinitaryGL p)} (E : Ext σ.S T) : BandedDegeneration K p :=
  ⟨T, σ.X.mapH E.i, σ.X'.mapH E.i', E.carries σ.car, σ.B.map σ.S.tgt.one E.i'⟩
@[reducible] def dual : BandedDegeneration K p := ⟨σ.S.res (tau p), σ.X.dual, σ.X'.dual, σ.car.dual, σ.B.dual σ.S.tgt.one⟩
structure Has (Y : Member σ.S.src.a) (γ : BoundedBorelProfile (p := p)) : Prop where
  compat : Compat σ.X Y
  car : σ.S.d.Carries Y (σ.B.prof γ)
theorem has_smul (l : ℝ≥0) : σ.Has (l • σ.X) (.const l) :=
  ⟨by simpa only [Member.one_smul] using σ.X.compatible_self.smul 1 l,
    (σ.car.smul l).congr ⟨rfl, rfl⟩ ⟨(σ.B.profile_const_eqv_smul l).1.symm, (σ.B.profile_const_eqv_smul l).2.symm⟩⟩
theorem Has.push {σ : BandedDegeneration K p} {Y γ} (h : σ.Has Y γ) {T} (E : Ext σ.S T) : (σ.push E).Has (Y.mapH E.i) γ :=
  ⟨(compat_mapEquivariant_iff E.i).2 h.compat, by rw [BandSystem.map_profile_eq_mapH]; exact E.carries h.car⟩
theorem Has.dual {σ : BandedDegeneration K p} {Y γ} (h : σ.Has Y γ) : σ.dual.Has Y.dual γ :=
  ⟨h.compat.dual, by rw [BandSystem.dual_profile_eq_dual]; exact h.car.dual⟩
theorem squeeze {Y γ} (h : σ.Has Y γ) (Φ : Fib Y 0) (hK : defect (σ.X.f 2) (σ.X.h 2) Φ.H₀ ≤ 0) :
    Y.S ^ 2 = γ.profileDefectIntegral σ.B.m :=
  Squeeze.squeeze Φ σ.S.src.one σ.S.tgt.one σ.car σ.B hK h.car
theorem squeeze_eq {l : ℝ≥0} (hl : NoAtom p σ.B.m l) (Φ : Fib (l • σ.X) 0) :
    let P := σ.B.prof (BoundedBorelProfile.const l).ceil
    nrm (P.f 1) ^ 2 ≤ ip (σ.S.d.fil Φ.H₀) (P.f 1) ∧
      nrm (P.f 1) ^ 2 = (p + 1) ^ 2 * nrm ((l • σ.X).f 0) ^ 2 / 4 + (l • σ.X).S ^ 2 / 2 - (p + 1) * Φ.g := by
  refine Squeeze.squeeze_eq Φ σ.S.src.one σ.S.tgt.one σ.car σ.B ?_ hl (σ.has_smul l).car
  have h := Φ.kept 2 le_rfl
  rw [defect, f, Member.h, smul_F, smul_H, coneInner_smul_right, coneInner_smul_right, ← mul_add, ← mul_neg] at h
  exact nonpos_of_mul_nonpos_right h hl.1
theorem fibre_eq {l : ℝ≥0} (hl : NoAtom p σ.B.m l) (Φ : Fib (l • σ.X) 0) :
    let γ : BoundedBorelProfile (p := p) := .const l
    nrm Φ.bl ^ 2 = (l • σ.X).S ^ 2 / 2 ∧
      σ.S.d.fil Φ.H₀ = σ.S.d.fil Φ.b ⊞₂ (σ.B.prof γ.ceil).f 1 ∧
      ip (σ.S.d.fil Φ.H₀) (σ.S.d.fil Φ.b) = ip Φ.H₀ Φ.b ∧
      σ.S.d.fil Φ.sig = σ.S.d.fil Φ.bl ⊞₂ σ.B.lev γ.omP γ.omM 1 ∧
      ∀ δ i, 1 ≤ i → (σ.B.prof δ).KeepsAt i (σ.S.d.fil Φ.bl) ∧ ip (σ.S.d.fil Φ.bl) ((σ.B.prof δ).f i) = 0 := by
  refine BandFibers.fibre_eq Φ σ.S.src.one σ.S.tgt.one σ.car (fun i hi => ?_) (σ.has_smul l).car
    (σ.squeeze_eq hl Φ).1 (σ.squeeze_eq hl Φ).2
  have h := Φ.kept i hi
  rw [defect, f, Member.h, smul_F, smul_H, coneInner_smul_right, coneInner_smul_right, ← mul_add, ← mul_neg] at h
  exact nonpos_of_mul_nonpos_right h hl.1
end BandedDegeneration

end AbcFoundations.JetTheory
