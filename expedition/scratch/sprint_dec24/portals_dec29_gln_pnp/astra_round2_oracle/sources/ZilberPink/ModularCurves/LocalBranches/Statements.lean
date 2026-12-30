import Mathlib
import ZilberPink.ModularCurves.Defs
import AbelianVarieties.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.P

open Filter Topology UpperHalfPlane Metric ModularForm
open scoped MatrixGroups

noncomputable section

abbrev G0 : Type := Germ (𝓝 (0 : ℂ)) ℂ

def O : Subring G0 where
  carrier := {f | ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ (g : G0) = f}
  mul_mem' := by
    rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨g * h, hg.mul hh, rfl⟩
  one_mem' := ⟨fun _ => 1, analyticAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨g + h, hg.add hh, rfl⟩
  zero_mem' := ⟨fun _ => 0, analyticAt_const, rfl⟩
  neg_mem' := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨-g, hg.neg, rfl⟩

def O.const (c : ℂ) : O := ⟨((fun _ => c : ℂ → ℂ) : G0), ⟨fun _ => c, analyticAt_const, rfl⟩⟩

def ev : O →+* ℂ := Germ.valueRingHom.comp O.subtype

def tG : O := ⟨((fun t => t : ℂ → ℂ) : G0), ⟨fun t => t, analyticAt_id, rfl⟩⟩

theorem tendsto_pow_zero (e : ℕ+) : Tendsto (fun t : ℂ => t ^ (e : ℕ)) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun t : ℂ => t ^ (e : ℕ)) (𝓝 0) (𝓝 ((0 : ℂ) ^ (e : ℕ))) :=
    (continuous_pow (e : ℕ)).tendsto 0
  rwa [zero_pow (PNat.ne_zero e)] at h

def ramG (e : ℕ+) : G0 →+* G0 where
  toFun f := f.compTendsto (fun t : ℂ => t ^ (e : ℕ)) (tendsto_pow_zero e)
  map_one' := rfl
  map_mul' f g := Germ.inductionOn₂ f g fun _ _ => rfl
  map_zero' := rfl
  map_add' f g := Germ.inductionOn₂ f g fun _ _ => rfl

def ram (e : ℕ+) : O →+* O :=
  ((ramG e).comp O.subtype).codRestrict O (by
    rintro ⟨_, g, hg, rfl⟩
    refine ⟨g ∘ fun t : ℂ => t ^ (e : ℕ), AnalyticAt.comp_of_eq hg (analyticAt_id.pow _) ?_, ?_⟩
    · simp [PNat.ne_zero e]
    · exact (Germ.coe_compTendsto g (tendsto_pow_zero e)).symm)

def fn (f : O) : ℂ → ℂ := Quotient.out (f : G0)

theorem fn_germ (f : O) : ((fn f : ℂ → ℂ) : G0) = f := Quotient.out_eq _

theorem fn_spec (f : O) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ fn f =ᶠ[𝓝 0] g := by
  obtain ⟨g, hg, hgf⟩ := f.2
  refine ⟨g, hg, Germ.coe_eq.mp ?_⟩
  rw [fn_germ, hgf]

def evaluationAux (F : Polynomial O) (s : ℂ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (F.natDegree + 1), Polynomial.C (fn (F.coeff j) s) * Polynomial.X ^ j

theorem ev_const (c : ℂ) : ev (O.const c) = c := rfl

theorem ev_coordinateGerm : ev tG = 0 := rfl

theorem ev_ram (e : ℕ+) (f : O) : ev (ram e f) = ev f := by
  obtain ⟨_, g, hg, rfl⟩ := f
  show (g ∘ fun t : ℂ => t ^ (e : ℕ)) 0 = g 0
  simp [PNat.ne_zero e]

theorem ramify_coordinateGerm (e : ℕ+) : ram e tG = tG ^ (e : ℕ) := by
  apply Subtype.ext
  show ((((fun t : ℂ => t) ∘ fun t : ℂ => t ^ (e : ℕ)) : ℂ → ℂ) : G0) =
    ((fun t : ℂ => t : ℂ → ℂ) : G0) ^ (e : ℕ)
  rw [← Germ.coe_pow]
  rfl

theorem act_one {n : ℕ} (z : Fin n → ℂ) : act (fun _ => 1) z = z := by
  funext k
  simp [act, moebiusActionComplex]

theorem localParameter_ne_zero : tG ≠ 0 := by
  intro h
  have h1 : ((fun t : ℂ => t : ℂ → ℂ) : G0) = ((fun _ => (0 : ℂ) : ℂ → ℂ) : G0) :=
    congrArg Subtype.val h
  have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t = 0 := nhdsWithin_le_nhds (Germ.coe_eq.mp h1)
  obtain ⟨t, ht, ht'⟩ := (h2.and self_mem_nhdsWithin).exists
  exact ht' (Set.mem_singleton_iff.mpr ht)

def hInf : ℂ → ℂ := UpperHalfPlane.cuspFunction 1 (fun τ => discriminant τ / E₄ τ ^ 3)

def J1 : Prop :=
  (DifferentiableOn ℂ modularJComplex₂ UpperHalfPlaneSet₅ ∧
      DifferentiableOn ℂ (fun z => discriminant (UpperHalfPlane.ofComplex z)) UpperHalfPlaneSet₅) ∧
    (∀ (γ : SL(2, ℤ)) (τ : ℍ), modularJ (γ • τ) = modularJ τ ∧
      discriminant (γ • τ) =
        (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
          ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ 12 * discriminant τ) ∧
    (∀ y0 : ℝ, 0 < y0 → ∃ C : ℝ, ∀ τ : ℍ, y0 ≤ τ.im →
      ‖discriminant τ‖ ≤ C * Real.exp (-2 * Real.pi * τ.im)) ∧
    AnalyticAt ℂ hInf 0 ∧ hInf 0 = 0 ∧
    ∃ Y0 C : ℝ, ∀ z : ℂ, Y0 ≤ z.im →
      modularJComplex₂ z * hInf (ee z) = 1 ∧ 2 * Real.pi * z.im - C ≤ Real.log ‖modularJComplex₂ z‖

def J2 : Prop := Function.Surjective modularJ

def latticeJInvariant (L : PeriodPair) : ℂ := 1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2)

def J3a : Prop :=
  ∀ L L' : PeriodPair, L.g₂ = L'.g₂ → L.g₃ = L'.g₃ → L.lattice = L'.lattice

def J3b : Prop :=
  (∀ L : PeriodPair, 0 < (L.ω₂ / L.ω₁).im → latticeJInvariant L = modularJComplex₂ (L.ω₂ / L.ω₁)) ∧
    (∀ (L : PeriodPair) (l : ℂ), IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic L (IsogenyEstimate.a2 l) = IsogenyEstimate.f l →
      latticeJInvariant L = (IsogenyEstimate.Leg l).c₄ ^ 3 / (IsogenyEstimate.Leg l).Δ) ∧
    ∀ L L' : PeriodPair, latticeJInvariant L = latticeJInvariant L' →
      ∃ s : ℂ, s ≠ 0 ∧ (L'.lattice : Set ℂ) = (fun z => s * z) '' (L.lattice : Set ℂ)

def J3c : Prop := ∀ τ τ' : ℍ, modularJ τ = modularJ τ' → ∃ γ : SL(2, ℤ), τ' = γ • τ

def J3 : Prop := J3a ∧ J3b ∧ J3c

def P0 : Prop :=
  (∀ (e e' : ℕ+) (f : O), ram e (ram e' f) = ram (e * e') f) ∧
    (∀ f : O, f ≠ 0 → ∃ (k : ℕ) (u : O), IsUnit u ∧ f = tG ^ k * u) ∧
    (∀ u : O, IsUnit u → ∃ g : O, (u : G0) = Germ.map Complex.exp (g : G0)) ∧
    IsDomain O

def P1 : Prop :=
  ∀ (F : Polynomial O) (y0 : ℂ), (F.map ev).rootMultiplicity y0 = 1 →
    ∃ y : O, ev y = y0 ∧ F.IsRoot y

def P2a : Prop :=
  ∀ (F : Polynomial O) (y0 : ℂ), F.map ev ≠ 0 → (F.map ev).IsRoot y0 →
    ∃ (e : ℕ+) (y : O), ev y = y0 ∧ (F.map (ram e)).IsRoot y

def P2b : Prop :=
  ∀ F : Polynomial O, F.Monic →
    ∃ (e : ℕ+) (m : Multiset O),
      F.map (ram e) = (m.map fun a => Polynomial.X - Polynomial.C a).prod

def P2c : Prop :=
  ∀ F : Polynomial O, F ≠ 0 →
    ∃ (e : ℕ+) (m : Multiset O), ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ w : ℂ,
      (evaluationAux F (s ^ (e : ℕ))).IsRoot w →
        ∃ y ∈ m, w = fn y s / fn F.leadingCoeff (s ^ (e : ℕ))

def P2 : Prop := P2a ∧ P2b ∧ P2c

def P3a : Prop :=
  ∀ h y : O, h ≠ 0 → ev h = 0 → ev y = 0 →
    ∃ (m : ℕ+) (ψ : O), ev ψ = 0 ∧ (fun s => fn h (fn ψ s)) =ᶠ[𝓝 0] fn (ram m y)

def P3b : Prop :=
  ∀ a b : O, b ≠ 0 → ∃ e : ℕ+, ∀ m : ℕ+, ∃ (e' : ℕ) (φ : O),
    (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ Y0 : ℝ, ∀ u : ℂ, Y0 ≤ u.im →
      fn a (ee u ^ ((e * m : ℕ+) : ℕ)) / fn b (ee u ^ ((e * m : ℕ+) : ℕ)) =
        modularJComplex₂ ((e' : ℂ) * u + fn φ (ee u))

def P3 : Prop := P3a ∧ P3b

def P4a : Prop :=
  ∀ (n : ℕ) (V : Curve n) (i : Fin n), i ∈ V.S → ∀ z0 ∈ UpperHalfPlaneSet₅,
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ 𝓑 : Set (Piece n), 𝓑.Finite ∧ (∀ β ∈ 𝓑, Over β V) ∧
      (∀ z : Fin n → ℂ, (∀ k, z k ∈ UpperHalfPlaneSet₅) → modularJTuple₂ z ∈ V.V → 0 < ‖z i - z0‖ → ‖z i - z0‖ < ρ →
        ∃ β ∈ 𝓑, ∃ u ∈ R, ∃ γ : Fin n → SL(2, ℤ), γ i = 1 ∧ z = act γ (β.β u)) ∧
      ∀ β ∈ 𝓑, ∀ w : ℂ, 0 < ‖w - z0‖ → ‖w - z0‖ < ρ → ∃ u ∈ UpperHalfPlaneSet₅, β.β u i = w

def P4b : Prop :=
  ∀ (n : ℕ) (V : Curve n) (i : Fin n), i ∈ V.S →
    ∃ Y : ℝ, ∃ 𝓑 : Set (Piece n), 𝓑.Finite ∧ (∀ β ∈ 𝓑, Over β V ∧ 0 < β.e i) ∧
      (∀ z : Fin n → ℂ, (∀ k, z k ∈ UpperHalfPlaneSet₅) → modularJTuple₂ z ∈ V.V → Y < (z i).im →
        ∃ β ∈ 𝓑, ∃ u ∈ R, ∃ γ : Fin n → SL(2, ℤ),
          γ i ∈ Subgroup.zpowers ModularGroup.T ∧ z = act γ (β.β u)) ∧
      ∀ β ∈ 𝓑, ∀ w : ℂ, Y < w.im → ∃ u ∈ UpperHalfPlaneSet₅, β.β u i = w

def P4 : Prop := P4a ∧ P4b

def P5 : Prop :=
  ∀ (n : ℕ) (V : Curve n), V.S.Nonempty →
    ∃ 𝓑 : Set (Piece n), 𝓑.Finite ∧ (∀ β ∈ 𝓑, Over β V) ∧
      ∃ V0 : Set (Fin n → ℂ), V0.Finite ∧ V.V ⊆ V0 ∪ ⋃ β ∈ 𝓑, modularJTuple₂ '' (β.β '' R)

def BlockP : Prop := P0 ∧ P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5

def BlockP_given_J : Prop := J1 → J2 → J3 → BlockP

end

end ZilberPinkModularCurves.P
