import GaussianModel.Foundations.CodesAndCurves.UnscaledDerivation
import GaussianModel.Foundations.CodesAndCurves.Rigidity.Main
import GaussianModel.Foundations.CodesAndCurves.Rigidity.RankEstimatesPrice
import GaussianModel.Foundations.CodesAndCurves.Symmetry.Defs

namespace GaussianFoundations.Probe
open RiemannRochFamily

instance richFamilyGivesCurve_of_riemannRoch [RiemannRoch] : RichFamilyGivesCurve := by
  refine ⟨fun {Z L} _ b A h inj (sym : Symmetric Neutral A) => ?_⟩
  let F : Family Z := ⟨L, A⟩
  obtain ⟨G, H, d, ⟨s⟩⟩ := Shadow.exists_solution (F := F) h sym inj
  have hG := Rich.derived (F := F) h d
  obtain ⟨c, eC, eA, -⟩ := (Symmetric.derived (F := F) sym h d).exists_curve hG (h.injective hG.1 inj) H
  obtain ⟨a, a0, low⟩ := (Symmetric.linear (F := F) sym h inj).le_ht
  have rich := h.map s.φ fun _ => s.covers
  obtain ⟨C, σ, hC, -⟩ := Rigidity.out c s.ψ (fun z => s.φ (A z)) rich.prices s.equivariant s.neutral_apply rich.bdl ⟨_, rich.ht_le⟩
    ⟨1, s.φ.ht_eq (h.bdl 1) ▸ ((mul_pos a0 (Z.exp_pos 1)).trans_le (low 1 _ (h.bdl 1) (by simpa [F]))).ne'⟩ (by rw [eC, eA]; exact s.twin)
  rw [eC] at hC
  refine ⟨s.K, _, s.φ, s.keeps, s.swaps, ?_⟩
  intro _
  obtain ⟨X, rfl, e, lip⟩ := (rich.mono (Q := C.toClass) fun _ _ _ => (hC _).2).exists_curve (h.injective rich.1 inj) σ fun u n g z K k =>
    sym.map h s.φ u n g z K (C.neutral k)
  exact ⟨X, e, fun n => (hC _).2 (s.covers n), lip⟩

open Integers in
theorem theoremB [RichFamilyGivesCurve] [ReducedFamilies] {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
    (θ : Classes D Z) {A : Z → L.Sub Unit} (code : θ.IsCode A) (finite : FiniteHeight A) (moves : ∃ z, ¬Neutral (A z)) :
    ∃ (Z' Z'' : Flow) (i : Z' →ₜ* Z) (q : Z'.Hom Z'') (ρ : Acts Z' (fieldOf A)) (A' : Z'' → L.Sub Unit),
      Function.Injective i ∧ (∀ u, Z.pos (i u) = Z'.pos u) ∧ Set.range i = symmetries A ∧ (∀ u, q u = 1 ↔ ∀ z, A (z * i u) = A z) ∧
      (∀ u z, ρ u (A z) = A (z * i u)) ∧ (∀ u z, ρ u (A' z) = A' (z * q u)) ∧ fieldOf A' = fieldOf A ∧
      ∃ (L' : Lin) (_ : World L') (φ : Ext L L') (X : Curve L' Z''), X.A = (fun z => φ (A' z)) ∧
        (∀ {ι : Type} [Finite ι] {Y : L.Sub ι}, Neutral Y → X.C (φ Y)) ∧ (θ.Lipschitz A → X.Lipschitz) := by
  obtain ⟨Z', Z'', i, q, ρ, A', h₁, h₂, h₃, h₄, h₅, h₆, h₇, inj, _, _, φ, b, rich, sym, -, -, lip⟩ := ReducedFamilies.out θ code finite moves
  obtain ⟨L', _, χ, -, -, H⟩ := RichFamilyGivesCurve.out rich (φ.isometry.injective.comp inj) sym
  obtain ⟨X, e, const, lip'⟩ := @H inferInstance
  exact ⟨Z', Z'', i, q, ρ, A', h₁, h₂, h₃, h₄, h₅, h₆, h₇, L', _, χ.comp φ, X, e, fun n => const (φ.neutral_iff.2 n), lip' ∘ lip⟩

end GaussianFoundations.Probe
