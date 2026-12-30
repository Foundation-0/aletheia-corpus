module

public import AbcConjecture.Foundations.HarderNarasimhan.FormFamilies
import AbcConjecture.Foundations.HarderNarasimhan.SubbundleJets.FamilyPullback
import AbcConjecture.Foundations.HarderNarasimhan.SaturatedFamilies.Saturation

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

theorem Fam.Mul.sat_satur {a : Fam M} (h : a.Mul) : a.satur.Sat := SaturatedFamilies.sat_satur h
theorem Fam.Sat.mul {a : Fam M} (h : a.Sat) : a.Mul := BundleJets.mul_of_sat h
theorem Fam.Mul.sup {a a' : Fam M} (h : a.Mul) (h' : a'.Mul) : Fam.Mul fun e => a e ⊔ a' e :=
  fun α β e => (PP.Sub.map_sup ..).trans_le (sup_le_sup (h α β e) (h' α β e))
theorem Fam.Sat.inf {a a' : Fam M} (h : a.Sat) (h' : a'.Sat) : Fam.Sat fun e => a e ⊓ a' e :=
  fun α β e h₀ => by rw [PP.Sub.comap_inf, h α β e h₀, h' α β e h₀]
theorem Fam.sat_const (S : M.Sub Unit) : Fam.Sat fun e => directSumSub fun _ : Fin e => S := SaturatedFamilies.sat_const S
theorem Fam.Mul.degen {N : FiniteLengthSystem.{0} K} (d : FiniteLengthSystem.Degen M N) {a : Fam M} (h : a.Mul) :
    Fam.Mul fun e => d.gr (Fin e) (a e) :=
  fun α β e => (d.map_le _ _).trans ((d.gr _).monotone (h α β e))
theorem Fam.Sat.hom {N : FiniteLengthSystem.{0} K} (φ : M.toPP.Hom N.toPP) {a : Fam M} (h : a.Sat) :
    Fam.Sat (M := N) fun e => φ.app (Fin e) (a e) :=
  fun α β e h₀ => by rw [← φ.app_comap, h α β e h₀]
theorem Fam.Sat.sat_mobius (γ : GL (Fin 2) K) {a : Fam M} (h : a.Sat) :
    Fam.Sat fun e => (a e).map (formMat (γ : Matrix (Fin 2) (Fin 2) K) e) := SaturatedFamilies.sat_map_formMat γ h
theorem Fam.Sat.pull (Λ : Lev K) {a : Fam M} (h : a.Sat) : (a.pull Λ.q).Sat := BundleJets.sat_pull Λ h

@[ext] structure Subbundle₂ (M : FiniteLengthSystem.{0} K) where
  b : Fam M
  sat : b.Sat

namespace Subbundle₂
instance : PartialOrder (Subbundle₂ M) := PartialOrder.lift Subbundle₂.b fun _ _ => Subbundle₂.ext
theorem le_def {𝔟 𝔟' : Subbundle₂ M} : 𝔟 ≤ 𝔟' ↔ ∀ e, 𝔟.b e ≤ 𝔟'.b e := Iff.rfl
def const (S : M.Sub Unit) : Subbundle₂ M := ⟨_, Fam.sat_const S⟩
def inf (𝔟 𝔟' : Subbundle₂ M) : Subbundle₂ M := ⟨_, 𝔟.sat.inf 𝔟'.sat⟩
def gen (a : Fam M) (h : a.Mul) : Subbundle₂ M := ⟨_, h.sat_satur⟩
def join (𝔟 𝔟' : Subbundle₂ M) : Subbundle₂ M := gen _ (𝔟.sat.mul.sup 𝔟'.sat.mul)
def pull (Λ : Lev K) (𝔟 : Subbundle₂ M) : Subbundle₂ M := ⟨_, 𝔟.sat.pull Λ⟩
def hom {N : FiniteLengthSystem.{0} K} (φ : M.toPP.Hom N.toPP) (𝔟 : Subbundle₂ M) : Subbundle₂ N := ⟨_, 𝔟.sat.hom φ⟩
def subbundleMobius (γ : GL (Fin 2) K) (𝔟 : Subbundle₂ M) : Subbundle₂ M := ⟨_, 𝔟.sat.sat_mobius γ⟩
def degen {N : FiniteLengthSystem.{0} K} (d : FiniteLengthSystem.Degen M N) (𝔟 : Subbundle₂ M) : Subbundle₂ N := gen _ (𝔟.sat.mul.degen d)

variable (𝔟 𝔟' : Subbundle₂ M)
def fib (p : K × K) : M.Sub Unit := ⨆ e, (𝔟.b e).map (evRow p e)
def rk : ℝ := ⨆ e, (FiniteLengthSystem.lg (𝔟.b (e + 1)) - FiniteLengthSystem.lg (𝔟.b e))
def FinDeg : Prop := BddAbove (Set.range fun e : ℕ => e * 𝔟.rk - FiniteLengthSystem.lg (𝔟.b e))
def dg : ℝ := ⨆ e : ℕ, (e * 𝔟.rk - FiniteLengthSystem.lg (𝔟.b e))
def jet (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : M.Sub (Fin q) :=
  ⨆ e, ((𝔟.b e).comap (formMat g e)).map (trunc K q e)

end Subbundle₂
end HarderNarasimhan
end AbcFoundations
