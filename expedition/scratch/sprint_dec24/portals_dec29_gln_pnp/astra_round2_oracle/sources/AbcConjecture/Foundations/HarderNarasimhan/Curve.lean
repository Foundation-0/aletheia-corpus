module

public import AbcConjecture.Foundations.HarderNarasimhan.SubbundleJets
public import AbcConjecture.Foundations.HarderNarasimhan.IntegerGradings

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

def jetLabel (z : M.F) (q : ℕ) : Fil (M.Sub (Fin q)) := directSumFiltration fun i : Fin q => z.addConst (i : ℕ)
def filtrationLattice (z : M.F) (R : ℕ) : M.Sub (Fin (2 * R)) := directSumSub fun i : Fin (2 * R) => z.step (R - i)

namespace Subbundle₂
variable (𝔟 : Subbundle₂ M)
def conInt (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R : ℕ) : ℝ :=
  FiniteLengthSystem.lg (M := M) (𝔟.jet g (2 * R) ⊓ filtrationLattice z R) - R * 𝔟.rk
def con (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) : ℝ := limUnder atTop fun q : ℕ =>
  (ip (jetLabel z q) (Fil.ind (𝔟.jet g q)) - ip (jetLabel (0 : M.F) q) (Fil.ind (𝔟.jet g q))) / q
def cell (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R j : ℕ) : M.Sub Unit :=
  (𝔟.jet g (2 * R + 1) ⊓ directSumSub fun i : Fin (2 * R + 1) =>
    z.step (R - i + if (i : ℕ) < j then 1 else 0)).map (coord K _ j) ⊔ z.step (R - j + 1)
end Subbundle₂

def Subbundle₂.subbundleGradedFiber (𝔟 : Subbundle₂ M) (g : Matrix (Fin 2) (Fin 2) K) (c : Cells M) : M.Sub Unit :=
  ⨆ j : Fin (2 * c.R + 1), 𝔟.cell g c.z c.R j ⊓ c.z'.step (j - c.R)

structure Curve (M : FiniteLengthSystem.{0} K) where
  step : ℝ → Subbundle₂ M
  fin : (Set.range step).Finite
  deg : ∀ a, (step a).FinDeg
  anti : Antitone step
  left : ∀ a, ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, step s = step a
  low : ∃ a, step a = Subbundle₂.const ⊤
  high : ∃ a, step a = Subbundle₂.const ⊥

namespace Curve
variable (c c' : Curve M)
theorem isFil_map {L : Type*} [RkLat L] (f : Subbundle₂ M → L) (hf : Monotone f) (ht : f (Subbundle₂.const ⊤) = ⊤)
    (hb : f (Subbundle₂.const ⊥) = ⊥) : IsFil fun a => f (c.step a) := by
  refine IsFil.of_bounded (fun a b h => hf (c.anti h)) (fun a => ?_) ?_ ?_
  · obtain ⟨ε, hε, h⟩ := c.left a
    exact ⟨ε, hε, fun s hs => by rw [h s hs]⟩
  · obtain ⟨a, h⟩ := c.low; exact ⟨a, by rw [h, ht]⟩
  · obtain ⟨a, h⟩ := c.high; exact ⟨a, by rw [h, hb]⟩
theorem isFil_fib (p : K × K) : IsFil fun a => (c.step a).fib p :=
  c.isFil_map (·.fib p) (fun _ _ h => Subbundle₂.fib_mono h p) (Subbundle₂.const_fib _ p) (Subbundle₂.const_fib _ p)
def fib (p : K × K) : M.F := (c.isFil_fib p).fil
theorem isFil_jet (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) (q : ℕ) : IsFil fun a => (c.step a).jet g q :=
  c.isFil_map (·.jet g q) (fun _ _ h => Subbundle₂.jet_mono h g q) ((Subbundle₂.const_jet _ hg q).trans directSumSub_top)
    ((Subbundle₂.const_jet _ hg q).trans directSumSub_bot)
def jet (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) (q : ℕ) : Fil (M.Sub (Fin q)) := (c.isFil_jet g hg q).fil
def dg : ℝ := ∫ a, (c.step a).dg
def genericProduct : ℝ := limUnder cofinite fun s : K => ip (c.fib (s, 1)) (c'.fib (s, 1))
def genericDist : ℝ := √(c.genericProduct c + c'.genericProduct c' - 2 * c.genericProduct c')
def conInt (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R : ℕ) : ℝ :=
  ∫ a, ((c.step a).conInt g z R - if a < 0 then z.mean else 0)
def con (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) : ℝ :=
  ∫ a, ((c.step a).con g z - if a < 0 then z.mean else 0)
end Curve

end HarderNarasimhan
end AbcFoundations
