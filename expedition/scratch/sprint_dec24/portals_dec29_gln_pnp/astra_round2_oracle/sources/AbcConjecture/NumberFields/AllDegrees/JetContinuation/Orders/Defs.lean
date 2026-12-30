import AbcConjecture.NumberFields.AllDegrees.ContinuedJets

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {n : ℕ}

def pairRow (y : Witt p) : Matrix Unit Bool (Witt p) := Matrix.of fun _ b => if b then y else 1

def pairVars (Z X : NameSampleSpace → ZMod (p ^ n)) (z : ZMod (p ^ n)) : Bool → NameSampleSpace → ZMod (p ^ n) :=
  fun b ω => if b then X ω else Z ω + z * X ω

def PairTori (ξ : CombOver W n) (V : Bool → NameSampleSpace → ZMod (p ^ n)) (L : ZMod (p ^ n) → Lvl W.M) : Prop :=
  ∀ (z : ZMod (p ^ n)) (t : (Kb p)ˣ) (y : Witt p) (a : Unit × Fin n → ℝ≥0),
    TendsNear p (fun D => ofUnit ((L z).tor p D (rootUnit D t)) • ξ V (pairRow y) a)
      (ξ V (pairRow ((z.val : Witt p) + WittVector.teichmuller p ((t⁻¹ : (Kb p)ˣ) : Kb p) * (y - (z.val : Witt p)))) a)

def PairUnipotent (ξ : CombOver W n) (V : Bool → NameSampleSpace → ZMod (p ^ n)) (L : ZMod (p ^ n) → Lvl W.M) : Prop :=
  ∀ (w : ZMod (p ^ n)) (t : Kb p) (y : Witt p) (a : Unit × Fin n → ℝ≥0),
    TendsNear p (fun D => ofUnit (torusConjUnipotent L D w (rootLetter D t)) • ξ V (pairRow y) a)
      (ξ V (pairRow (y + WittVector.teichmuller p t * (w.val : Witt p))) a)

def PlaneAction {D : Digits W} (S : Sys D) (U : Set ℝ) (lam : ℝ≥0) : Prop :=
  ∀ (o : ℕ) (ξ : CombOver W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : FiniteLengthSystem.{0} (Kb p)) (X : ExactModuleSystem o Ω (profileInnerProduct p (gam U) (gam U)))
    (φ : Ω.toPP.Hom W.M.toPP) (hφ : FiniteLengthSystem.PreservesLength φ), IsFullRule S U lam o ξ →
    (∀ N, IsAdmissibleModule N → FiniteLengthSystem.mapFiltration₂ φ (hφ Unit) (X.ζ N) = S.zM (gam U) lam ι N) → ∀ z : Witt p, ∃ c : ℝ, ∀ᶠ D in atTop,
      ∀ x : Witt p, (WittVector.frobenius)^[D + o] x = z →
        Near (ofUnit (mkU (fun y => (X.plane y).map hφ) D x) • ((X.plane 0).map hφ).up)
          (ξ (pairVars (fm ι (eA 0 : AA p o)) (fm ι (eA 1 : AA p o)) 0) (pairRow z) (Pi.single ((), Fin.last o) 1))
          (c / (p : ℝ) ^ D)

end AbcNumberFields.DegreeFree.Continued
