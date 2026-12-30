import AbcConjecture.NumberFields.AllDegrees.ContinuedJets

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcNumberFields.DegreeFree AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {D : Digits W}

structure RuleData (S : Sys D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) where
  Ω : FiniteLengthSystem.{0} (Kb p)
  X : ExactModuleSystem m Ω (profileInnerProduct p (gam U) (gam U))
  φ : Ω.toPP.Hom W.M.toPP
  hφ : FiniteLengthSystem.PreservesLength φ
  val : ∀ N, IsAdmissibleModule N → homFiltration hφ (X.ζ N) = S.zM (gam U) lam (Function.Embedding.refl ℕ) N
  Λ : LinePoints X

def nameOf (A : Type) [Fintype A] : A ↪ ℕ :=
  (Fintype.equivFin A).toEmbedding.trans ⟨fun k => k.val + 1, fun _ _ h => Fin.ext (Nat.succ_injective h)⟩

def rowVec {A : Type} [Fintype A] (r : A → Witt p) : WittVec p := ∑ k, Finsupp.single (nameOf A k) (r k)

open Classical in
def carrier {A : Type} [Fintype A] (m : ℕ) (Z : A → NameSampleSpace → ZMod (p ^ (m + 1))) : GG :=
  if h : ∃ g : GG, ∀ k, variableMap₂ g (fm (Function.Embedding.refl ℕ) (eA (nameOf A k) : AA p m)) = Z k then h.choose else 1

def ruleOf {S : Sys D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : RuleData S U lam m) : CombOver W (m + 1) :=
  fun {_ _} _ _ Z w a => carrier m Z • JetTheory.finsetBoxSum Finset.univ fun α => JetTheory.finsetBoxSum Finset.univ fun j : Fin (m + 1) =>
    a (α, j) • homFiltration R.hφ (R.Λ.line (rowVec (w α)) ((j : ℕ) + 1))

def nameLevel {S : Sys D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : RuleData S U lam m) (h : GG) (a : ℕ) : Lvl W.M :=
  Lvl.map (R.hφ.comp (W.act_length h)) (R.X.nl a)

end AbcNumberFields.DegreeFree.Continued
