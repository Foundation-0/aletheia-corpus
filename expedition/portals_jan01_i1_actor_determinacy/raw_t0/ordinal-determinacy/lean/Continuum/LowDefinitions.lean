import Continuum.LowView
namespace CanonicalContinuum.Low
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q l m₁ b₁ p₁ : Z}

open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
variable {g ε₀ a b c p : Z} {ε τ : UniversalDet.Ord}
local notation "E₀" => ε.toZFSet
local notation "P₀" => conditions M Γ E₀
local notation "R₀" => reverse P₀
variable (w : Ready M γ ε)

open CanonicalContinuum.Coding (Short PowerBound small_ordinal)
open UniversalDet.Search.Code.Small
local notation "HH" => Star.hereditary V₁ Γ
/-- A uniform external scheme. A need not be given as an element of H. -/
def Defined (H X A : Z) :=
  ∃ (n : ℕ) (φ : Form (Option (Fin n))) (v : Env (Fin n)),
    InModel H v ∧ (∀ i, (v i).IsOrdinal) ∧
      A = (sequences H X).sep (fun p => Holds H φ (bindVar p v))

def Scheme (H : Z) :=
  ∀ α : UniversalDet.Ord, α.toZFSet ∈ H → 0 < α →
    ∀ A, Defined H α.toZFSet A → WinnerIn H α.toZFSet A

theorem defined_of_class (d : Class H ZFSet.IsOrdinal A) (h : A ⊆ sequences H X) :
    Defined H X A := by
  obtain ⟨n,φ,v,a,b,c⟩ := Pred.unpack (S := fun x => x ∈ A) d
  refine ⟨n,φ,v,a,b,?_⟩
  ext x
  rw [mem_sep]
  have t (e : x ∈ sequences H X) := (mem_inter.mp (mem_sep.mp e).1).2
  exact ⟨fun k => ⟨h k,(c _ (t (h k))).mpr k⟩,fun k => (c _ (t k.1)).mp k.2⟩

theorem hclass (m : ModelsZF M) (i : Γ ∈ M) :
    Class M ZFSet.IsOrdinal (Star.hereditary M Γ) := by
  have e := Pred.of_code (T := ZFSet.IsOrdinal) m (Star.test_code
    (some (0 : Fin 1)) none)
  apply (e.constants (f := fun _ => Γ) (fun _ => parameter i (isOrdinal_toZFSet _))).change
  intro v _
  exact (Star.test_iff m i).trans (Star.member m).symm

theorem ordinal_iff (m : ModelsZF M) (i : Γ ∈ M) (l : Ω₀ ≤ γ) (n : Next M γ ε) :
    A₀ ∈ Star.hereditary M Γ ↔ α < ε := by
  rw [Star.Iterate.transitive_iff m i l (isOrdinal_toZFSet α).isTransitive]
  refine ⟨fun k => lt_of_not_ge (fun e => n.large
    (k.2.adjust (fun _ j => j) (Limit.Packing.sub e))),fun k => ⟨low m n.mem k,n.small α k⟩⟩

namespace View

theorem up (t : View H V A₀) (h : Class V ZFSet.IsOrdinal H) (a : Defined H A₀ A) :
    IsPayoff V A₀ A ∧ OD V A := by
  obtain ⟨n,φ,v,u,b,rfl⟩ := a
  rw [t.plays_eq]
  have x := Obstruction.sequences_def t.model (t.sub t.alphabet)
  have d := (Definition.relativize t.sub h φ).constants (f := v)
    (fun i => parameter (t.sub (u i)) (b i))
  have y : Class V ZFSet.IsOrdinal ((sequences V A₀).sep (fun p => Holds H φ (bindVar p v))) :=
    (Pred.conj x.members d).change (fun _ _ => by rw [mem_sep])
  have e := y.capture t.model x.1 sep_subset
  exact ⟨⟨e.1,fun _ k => isFunc_iff_play.mp (mem_sep.mp (mem_sep.mp k).1).2⟩,od_iff.mpr e⟩

theorem of_od (t : View H V X) (a : IsPayoff H X A) (b : OD H A) :
    Defined H X A := by
  apply defined_of_class (od_iff.mp b).members
  rw [t.plays_eq]
  exact pay_sub t.model (t.payoff_iff.mp a)

end View

end
end CanonicalContinuum.Low
