import Continuum.ODProgram
namespace CanonicalContinuum.Referee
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
variable {C Q Z₁ Z₂ H₁ H₂ c d f g h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
variable {s₀ : Forcing.Presentation} {π τ : Z → Prop}
local notation "V₂" => extension K G
open UniversalDet.Comparison.Hull

variable {σ τ₀ : Type}

def inside (d : Form (Option σ)) {ι τ₀ : Type} (u : σ → τ₀) (f : ι → τ₀) :
    Form ι → Form τ₀
  | .eq a b => .eq (f a) (f b)
  | .mem a b => .mem (f a) (f b)
  | .pred a => .pred (f a)
  | .neg p => .neg (inside d u f p)
  | .conj p q => .conj (inside d u f p) (inside d u f q)
  | .ex p => .ex (.conj (Comparison.Hull.rename (Option.map u) d)
      (inside d (some ∘ u) (Option.map f) p))

def Describes (V K : Z) (d : Form (Option σ)) (v : Env σ) :=
  K ⊆ V ∧ ∀ x ∈ V, Holds V d (bindVar x v) ↔ x ∈ K

theorem inside_iff {d : Form (Option σ)} {v : Env σ} (s : Describes V K d v)
    (φ : Form ι) (u : σ → τ₀) (f : ι → τ₀) (w : Env τ₀) (p : w ∘ u = v) :
    Holds V (inside d u f φ) w ↔ Holds K φ (w ∘ f) := by
  induction φ generalizing τ₀ with
  | eq | mem | pred => rfl
  | neg _ ih => exact not_congr (ih _ _ _ p)
  | conj _ _ a b => exact and_congr (a _ _ _ p) (b _ _ _ p)
  | ex φ ih =>
    have a (x : Z) (h : x ∈ V) :
        Holds V (Comparison.Hull.rename (Option.map u) d) (bindVar x w) ↔ x ∈ K := by
      unfold Holds
      rw [Comparison.Hull.sat_rename,bind_comp,p]
      exact s.2 _ h
    have b (x : Z) : Holds V (inside d (some ∘ u) (Option.map f) φ) (bindVar x w) ↔
        Holds K φ (bindVar x (w ∘ f)) := by
      rw [ih (some ∘ u) (Option.map f) (bindVar x w) p,Comparison.Hull.bind_comp]
    exact ⟨fun ⟨x,h,i,j⟩ => ⟨x,(a x h).mp i,(b x).mp j⟩,
      fun ⟨x,i,j⟩ => ⟨x,s.1 i,(a x (s.1 i)).mpr i,(b x).mpr j⟩⟩

def testIn (d : Form (Option σ)) : Form σ := inside d id Empty.elim psiFormula

theorem testIn_iff {d : Form (Option σ)} {v : Env σ} (s : Describes V K d v)
    (m : ModelsZF K) : Holds V (testIn d) v ↔ Psi K := by
  have e : v ∘ (Empty.elim : Empty → σ) = Empty.elim := funext fun i => i.elim
  unfold testIn
  rw [inside_iff s psiFormula id Empty.elim v rfl,e,psi_iff m]

theorem comparison160 (p : Prefixes K B) (h : Class B ZFSet.IsOrdinal K) :
    (∀ X ∈ K, ∀ A ∈ K, ∀ i, Wins B X A i ↔ Weak.Can K X A i) ∧
    (∀ X ∈ K, ∀ A, (IsPayoff B X A ∧ OD B A) ↔ (IsPayoff K X A ∧ OD K A)) ∧
    (UniversalOD B ↔ Holds K psiFormula Empty.elim) ∧
    (UniversalOD B ↔ Scheme K) ∧ (UniversalOD B ↔ ODSystems K) ∧
    (∀ (d : Form (Option Empty)) (V : Z), Describes V K d Empty.elim →
      (UniversalOD B ↔ Holds V (testIn d) Empty.elim)) :=
  ⟨fun _ x _ a i => p.games x a i,fun _ x _ => p.equal_od h x,
    p.sentence_test h,p.scheme_test h,(p.exact_test h).trans (systems_iff p.ground),
    fun _ _ v => (p.exact_test h).trans (testIn_iff v p.ground).symm⟩

theorem presented160 (a : Presented s₀ U K G P R) (cuts : CofinalCuts s₀ K G P R)
    (d : DC K) (cnt : (K : Set Z).Countable) (h : Class V₂ ZFSet.IsOrdinal K) :
    (∀ X ∈ K, ∀ A ∈ K, ∀ i, Wins V₂ X A i ↔ Weak.Can K X A i) ∧
    (∀ X ∈ K, ∀ A, (IsPayoff V₂ X A ∧ OD V₂ A) ↔ (IsPayoff K X A ∧ OD K A)) ∧
    (UniversalOD V₂ ↔ Holds K psiFormula Empty.elim) ∧
    (UniversalOD V₂ ↔ Scheme K) ∧ (UniversalOD V₂ ↔ ODSystems K) ∧
    (∀ (δ : Form (Option Empty)) (V : Z), Describes V K δ Empty.elim →
      (UniversalOD V₂ ↔ Holds V (testIn δ) Empty.elim)) :=
  comparison160 (prefixes a cuts d cnt) h

end
end CanonicalContinuum.Referee
