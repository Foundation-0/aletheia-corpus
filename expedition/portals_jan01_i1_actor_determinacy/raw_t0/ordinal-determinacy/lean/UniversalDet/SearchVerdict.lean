import UniversalDet.SearchNiceEval
import UniversalDet.SearchLift

/-! The precise small-forcing formula. It tests the full-collapse
assertion for the graph obtained by pointwise application of the
ground table to the input. All parameters except the play are checked. -/
namespace UniversalDet.Search.Code.Small
noncomputable section
open ZFSet Iteration
local notation "P₂" => ZFSet.pair
variable {M V P R o Y S g t : Z} {δ : Ord} {f : Z → Z}

def Mapped (V ω Y F x z : Z) :=
  ∀ w ∈ V, w ∈ z ↔ ∃ i ∈ ω, ∃ a ∈ Y, ∃ b ∈ V,
    P₂ i a ∈ x ∧ P₂ a b ∈ F ∧ w = P₂ i b

theorem mapped_iff (m : ModelsZF V) (_hg : graphOn Y f ∈ V)
    (x : Play (El Y)) {z : Z} (hz : z ∈ V)
    (hs : seqZ (fun n => f (x n).val) ∈ V) :
    Mapped V omegaZ Y (graphOn Y f) (playZ x) z ↔ seqZ (fun n => f (x n).val) = z := by
  have ev (w : Z) (hw : w ∈ V) :
      w ∈ seqZ (fun n => f (x n).val) ↔ ∃ i ∈ omegaZ, ∃ a ∈ Y, ∃ b ∈ V,
      P₂ i a ∈ playZ x ∧ P₂ a b ∈ graphOn Y f ∧ w = P₂ i b := by
    constructor
    · intro h
      obtain ⟨n,rfl⟩ := mem_range.mp h
      exact ⟨_,natZ_in_omega n,_,(x n).property,_,snd_in m.trans hw,
        (at_nat _ _).mpr rfl,pair_graphOn.mpr ⟨(x n).property,rfl⟩,rfl⟩
    · rintro ⟨i,hi,a,_,b,_,ha,hb,rfl⟩
      obtain ⟨n,rfl⟩ := omegaZ_cases hi
      obtain rfl := (at_nat x n).mp ha
      exact (seqZ_apply _ _ _).mpr (pair_graphOn.mp hb).2.symm
  constructor
  · intro h
    ext w
    exact ⟨fun hw => (h w (m.trans _ hs hw)).mpr ((ev w (m.trans _ hs hw)).mp hw),
      fun hw => (ev w (m.trans _ hz hw)).mpr ((h w (m.trans _ hz hw)).mp hw)⟩
  · rintro rfl
    exact ev

def Verdict (φ : Form (Fin 2)) (V : Z) (v : Fin 7 → Z) :=
  ∃ z ∈ V, Mapped V (v 1) (v 2) (v 3) (v 0) z ∧
    ∃ Q ∈ V, ∃ L ∈ V, Collapse.Defines V (v 1) (v 5) Q L ∧
      Forcing.topTwo V Q L (v 6) φ z (v 4)

theorem verdict_code (φ : Form (Fin 2)) : Expressible (Verdict φ) := by
  unfold Verdict
  apply Expressible.bound
  apply Expressible.conj
  · unfold Mapped
    firstOrder
  apply Expressible.bound
  apply Expressible.bound
  apply Expressible.conj
  · apply Collapse.defines_code
  apply Forcing.topTwo_code

def signed (φ : Form (Fin 2)) (s : Bool) : Form (Fin 7) :=
  if s then (verdict_code φ).choose else .neg (verdict_code φ).choose

theorem signed_iff (φ : Form (Fin 2)) (s : Bool) (v : Fin 7 → Z) (m : ModelsZF V)
    (hv : InModel V v) : Holds V (signed φ s) v ↔ (Verdict φ V v ↔ s = true) := by
  have e := (verdict_code φ).choose_spec V m.trans (fun _ => False) v hv
  cases s
  · exact (not_congr e).trans (by simp)
  · exact e.trans (by simp)

theorem verdict_iff (m : ModelsZF V) (hx : Y ∈ V) (hg : graphOn Y f ∈ V)
    (hs : S ∈ V) (hd : δ.toZFSet ∈ V) (x : Play (El Y))
    (hp : playZ x ∈ V) (hi : seqZ (fun n => f (x n).val) ∈ V) (φ : Form (Fin 2)) (s : Bool) :
    Holds V (signed φ s) ![playZ x,omegaZ,Y,graphOn Y f,S,δ.toZFSet,∅] ↔
      ((Collapse.truth δ).top V φ (twoVars (seqZ (fun n => f (x n).val)) S) ↔ s = true) := by
  have hv : InModel V ![playZ x,omegaZ,Y,graphOn Y f,S,δ.toZFSet,∅] := by
    intro i; fin_cases i; exact hp; exact m.omega_mem; exact hx; exact hg
    exact hs; exact hd; exact m.empty
  rw [signed_iff _ _ _ m hv]
  refine iff_congr ?_ Iff.rfl
  have hQ := Collapse.levy_in m hd
  have hR := (Collapse.levy_order m hd).order.order
  constructor
  · rintro ⟨z,hz,k,Q,hq,L,hl,defn,t⟩
    obtain rfl := (mapped_iff m hg x hz hi).mp k
    obtain ⟨rfl,rfl⟩ := (Collapse.defines_iff m hd hq hl).mp defn
    exact (Forcing.topTwo_iff m m.empty hi hs φ).mp t
  · intro h
    exact ⟨_,hi,(mapped_iff m hg x hi hi).mpr rfl,_,hQ,_,hR,
      (Collapse.defines_iff m hd hQ hR).mpr ⟨rfl,rfl⟩,
      (Forcing.topTwo_iff m m.empty hi hs φ).mpr h⟩

/-- Fixed parameters for the two signed verdict formulas. -/
structure Test (M Y : Z) (δ : Ord) where
  F : Z → Z
  graph : graphOn Y F ∈ M
  S : Z
  fixed : S ∈ M
  large : δ.toZFSet ∈ M
  φ : Form (Fin 2)

namespace Test
variable (b : Test M Y δ)
def args (o t : Z) : Fin 7 → Z :=
  ![t,check o omegaZ,check o Y,check o (graphOn Y b.F),check o b.S,
    check o δ.toZFSet,check o ∅]

theorem inside (a : Order M P R o Y) (ht : t ∈ M) : InModel M (b.args o t) := by
  intro i
  fin_cases i
  · exact ht
  · exact Forcing.check_mem a.m a.top_mem a.m.omega_mem
  · exact Forcing.check_mem a.m a.top_mem a.inside
  · exact Forcing.check_mem a.m a.top_mem b.graph
  · exact Forcing.check_mem a.m a.top_mem b.fixed
  · exact Forcing.check_mem a.m a.top_mem b.large
  · exact Forcing.check_mem a.m a.top_mem a.m.empty

theorem correct (a : Order M P R o Y) (gen : Forcing.Generic M P R g)
    (m : ModelsZF (Forcing.extension M g)) (x : Play (El Y)) (ht : t ∈ M)
    (hx : val g t = playZ x)
    (hi : seqZ (fun n => b.F (x n).val) ∈ Forcing.extension M g) (s : Bool) :
    Holds (Forcing.extension M g) (signed b.φ s) (val g ∘ b.args o t) ↔
      ((Collapse.truth δ).top (Forcing.extension M g) b.φ
        (twoVars (seqZ (fun n => b.F (x n).val)) b.S) ↔ s = true) := by
  have eq : val g ∘ b.args o t =
      ![playZ x,omegaZ,Y,graphOn Y b.F,b.S,δ.toZFSet,∅] := by
    funext i
    fin_cases i <;> first | exact hx | exact val_check (a.top.member gen) _
  rw [eq]
  have sub := a.inclusion gen
  exact verdict_iff m (sub a.inside) (sub b.graph) (sub b.fixed) (sub b.large) x
    ((Forcing.eval_extension M g _).mpr ⟨t,ht,hx⟩) hi b.φ s
end Test

end
end UniversalDet.Search.Code.Small
