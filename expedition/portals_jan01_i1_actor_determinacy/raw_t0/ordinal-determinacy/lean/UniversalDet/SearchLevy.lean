import UniversalDet.SearchHomogeneity
import UniversalDet.Homogeneous

/-! Discharge Lévy homogeneity through the actual forcing translation. -/
namespace UniversalDet.Search.Code.Collapse
noncomputable section
open ZFSet
local notation "P₂" => ZFSet.pair
variable {M P R : Z} {δ : Ord}

def truth (δ : Ord) : LevyTruth δ where
  top V := Forcing.top V (levy δ) (reverse (levy δ)) ∅
  homogeneous := by
    intro V H m hd collapse φ v hv
    obtain ⟨_,g,hg,_,e⟩ := collapse
    have gen := reverse_generic (P := levy δ) (fun _ => levy_mem) hg
    exact Forcing.top_iff (levy_order m hd) (top _) (homogeneous m hd) gen
      (Iteration.raw_valuation e m.trans).universe_eq φ v hv

def Defines (M ω D P R : Z) :=
  (∀ p ∈ M, p ∈ P ↔ LevyTest M ω D p) ∧
    (∀ a ∈ M, a ∈ R ↔ ∃ p ∈ P, ∃ q ∈ P, a = P₂ p q ∧ ∀ z ∈ q, z ∈ p)

theorem defines_code {α : Type} (ω d p r : α) :
    Expressible (fun W v => Defines W (v ω) (v d) (v p) (v r)) := by
  unfold Defines
  apply Expressible.conj
  · apply Expressible.univ
    apply Expressible.iff
    · apply Expressible.member
    · apply levy_expressible
  firstOrder

theorem defines_iff (m : ModelsZF M) (hd : δ.toZFSet ∈ M) (hp : P ∈ M) (hr : R ∈ M) :
    Defines M omegaZ δ.toZFSet P R ↔ P = levy δ ∧ R = reverse (levy δ) := by
  have hP := levy_in m hd
  have hR := (levy_order m hd).order.order
  constructor
  · rintro ⟨a,b⟩
    have eq : P = levy δ := by
      ext z
      constructor
      · intro hz
        have hv := m.trans _ hp hz
        exact levy_mem.mpr ((levy_iff m hd hv).mp ((a z hv).mp hz))
      · intro hz
        have hv := m.trans _ hP hz
        exact (a z hv).mpr ((levy_iff m hd hv).mpr (levy_mem.mp hz))
    refine ⟨eq,?_⟩
    rw [eq] at b
    ext z
    constructor
    · intro hz
      obtain ⟨p,hp',q,hq,rfl,k⟩ := (b _ (m.trans _ hr hz)).mp hz
      exact reverse_mem.mpr ⟨hp',hq,fun {_} => k _⟩
    · intro hz
      obtain ⟨p,hp',q,hq,e,k⟩ := (mem_sep.mp hz).2
      exact (b _ (m.trans _ hR hz)).mpr ⟨p,hp',q,hq,e,fun _ h => k h⟩
  · rintro ⟨rfl,rfl⟩
    constructor
    · intro p h
      exact levy_mem.trans (levy_iff m hd h).symm
    · intro z _
      constructor
      · intro h
        obtain ⟨p,hp',q,hq,e,k⟩ := (mem_sep.mp h).2
        exact ⟨p,hp',q,hq,e,fun _ h => k h⟩
      · rintro ⟨p,hp',q,hq,rfl,k⟩
        exact reverse_mem.mpr ⟨hp',hq,fun {_} => k _⟩

end
end UniversalDet.Search.Code.Collapse
