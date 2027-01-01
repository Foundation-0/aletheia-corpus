import Continuum.GroundRecognition
namespace CanonicalContinuum.Gap
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {κ η θ : UniversalDet.Ord}
local notation "V₁" => extension M G
open UniversalDet.Limit.Packing
local notation "Λ" => κ.toZFSet
open UniversalDet.Foundations
variable {f₁ f₂ : Z → Z}

def Enumerates (V p x : Z) :=
  ∃ L ∈ V, ∃ D ∈ V, ∃ U ∈ V, ∃ t ∈ V, p = pair L t ∧ t = pair D U ∧ Member V L D U x

theorem enumerates_code {ι : Type} (p x : ι) : Expressible (fun V v => Enumerates V (v p) (v x)) := by
  unfold Enumerates
  firstOrder

theorem enumerates_pair (u : L ∈ V) (v : D ∈ V) (h : U ∈ V) (m : ModelsZF V) :
    Enumerates V (pair L (pair D U)) x ↔ Member V L D U x := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,a,b,c⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp a
    obtain ⟨rfl,rfl⟩ := pair_inj.mp b
    exact c
  exact fun c => ⟨_,u,_,v,_,h,_,m.ordered v h,rfl,rfl,c⟩

theorem width (m : ModelsZFC M) (b' : Base M P R) (g : Generic M P R G) :
    ∃ κ δ, Omega.Big V₁ κ ∧ Next V₁ κ δ ∧ Short M κ P := by
  have v := b'.zfc g m.2
  have ne : P.Nonempty := by
    obtain ⟨p,h⟩ := g.nonempty
    exact ⟨p,g.cond _ h⟩
  obtain ⟨α,a'⟩ := Collapse.size_exists m b'.order.conditions ne
  obtain ⟨F,u,f',_⟩ := a'.bijection m b'.order.conditions ne
  have h : (max α Ordinal.omega0).toZFSet ∈ V₁ := by
    rcases le_total α Ordinal.omega0 with l|l
    · rw [max_eq_right l]
      exact v.1.omega_mem
    rw [max_eq_left l]
    exact b'.ground g a'.mem
  obtain ⟨κ,n⟩ := next_exists v.1 h
  obtain ⟨δ,r⟩ := next_exists v.1 n.mem
  have t' := max_lt_iff.mp (n.above v.1 h)
  exact ⟨κ,δ,⟨n.initial v.1 h,t'.2,n.regular v.1 h (le_max_right _ _) (history v h)⟩,
    r,α,t'.1,F,u,f'⟩

theorem present (h : Ground M V) : ∃ p ∈ V, ∀ x, Enumerates V p x ↔ x ∈ M := by
  obtain ⟨m,P,R,G,b',g,rfl⟩ := h
  obtain ⟨κ,δ,l,r,q⟩ := width m b' g
  have v := b'.zfc g m.2
  have d := Successor.old_ordinal b' r.mem
  have u := b'.ground g (m.1.power _ (m.1.product d d))
  refine ⟨_,v.1.ordered l.card.1 (v.1.ordered r.mem u),fun x => ?_⟩
  exact (enumerates_pair l.card.1 r.mem u v.1).trans (recognize v l r (context m b' g l q) d
    (fun _ i => Successor.old_ordinal b' i) x)

/-- A single formula, uniform even in the ambient world, defines every
set ground from an individual set parameter. No large cardinal is used.
The converse for arbitrary parameters is a separate validity test. -/
theorem uniform_definition :
    ∃ φ : Form (Fin 2), ∀ V M, Geology.Ground M V → ∃ p ∈ V, M = sectionAt V φ p := by
  obtain ⟨φ,e⟩ := enumerates_code (0 : Fin 2) 1
  refine ⟨φ,?_⟩
  intro V M h
  obtain ⟨p,u,w⟩ := present h
  refine ⟨p,u,?_⟩
  ext x
  rw [sectionAt,mem_sep]
  have l (v : x ∈ V) : Holds V φ ![p,x] ↔ x ∈ M :=
    (e V h.zfc.1.trans (fun _ => False) ![p,x] (by intro i; fin_cases i; exact u; exact v)).trans (w x)
  exact ⟨fun i => ⟨h.sub i,(l (h.sub i)).mpr i⟩,fun i => (l i.1).mp i.2⟩
end
end CanonicalContinuum.Gap
