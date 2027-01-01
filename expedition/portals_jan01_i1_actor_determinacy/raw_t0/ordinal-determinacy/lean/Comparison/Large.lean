import Comparison.Outside

/-! The precise transfer instances. Inaccessibility is checked
in W. Smallness in the approximation property uses the inner
model's own ranks. No external sets enter the two tests. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
variable {G K W R j k x y : Z}

namespace Application
open Foundations
variable {κ δ η : Ord} {Ω : Cardinal.{0}}
abbrev N := Foundations.Berkeley.N
abbrev lang := Foundations.Berkeley.language


def Cover (W D : Z) (δ : Ord) : Prop :=
  ∀ σ ∈ W, σ ⊆ D → Approx.SmallIn W δ σ →
    ∃ τ ∈ D, Approx.SmallIn D δ τ ∧ σ ⊆ τ

/-- Internal uncountable regular cardinal with every smaller
rank of cardinality below δ. In ZFC this is the inaccessible
condition in its rank formulation. -/
structure Inaccessible (W : Z) (δ : Ord) : Prop where
  uncountable : Ordinal.omega0 < δ
  cardinal : CardinalIn W δ
  regular : Iteration.RegularBound W δ
  ranks : ∀ ξ < δ, ∃ β < δ, ∃ f ∈ W, Onto β.toZFSet (rankIn W ξ) f

/-- A definable inner model of ZF. The defining formula
has no parameters, as suffices for the Berkeley hierarchy. -/
structure Inner (W D : Z) : Prop where
  sub : D ⊆ W
  ground : ModelsZF D
  ordinals : ∀ η : Ord, η.toZFSet ∈ W → η.toZFSet ∈ D
  definition : ∃ φ : Form (Fin 1), ∀ x ∈ W, Holds W φ (fun _ => x) ↔ x ∈ D

/-- Berkeley 3.7, cover and approximation conclusion only.
We use the instance with a smaller supercompact, as in its proof. -/
def Berkeley37 (W : Z) : Prop :=
  ModelsZFC W → UnboundedSupercompacts W → ∀ δ, ExtendibleIn W δ →
    (∃ κ < δ, SupercompactIn W κ) →
      Cover W (N W).carrier δ ∧ Approx.Property W (N W).carrier δ

/-- Berkeley 3.9, for definable inner models of the ambient
ZFC world, in the paper's standing large-cardinal setting. -/
def Hamkins39 (W : Z) : Prop :=
  ModelsZFC W → UnboundedSupercompacts W → ∀ δ, Inaccessible W δ →
    ∀ J, Inner W J → Cover W J δ → Approx.Property W J δ →
      ∀ η > δ, ExtendibleIn W η → ExtendibleIn J η

theorem inaccessible (w : ModelsZFC W) (e : ExtendibleIn W δ) : Inaccessible W δ := by
  have s := supercompact_of_extendible w.1 e
  exact ⟨e.1,e.2.1,Magidor.regular w.1 s,fun _ l => Magidor.small_rank w s l⟩

theorem cover_approx (w : ModelsZFC W) (l : UnboundedExtendibles W) (b : Berkeley37 W)
    (e : ExtendibleIn W δ) (small : ∃ κ < δ, ExtendibleIn W κ) :
    Cover W (N W).carrier δ ∧ Approx.Property W (N W).carrier δ := by
  obtain ⟨κ,k,u⟩ := small
  exact b w (unbounded_supercompacts w.1 l) _ e ⟨_,k,supercompact_of_extendible w.1 u⟩

theorem inner (h : Construction.Witness (N W).carrier W) : Inner W (N W).carrier :=
  ⟨h.sub,h.ground,h.ordinals,lang.inside,(Foundations.Berkeley.describes h.world.1.1).inside⟩

theorem tail (h : Construction.Witness (N W).carrier W)
    (b : Berkeley37 W) (t : Hamkins39 W) :
    ∃ δ, ExtendibleIn W δ ∧ Inaccessible W δ ∧ Cover W (N W).carrier δ ∧
      Approx.Property W (N W).carrier δ ∧
      ∀ η > δ, ExtendibleIn W η → ExtendibleIn (N W).carrier η := by
  obtain ⟨w,l,_⟩ := h.world
  obtain ⟨κ,_,e⟩ := l Ordinal.omega0 w.1.omega_mem
  obtain ⟨δ,k,d⟩ := l κ e.2.1.1
  have a := inaccessible w d
  obtain ⟨c,p⟩ := cover_approx w l b d ⟨κ,k,e⟩
  exact ⟨δ,d,a,c,p,t w (unbounded_supercompacts w.1 l) δ a _ (inner h) c p⟩

theorem transfer (h : Construction.Witness (N W).carrier W)
    (b : Berkeley37 W) (t : Hamkins39 W) : UnboundedExtendibles (N W).carrier := by
  obtain ⟨δ,d,_,_,_,r⟩ := tail h b t
  intro α a
  have e : (max α δ).toZFSet ∈ W := by
    rcases le_total α δ with l|l
    · rw [max_eq_right l]; exact d.2.1.1
    · rw [max_eq_left l]; exact h.sub a
  obtain ⟨η,k,p⟩ := h.world.2.1 _ e
  exact ⟨η,(le_max_left _ _).trans_lt k,r η ((le_max_right _ _).trans_lt k) p⟩
end Application

end
end UniversalDet.TA
