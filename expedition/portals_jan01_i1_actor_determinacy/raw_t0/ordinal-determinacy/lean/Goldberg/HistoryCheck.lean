import Goldberg.WitnessPath

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {α β γ : Type} {M N O : Z} {f g h : (α → Z) → Z} {P : (α → Z) → Z → Prop}
variable {A₀ : Z → Prop} {φ : Form (Fin 2)} {dd : Dictionary} {key : TruthKey}
open Foundations Construct OrdinalDefinition
variable {n : ℕ} {P₀ : Z → Prop}

structure TestDomain (U : Z) : Prop where
  home : TableHome U
  trans : U.IsTransitive
  defines : ∀ X ∈ U, ∀ B ∈ U, Construct.Test U omegaZ X ∅ B ↔ Construct.Definable X ∅ B
  subsets : ∀ X ∈ U, ∀ B, Construct.Definable X ∅ B → B ∈ U

theorem test_zf (m : ModelsZF D) : TestDomain D :=
  ⟨home_zf m,m.trans,fun _ a _ _ => Construct.test_iff m a m.empty,
    fun _ a _ b => Construct.definable_in m a m.empty b⟩

theorem test_hc (m : ModelsZF D) (dc : DC D) : TestDomain (hereditary D) :=
  ⟨home_hc m dc,objects_trans m m.omega_mem,
    fun _ a _ _ => hc_definition m dc a (home_hc m dc).empty,
    fun _ a _ b => hc_subset m dc a
      (Construct.definable_in m (hc_old m a) m.empty b) b.1⟩

def ChartShape (U M X I H : Z) :=
  M.IsTransitive ∧ X ∈ M ∧ I ∈ M ∧ H ∈ M ∧ Listing.OrdinalTest I ∧
  (∀ y ∈ H, ∃ i ∈ I, ∃ x ∈ U, y = pair i x) ∧
  (∀ i ∈ I, ∃ x ∈ U, pair i x ∈ H) ∧
  ∀ i ∈ U, ∀ x ∈ U, ∀ y ∈ U, pair i x ∈ H → pair i y ∈ H → x = y

theorem shape_code (i j k l : α) :
    Expressible (fun W v => ChartShape W (v i) (v j) (v k) (v l)) := by
  unfold ChartShape ZFSet.IsTransitive Listing.OrdinalTest
  firstOrder

theorem shape_iff (a : U.IsTransitive) (r : M ∈ U) :
    ChartShape U M X I H ↔ Ledger M X I H ∧ H = graphOn I (ev H) := by
  constructor
  · rintro ⟨s,x,i,h,o,l,t,e⟩
    have w := a _ r h
    have q : UniqueValues H := fun {_ _ _} b c =>
      e _ (fst_in a (a _ w b)) _ (snd_in a (a _ w b)) _ (snd_in a (a _ w c)) b c
    have j (y) (g : y ∈ I) : pair y (ev H y) ∈ H := by
      obtain ⟨z,_,u⟩ := t _ g
      rw [ev_eq q u]; exact u
    refine ⟨⟨s,x,i,h,Listing.ordinal_iff.mp o,q,j⟩,?_⟩
    ext p
    constructor
    · intro b
      obtain ⟨_,z,_,_,rfl⟩ := l _ b
      exact pair_graphOn.mpr ⟨z,(ev_eq q b).symm⟩
    intro b
    obtain ⟨_,z,rfl⟩ := mem_graphOn.mp b
    exact j _ z
  rintro ⟨l,h⟩
  refine ⟨l.trans,l.seed,l.time,l.book,Listing.ordinal_iff.mpr l.ord,?_,
    fun _ b => ⟨_,a _ r (l.old b),l.lines _ b⟩,fun _ _ _ _ _ _ r t => l.unique r t⟩
  intro y b
  obtain ⟨_,i,rfl⟩ := mem_graphOn.mp (h ▸ b)
  exact ⟨_,i,_,a _ r (l.old i),rfl⟩

end
end VerificationMaster.Goldberg
