import Goldberg.AccountDown

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}
variable {M N O : Z}
variable {r' s' t' u' : Z → Z}
variable {E : Z → Z → Z → Prop} {φ : Form (Fin 2)} {dd : Dictionary}
open Foundations Construct
variable {α β : Type} {d' : α → Z} {T' : Z}

def NameClosed (D I : Z) :=
  omegaZ ⊆ I ∧ ∀ x ∈ I, ∀ y ∈ I, CodesAD.link D (natZ 0) x y ∈ I

def SimpleKeys (D : Z) (key : TruthKey) :=
  ∀ I, I ⊆ Cantor D → NameClosed D I → HasKeys key I

def codec (D : Z) := graphOn (prod (Cantor D) (Cantor D)) fun x =>
  CodesAD.triple D (natZ 0) (left x) (right x)

theorem codec_old (m : ModelsZF D) : codec D ∈ D :=
  graph_mem m (m.product (m.power _ m.omega_mem) (m.power _ m.omega_mem))
    (CodesAD.triple_fn m (natZ_mem m 0))

theorem hull_eval (h : Hull H Y) (v : graphOn A f ∈ H)
    (b : x ∈ H) (j : x ∈ A) : f x ∈ H := by
  refine h.entry v b ?_ (pair_graphOn.mpr ⟨j,rfl⟩)
  intro _ _ _ k l
  exact (pair_graphOn.mp k).2.trans (pair_graphOn.mp l).2.symm

theorem hull_preimage (h : Hull H Y) (v : graphOn A f ∈ H)
    (b : y ∈ H) (j : ∃ x ∈ A, f x = y) : ∃ x ∈ H ∩ A, f x = y := by
  have p : Expressible (fun _ (u : Option (Fin 2) → Z) =>
      pair (u none) (u (some 0)) ∈ u (some 1)) := by firstOrder
  obtain ⟨x,a,k⟩ := j
  have c : pair x y ∈ graphOn A f := pair_graphOn.mpr ⟨a,k.symm⟩
  obtain ⟨z,l,g⟩ := h.reflect p ![y,graphOn A f] (by intro i; fin_cases i; exact b; exact v)
    ⟨_,fst_in h.trans (h.trans _ (h.sub v) c),c⟩
  have r := pair_graphOn.mp (show pair z y ∈ graphOn A f from g)
  exact ⟨_,mem_inter.mpr ⟨l,r.1⟩,r.2.symm⟩

theorem hull_closed_names (m : ModelsZF D) (h : Hull H Y)
    (v : codec D ∈ H) (w : omegaZ ∈ H) : NameClosed D (H ∩ Cantor D) := by
  constructor
  · intro i j
    obtain ⟨n,rfl⟩ := omegaZ_cases j
    exact mem_inter.mpr ⟨h.nat w n,CodesAD.tag_real m n⟩
  intro x i y j
  obtain ⟨a,b⟩ := mem_inter.mp i
  obtain ⟨c,d⟩ := mem_inter.mp j
  have t := pair_mem_prod.mpr ⟨b,d⟩
  have e : pair (pair x y) (CodesAD.link D (natZ 0) x y) ∈ codec D :=
    pair_graphOn.mpr ⟨t,rfl⟩
  have l : pair x y ∈ H := h.unique (Expressible.ordered (some 0) (some 1) none)
    ![x,y] (by intro i; fin_cases i; exact a; exact c)
    (fst_in h.trans (h.trans _ (h.sub v) e)) (fun _ _ => Iff.rfl)
  exact mem_inter.mpr ⟨hull_eval (f := fun x => CodesAD.triple D (natZ 0) (left x) (right x)) h v l t,(CodesAD.links m 0 b d).1⟩

end
end VerificationMaster.Goldberg
