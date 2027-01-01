import Goldberg.AllStreams

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}
open OrdinalDefinition
variable {U₀ : Operation}
variable {ι : Type} {i' j' r' k' s' : ℕ}

open Literature.Game Literature.CodesAD
variable {v₆ : Fin 6 → Z} {p₆ : Form (Option (Fin 6))} {E₀ : Z → Prop}

variable {uₙ vₙ : Fin n → Z} {Fₙ : Fin n → Text}

open SuslinSelect
variable {ψ : Form (Fin 2)} {ε : Bool}

open Companion Stronger.Cone Boundary.ChoiceGame Literature.Propagation
variable {r₀ : Seat} {σ : Strat}

variable {f g : Z → Z}
variable {E : Z}

def recordsSet (w X G q A : Z) :=
  (∀ a ∈ A, ∃ i ∈ w, ∃ x ∈ X, pair i x ∈ q ∧ pair x a ∈ G) ∧
    ∀ i ∈ w, ∀ x ∈ X, pair i x ∈ q → ∃ a ∈ A, pair x a ∈ G

theorem records_iff (u : IsFunc X E G) (h : IsFunc omegaZ X q) :
    recordsSet omegaZ X G q A ↔ A = im omegaZ (fun i => ev G (ev q i)) := by
  constructor
  · rintro ⟨a,b⟩
    ext x
    rw [im_iff]
    constructor
    · intro i
      obtain ⟨_,k,_,_,e,l⟩ := a _ i
      refine ⟨_,k,?_⟩
      rw [ev_eq (isFunc_iff.mp h).2.1 e,ev_eq (isFunc_iff.mp u).2.1 l]
    rintro ⟨_,k,rfl⟩
    obtain ⟨_,t,e⟩ := b _ k _ (value h k) (Boundary.entry h k)
    rwa [ev_eq (isFunc_iff.mp u).2.1 e]
  rintro rfl
  constructor
  · intro _ r
    obtain ⟨_,k,rfl⟩ := im_iff.mp r
    exact ⟨_,k,_,value h k,Boundary.entry h k,Boundary.entry u (value h k)⟩
  intro i k _ a e
  exact ⟨_,im_iff.mpr ⟨_,k,rfl⟩,by rw [ev_eq (isFunc_iff.mp h).2.1 e]; exact Boundary.entry u a⟩

theorem record_small (m : ModelsZF D) (p : RealCover D E G)
    (a : q ∈ sequences D (Cantor D)) :
    im omegaZ (fun i => ev G (ev q i)) ∈ CountableIn D E := by
  have b := (mem_powers.mp (mem_sep.mp a).1).1
  have f := (mem_sep.mp a).2
  have g := p.1
  have w := m.omega_mem
  apply count_of_lists m (im_mem m w (by model))
  · intro _ r
    obtain ⟨_,k,rfl⟩ := im_iff.mp r
    exact value p.2.1 (value f k)
  refine ⟨_,graph_mem m w (q := fun i => ev G (ev q i)) (by model),?_,?_⟩
  · intro _ _ _ h i
    exact (pair_graphOn.mp h).2.trans (pair_graphOn.mp i).2.symm
  intro _ r
  obtain ⟨_,k,rfl⟩ := im_iff.mp r
  exact ⟨_,k,pair_graphOn.mpr ⟨k,rfl⟩⟩

theorem record_list (m : ModelsZF D) (dc : DC D) (p : RealCover D E G)
    (a : A ∈ CountableIn D E) (n : A.Nonempty) :
    ∃ q ∈ sequences D (Cantor D), recordsSet omegaZ (Cantor D) G q A := by
  let X := (Cantor D).sep fun x => ev G x ∈ A
  have l := (countable_parts a).1
  have g := p.1
  have b : X ∈ D := Rel.sep m (cantor_mem m) (by model)
  obtain ⟨R,y,_,e⟩ := Pullback.coded m b l (p := fun x z => ev G x = z) (by model)
  have r (z) (i : z ∈ A) : ∃ x ∈ X, pair x z ∈ R := by
    obtain ⟨_,j,rfl⟩ := im_iff.mp (p.2.2 ((countable_parts a).2 i))
    have u : _ ∈ X := mem_sep.mpr ⟨j,i⟩
    exact ⟨_,u,(e _ _).mpr ⟨u,i,rfl⟩⟩
  obtain ⟨_,d⟩ := n
  obtain ⟨_,c,_⟩ := r _ d
  obtain ⟨u,h,t⟩ := TA.cover m dc b y a ⟨_,c⟩ r
  have f := play_isFunc u
  have j : IsFunc omegaZ (Cantor D) (playZ u) :=
    isFunc_iff_play.mpr ⟨fun i => ⟨_,(mem_sep.mp (u i).property).1⟩,rfl⟩
  refine ⟨_,mem_sep.mpr ⟨mem_powers.mpr ⟨h,j.1⟩,j⟩,?_,?_⟩
  · intro z k
    obtain ⟨i,w⟩ := t _ k
    have v := (mem_sep.mp (u i).property).1
    exact ⟨_,natZ_in_omega i,_,v,(seqZ_apply _ i _).mpr rfl,
      (e _ _ |>.mp w).2.2 ▸ Boundary.entry p.2.1 v⟩
  intro i k x q v
  have s := value f k
  rw [ev_eq (isFunc_iff.mp f).2.1 v] at s
  exact ⟨_,(mem_sep.mp s).2,Boundary.entry p.2.1 q⟩

end
end VerificationMaster.Goldberg
