import Goldberg.FirstBase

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

open Search.Code.Listing
variable {τ : Form (Option (Fin n))} {mask : Fin n → Bool}

def denseAt (D K T F L x : Z) :=
  ∀ d ∈ CountableIn D (Cantor D), ∃ i ∈ K, ev L i ∈ Sample.tuples D T ∧
    left (ev L i) ∈ i ∧ ∀ z ∈ d, Sample.test (ev L i) (ev F z) ↔ Sample.test x (ev F z)

def denseSlot (X K F L R x d : Z) :=
  K.sep fun i => ev L i ∈ X ∧ left (ev L i) ∈ i ∧
    ∀ z ∈ d, pair (ev L i) (ev F z) ∈ R ↔ pair x (ev F z) ∈ R

theorem denseSlot_fn (m : ModelsZF D) (a : X ∈ D) (k : K ∈ D) (f : F ∈ D) (l : L ∈ D)
    (r : R ∈ D) (b : x ∈ D) : Fn D (fun d => firstIn (denseSlot X K F L R x d)) := by
  unfold firstIn denseSlot left
  model

theorem dense_fits (m : ModelsZF D) (ad : AD D) (k : K ∈ D) (o : K.IsOrdinal)
    (t : T ∈ D) (f : F ∈ D) (u : IsFunc (Cantor D) (Sample.tests D) F)
    (on : ∀ y ∈ Sample.tests D, ∃ z ∈ Cantor D, ev F z = y)
    (h : ∀ x ∈ Sample.tuples D T, ∃ L ∈ D, denseAt D K T F L x) :
    Sample.Fits D T K := by
  have a := Sample.tuples_old m t
  obtain ⟨R,r,_,eq⟩ := Pullback.coded m a (Sample.tests_small m).1 (Sample.test_pred m)
  have e (x) (i : x ∈ Sample.tuples D T) (y) (j : y ∈ Sample.tests D) :
      pair x y ∈ R ↔ Sample.test x y :=
    (eq _ _).trans ((and_iff_right i).trans (and_iff_right j))
  have v := Literature.martin m ad
  intro x b
  obtain ⟨L,l,g⟩ := h _ b
  let p := fun d => firstIn (denseSlot (Sample.tuples D T) K F L R x d)
  have c := m.trans _ a b
  have y : Fn D p := denseSlot_fn m a k f l r c
  have access (d) (w : d ∈ degrees D) :
      p d ∈ K ∧ ev L (p d) ∈ Sample.tuples D T ∧ left (ev L (p d)) ∈ p d ∧
      ∀ z ∈ d, pair (ev L (p d)) (ev F z) ∈ R ↔ pair x (ev F z) ∈ R := by
    have d' : d ∈ CountableIn D (Cantor D) := by
      obtain ⟨_,q,rfl⟩ := im_iff.mp w
      exact Machine.small_degree m q
    obtain ⟨i,j,z,y',s⟩ := g _ d'
    apply mem_sep.mp (Coding.minimum o (show denseSlot (Sample.tuples D T) K F L R x d ⊆ K from sep_subset) ?_)
    refine ⟨i,mem_sep.mpr ⟨j,z,y',?_⟩⟩
    intro w q
    have t' := value u ((countable_parts d').2 q)
    rw [e _ z _ t',e _ b _ t']
    exact s _ q
  have all : AE (Boundary.martin D) (fun d => p d ∈ K) := .of_all v fun _ w => (access _ w).1
  have meas := push_measure m v k y all
  have ok : AE (push D K (Boundary.martin D) p) fun i =>
      ev L i ∈ Sample.tuples D T ∧ left (ev L i) ∈ i := by
    apply (push_event m v k y all (p := fun i =>
      ev L i ∈ Sample.tuples D T ∧ left (ev L i) ∈ i) (by unfold left; model)).mpr
    exact AE.of_all v fun _ w => ⟨(access _ w).2.1,(access _ w).2.2.1⟩
  refine ⟨_,meas,_,l,ok,?_⟩
  intro q j
  obtain ⟨z,hz,rfl⟩ := on _ j
  have hz' := (mem_powers.mp hz).1
  have ae : AE (push D K (Boundary.martin D) p) fun i =>
      pair (ev L i) (ev F z) ∈ R ↔ pair x (ev F z) ∈ R := by
    apply (push_event m v k y all (p := fun i =>
      pair (ev L i) (ev F z) ∈ R ↔ pair x (ev F z) ∈ R) (by model)).mpr
    exact (martin_fine m v hz).mono v fun _ w q' => (access _ w).2.2.2 _ q'
  exact (ok.and meas ae).mono meas fun _ _ s =>
    (e _ s.1.1 _ j).symm.trans (s.2.trans (e _ b _ j))

end
end VerificationMaster.Goldberg
