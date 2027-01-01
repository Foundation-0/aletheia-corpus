import Goldberg.FiniteLabels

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

def addressFor (τ : Form (Option (Fin n))) (mask : Fin n → Bool)
    (U w o X K P z i x : Z) :=
  ∃ T ∈ K, ∃ j ∈ K, ∃ k ∈ K, cellAt U P j k i ∧
    ∃ v, InModel U v ∧ pinnedArgs mask U z v ∧
      indexedBy U K P T mask v j ∧ inscribed τ U w o X T x v

theorem addressFor_code (τ : Form (Option (Fin n))) (mask : Fin n → Bool)
    (w o x k p z i a : α) :
    Expressible (fun U v => addressFor τ mask U (v w) (v o) (v x) (v k) (v p) (v z) (v i) (v a)) := by
  unfold addressFor
  iterate 3 apply Expressible.bounded
  apply Expressible.conj
  · unfold cellAt
    firstOrder
  apply open_tuple
  intro β f j
  exact (pinnedArgs_code _ _ j).conj
    ((indexedBy_code _ _ _ _ _ j).conj (inscribed_code _ _ _ _ _ _ j))

theorem Grid.at_most_one (q : Grid D K P) (b : InModel (Cantor D) uₙ)
    (e : addressFor τ mask D omegaZ ∅ (Cantor D) K P (stack D uₙ) i x)
    (f : addressFor τ mask D omegaZ ∅ (Cantor D) K P (stack D uₙ) i y) :
    x = y := by
  obtain ⟨_,a,_,_,_,_,c,v,h,l,r,s⟩ := e
  obtain ⟨_,_,_,_,_,_,d,v',h',l',r',s'⟩ := f
  obtain ⟨rfl,_⟩ := q.decode c d
  obtain ⟨rfl,g⟩ := q.uniqueLabel r r'
  have m := q.zf
  have p := window_self m
  have t := cantor_mem m
  have z : v = v' := by
    funext j
    by_cases k : mask j = true
    · have o := l j
      have u := l' j
      rw [ite_eq_left k] at o u
      exact ((p.fetch_args t b (h j) j).mp o).trans ((p.fetch_args t b (h' j) j).mp u).symm
    exact g _ k
  subst v'
  have t' := p.inscribed_iff (timeline_zf m t) (m.trans _ q.bound a) (q.ord.mem a)
    (τ := τ) (vₙ := v) (x := x)
  exact (t'.mp s).identical
    ((p.inscribed_iff (timeline_zf m t) (m.trans _ q.bound a) (q.ord.mem a)).mp s')

theorem Grid.locate (q : Grid D K P) (b : InModel (Cantor D) uₙ)
    (r : left x ∈ K) (e : earlyName τ mask uₙ D K x) :
    ∃ i ∈ K, left x ∈ i ∧ addressFor τ mask D omegaZ ∅ (Cantor D) K P (stack D uₙ) i x := by
  obtain ⟨_,a,v,h,l,y⟩ := e
  obtain ⟨_,j,c⟩ := q.encodes a l
  obtain ⟨_,i,t,_,k,f⟩ := q.high j r
  have m := q.zf
  exact ⟨_,i,t,_,a,_,j,_,k,f,_,h,l.pinned m q.ord b h,c,
    ((window_self m).inscribed_iff (timeline_zf m (cantor_mem m))
      (m.trans _ q.bound a) (q.ord.mem a)).mpr y⟩

end
end VerificationMaster.Goldberg
