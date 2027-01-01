import Continuum.IdealClub

namespace CanonicalContinuum.Star.Iterate
noncomputable section
open UniversalDet ZFSet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Referee CanonicalContinuum.Matrix
local notation "Ord" => UniversalDet.Ord
variable {M N K V B W U T H X Y P Q R G F I J D A x y z p i j : Z}
variable {ρ α β γ δ κ : Ord} {ι : Type}
local notation "Ω₀" => Ordinal.omega0
local notation "Λ" => α.toZFSet
local notation "Κ" => ρ.toZFSet
open UniversalDet.Search.Code
open CanonicalContinuum.Star
variable {E A₀ Z₀ L O L₁ D₁ B₁ k e q f g a b c t u v w h r : Z}
variable {S : Z}

def Correct (W L N J : Z) :=
  ∀ X ∈ N, X ∈ J ↔ (Sub X L ∧ Avoid W L X)

theorem meaningful :
    Correct M Λ N J ↔ ∀ X ∈ N, X ∈ J ↔ X ⊆ Λ ∧ ¬ Reflection.Stationary M α X := by
  unfold Correct
  exact forall_congr' fun _ => forall_congr' fun _ => iff_congr Iff.rfl (and_congr Iff.rfl avoid_iff)

def Ends (W S w p A L : Z) :=
  ∃ D ∈ S, After L D ∧ ∃ Y ∈ S, ∃ E ∈ S, Path S w D Y E ∧
    (∃ o ∈ D, (∀ x ∈ o, ¬ x = x) ∧ pair o p ∈ Y) ∧
    ∃ N ∈ S, ∃ J ∈ S, Point S Y L N J A ∧ L ∈ N ∧ First N w L ∧ Correct W L N J

theorem correct_code (l n j : ι) : Expressible (fun M v =>
    Correct M (v l) (v n) (v j)) := by firstOrder

theorem ends_code (s w p a l : ι) : Expressible (fun M v =>
    Ends M (v s) (v w) (v p) (v a) (v l)) := by
  unfold Ends
  apply Expressible.bounded
  apply Expressible.conj (by firstOrder)
  iterate 2 apply Expressible.bounded
  apply Expressible.conj (path_code _ _ _ _ _)
  firstOrder

theorem ends_trans (k : Ends W S w p A L) : S.IsTransitive := by
  obtain ⟨_,_,_,_,_,_,_,t,_⟩ := k
  exact t.trans

theorem ends_avoid (u : ∀ X, Avoid W L X ↔ Avoid V L X) :
    Ends W S w p A L ↔ Ends V S w p A L := by
  have e : Correct W L = Correct V L := by
    funext N J
    apply propext
    unfold Correct
    exact forall_congr' fun X => forall_congr' fun _ =>
      iff_congr Iff.rfl (and_congr Iff.rfl (u X))
  unfold Ends
  rw [e]

/-- Transitive iteration envelopes of size at most the length. All
stationarity tests are in the exterior, not in the last iterate. -/
def Reaches (M L A p : Z) :=
  ∃ S ∈ M, Lists M L S ∧ Ends M S omegaZ p A L

def Local (H L A p : Z) := ∃ w ∈ H, Seed.Omega w ∧ ∃ S ∈ H, Ends H S w p A L

theorem local_code (l a p : ι) :
    Expressible (fun M v => Local M (v l) (v a) (v p)) := by
  unfold Local
  apply Expressible.bound
  apply Expressible.conj (Seed.omega_code _)
  apply Expressible.bound
  apply ends_code

theorem reaches_iff (m : ModelsZF M) (k : Κ ∈ M) (a : Ω₀ ≤ ρ) :
    Reaches M Κ A p ↔ Local (hereditary M Κ) Κ A p := by
  have e (S) : Ends (hereditary M Κ) S omegaZ p A Κ ↔ Ends M S omegaZ p A Κ :=
    ends_avoid fun _ => avoid_absolute m k a
  constructor
  · rintro ⟨S,s,l,w⟩
    exact ⟨_,subset_mem m k a m.omega_mem (Limit.Packing.sub a),Seed.omega_iff.mpr rfl,S,
      (transitive_iff m k a (ends_trans w)).mpr ⟨s,l⟩,(e S).mpr w⟩
  rintro ⟨w,_,h,S,s,t⟩
  obtain rfl := Seed.omega_iff.mp h
  obtain ⟨g,z⟩ := (transitive_iff m k a (ends_trans t)).mp s
  exact ⟨S,g,z,(e S).mp t⟩

end
end CanonicalContinuum.Star.Iterate
