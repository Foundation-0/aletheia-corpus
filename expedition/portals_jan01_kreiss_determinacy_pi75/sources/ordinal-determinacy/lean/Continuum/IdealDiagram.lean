import Continuum.IdealStep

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

def Triple (S p M I a : Z) := ∃ t ∈ S, p = pair M t ∧ t = pair I a

def Point (S Y i M I a : Z) :=
  ∃ p ∈ S, pair i p ∈ Y ∧ Triple S p M I a

theorem triple_unique (h : Triple S p M I a) (l : Triple U p N J b) :
    M = N ∧ I = J ∧ a = b := by
  obtain ⟨t,_,rfl,rfl⟩ := h
  obtain ⟨u,_,r,rfl⟩ := l
  have k := pair_inj.mp r
  exact ⟨k.1,pair_inj.mp k.2⟩

theorem point_unique (y : IsFunc D S Y) (h : Point S Y i M I a) (l : Point S Y i N J b) :
    M = N ∧ I = J ∧ a = b := by
  obtain ⟨p,_,u,v⟩ := h
  obtain ⟨q,_,w,z⟩ := l
  obtain rfl := isFunc_unique y u w
  exact triple_unique v z

def Tr (M : Z) := ∀ x ∈ M, ∀ y ∈ x, y ∈ M

def Stage (M I a : Z) := Tr M ∧ Sub I M ∧ a ∈ M

def Objects (S D Y : Z) :=
  IsFunc D S Y ∧ ∀ i ∈ D, ∃ M ∈ S, ∃ I ∈ S, ∃ a ∈ S, Point S Y i M I a ∧ Stage M I a

def Le (i j : Z) := i ∈ j ∨ i = j

def After (i j : Z) := i ∈ j ∧ ∀ x ∈ j, x ∈ i ∨ x = i

def Arc (S E i j f : Z) := ∃ u ∈ S, pair i u ∈ E ∧ pair j f ∈ u

def Arrows (S D E : Z) := ∀ i ∈ D, ∀ j ∈ D, Le i j →
  ∃ f ∈ S, Arc S E i j f ∧ ∀ g ∈ S, Arc S E i j g → g = f

def Embeds (M I a N J b f : Z) :=
  IsFunc M N f ∧ pair a b ∈ f ∧
    ∀ x ∈ M, ∀ y ∈ N, pair x y ∈ f →
      (x ∈ I ↔ y ∈ J) ∧ ∀ z ∈ M, ∀ w ∈ N, pair z w ∈ f →
        (x = z ↔ y = w) ∧ (x ∈ z ↔ y ∈ w)

def Composes (S f g h : Z) := ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
  pair x y ∈ f → pair y z ∈ g → pair x z ∈ h

def Coherent (S D E : Z) :=
  ∀ i ∈ D, ∀ j ∈ D, ∀ k ∈ D, Le i j → Le j k →
    ∀ f ∈ S, ∀ g ∈ S, ∀ h ∈ S,
      Arc S E i j f → Arc S E j k g → Arc S E i k h → Composes S f g h

theorem objects_code (s d y : ι) :
    Expressible (fun _ v => Objects (v s) (v d) (v y)) := by firstOrder

theorem arrows_code (s d e : ι) :
    Expressible (fun _ v => Arrows (v s) (v d) (v e)) := by firstOrder

theorem coherent_code (s d e : ι) :
    Expressible (fun _ v => Coherent (v s) (v d) (v e)) := by firstOrder

theorem embeds_code (m i a n j b f : ι) :
    Expressible (fun _ v => Embeds (v m) (v i) (v a) (v n) (v j) (v b) (v f)) := by firstOrder

end
end CanonicalContinuum.Star.Iterate
