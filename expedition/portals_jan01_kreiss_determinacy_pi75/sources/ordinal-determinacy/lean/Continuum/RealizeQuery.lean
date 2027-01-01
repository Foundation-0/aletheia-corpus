import Continuum.PossibleGround
namespace CanonicalContinuum.Width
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
open CanonicalContinuum.Intermediate CanonicalContinuum.Gap
variable {Φ : Query}

variable {φ : Form (Fin 2)} {ι : Type}

def Agrees (H A Y : Z) := ∀ x ∈ A, x ∈ H ↔ x ∈ Y

def voters (φ : Form (Fin 2)) (M P R t T D A H : Z) := P.sep fun r =>
  ∃ Y ∈ D, Agrees H A Y ∧ Verdict φ M P R t T r Y

theorem voters_mem (φ : Form (Fin 2)) (b : Base M P R)
    (u : t ∈ M) (h : T ∈ M) (d : D ∈ M) (w : A ∈ M) (j : H ∈ M) :
    voters φ M P R t T D A H ∈ M := by
  have e : Expressible (fun M (v : Option (Fin 7) → Z) =>
    ∃ Y ∈ v (some 4), Agrees (v (some 6)) (v (some 5)) Y ∧
      Verdict φ M (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3)) (v none) Y) := by
    apply Expressible.bounded
    apply Expressible.conj
    · unfold Agrees; firstOrder
    apply verdict_code
  have a := b.order.conditions
  exact e.sep b.model a ![P,R,t,T,D,A,H] (by
    intro i; fin_cases i; exact a; exact b.order.order; exact u; exact h; exact d; exact w; exact j)

theorem realize (b : Base M P R) (g : Generic M P R G)
    (u : t ∈ G) (h : T ∈ M) (d : D ∈ M) (j : H ∈ M)
    (l : ∀ q ∈ G, pack P R t T q ∈ J)
    (co : ∀ X ∈ D, ∃ Y ∈ D, Holds V₁ φ ![val G T,Y] ∧ X ⊆ Y)
    (ask : Queries (Possible φ) M J D I H)
    (w : A ∈ M) (s' : Gap.Small M I A) :
    ∃ Y ∈ D, Holds V₁ φ ![val G T,Y] ∧ Agrees H A Y := by
  have y := b.point (g.cond _ u)
  have a := voters_mem φ b y h d w j
  have dense (q) (q' : q ∈ G) : ∃ r ∈ voters φ M P R t T D A H, relates R r q := by
    have answer' (X) (x' : X ∈ D) :
        ∃ Y ∈ D, Possible φ M (pack P R t T q) Y ∧ ∀ x ∈ X, x ∈ Y := by
      obtain ⟨Y,r,f',z⟩ := co X x'
      exact ⟨Y,r,possible_of_holds b g u h q' (b.model.trans _ d r) f',z⟩
    obtain ⟨Y,k,p,c⟩ := ask _ (l _ q') answer' A w s'
    obtain ⟨r,i,e,o⟩ := (possible_iff b y h (g.cond _ q')).mp p
    exact ⟨r,mem_sep.mpr ⟨i,Y,k,c,o⟩,e⟩
  obtain ⟨q,q',r⟩ := b.meet g a dense
  obtain ⟨_,Y,k,c,o⟩ := mem_sep.mp r
  have e := b.model.trans _ d k
  have i : InModel M ![T,check t Y] := by
    intro m; fin_cases m; exact h; exact check_mem b.model y e
  have x : val G ∘ ![T,check t Y] = ![val G T,Y] := by
    funext m; fin_cases m; rfl; exact val_check u _
  exact ⟨Y,k,x ▸ b.sound g q' φ _ i ((verdict_iff b.model y e).mp o),c⟩
end
end CanonicalContinuum.Width
