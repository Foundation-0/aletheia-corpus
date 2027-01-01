import Continuum.LocalGround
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
def Verdict (φ : Form (Fin 2)) (M P R t T q X : Z) :=
  ∃ z ∈ M, Trace Collects M t X z ∧ forces M P R q φ ![T,z]

theorem verdict_code (φ : Form (Fin 2)) (p r t a q x : ι) :
    Expressible (fun W v => Verdict φ W (v p) (v r) (v t) (v a) (v q) (v x)) := by
  unfold Verdict
  apply Expressible.bound
  apply Expressible.conj (trace_code collects_code _ _ _)
  have h := forces_code φ (some p) (some r) (some q) ![some a,none]
  have eq (v : Env (Option ι)) : v ∘ ![some a,none] = ![v (some a),v none] := by
    funext i; fin_cases i <;> rfl
  simp only [eq] at h
  exact h

theorem verdict_iff (m : ModelsZF M) (ht : t ∈ M) (hx : X ∈ M) :
    Verdict φ M P R t T q X ↔ forces M P R q φ ![T,check t X] := by
  constructor
  · rintro ⟨z,h,k,r⟩
    rwa [(check_iff m ht hx h).mp k] at r
  have h := check_mem m ht hx
  exact fun w => ⟨_,h,(check_iff m ht hx h).mpr rfl,w⟩

def pack (P R t T q : Z) := pair (pair P R) (pair (pair t T) q)

def Possible (φ : Form (Fin 2)) (M p X : Z) :=
  ∃ P ∈ M, ∃ R ∈ M, ∃ t ∈ M, ∃ T ∈ M, ∃ q ∈ M, ∃ a ∈ M, ∃ b ∈ M, ∃ c ∈ M,
    a = pair P R ∧ b = pair t T ∧ c = pair b q ∧ p = pair a c ∧
    ∃ r ∈ P, pair r q ∈ R ∧ Verdict φ M P R t T r X

theorem possible_code (φ : Form (Fin 2)) : Readable (Possible φ) := by
  intro ι i j
  unfold Possible
  iterate 8 apply Expressible.bound
  iterate 4
    apply Expressible.conj
    · firstOrder
  apply Expressible.bounded
  apply Expressible.conj
  · firstOrder
  apply verdict_code

theorem possible_iff (b : Base M P R) (u : t ∈ M) (h : T ∈ M) (w : q ∈ P) :
    Possible φ M (pack P R t T q) X ↔ ∃ r ∈ P, relates R r q ∧ Verdict φ M P R t T r X := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl,rfl,e,j⟩
    obtain ⟨a,c⟩ := pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp a
    obtain ⟨i,rfl⟩ := pair_inj.mp c
    obtain ⟨rfl,rfl⟩ := pair_inj.mp i
    exact j
  have m := b.model
  have a := b.order.conditions
  have l := b.order.order
  exact fun j => ⟨P,a,R,l,t,u,T,h,q,b.point w,_,m.ordered a l,_,m.ordered u h,
    _,m.ordered (m.ordered u h) (b.point w),rfl,rfl,rfl,rfl,j⟩

theorem possible_of_holds (b : Base M P R) (g : Generic M P R G)
    (u : t ∈ G) (h : T ∈ M) (w : q ∈ G) (x' : X ∈ M)
    (r : Holds V₁ φ ![val G T,X]) :
    Possible φ M (pack P R t T q) X := by
  have m := b.model
  have y := b.point (g.cond _ u)
  have i : InModel M ![T,check t X] := by
    intro j; fin_cases j; exact h; exact check_mem m y x'
  have e : val G ∘ ![T,check t X] = ![val G T,X] := by
    funext j; fin_cases j; rfl; exact val_check u _
  obtain ⟨p,k,c⟩ := (b.truth g φ _ i).mp (e.symm ▸ r)
  obtain ⟨s,l,d,a⟩ := g.directed _ w _ k
  exact (possible_iff b y h (g.cond _ w)).mpr
    ⟨s,g.cond _ l,d,(verdict_iff m y x').mpr (b.monotone a c)⟩
end
end CanonicalContinuum.Width
