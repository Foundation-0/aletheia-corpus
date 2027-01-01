import Continuum.LowAssignments
namespace CanonicalContinuum.Low
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q l m₁ b₁ p₁ : Z}

open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
variable {g ε₀ a b c p : Z} {ε τ : UniversalDet.Ord}
local notation "E₀" => ε.toZFSet
local notation "P₀" => conditions M Γ E₀
local notation "R₀" => reverse P₀
variable (w : Ready M γ ε)

open UniversalDet.Foundations UniversalDet.Successor UniversalDet.Search.Code.Small
open UniversalDet.Comparison.Hull UniversalDet.Foundations.Construct
variable {n : ℕ} {w₀ Z₀ : Z}

/-- Foundation on the proof index as in Foundations.TableRead.read, using
the natural-arity restriction at every recursive call. -/
theorem read_finite (m : ModelsZF M) (hx : X ∈ M) (ha : A ∈ M)
    (h : ProofTable M omegaZ X F (natZ n) A) : ∃ φ : Form (Fin n), Truth M X F φ Fin.val n A := by
  obtain ⟨H,_,g,i,hi,e⟩ := h
  induction i using ZFSet.inductionOn generalizing n A with
  | _ i ih =>
    have prev : ∀ {k : ℕ} {B : Z}, B ∈ M → Prev H i (natZ k) B →
        ∃ φ : Form (Fin k), Truth M X F φ Fin.val k B := by
      rintro k B hb ⟨j,hj,d⟩
      exact ih j hj hb (m.trans _ hi hj) d
    rcases g i hi _ (natZ_in_omega n) _ ha e with a|⟨_,hb,b,t⟩|⟨_,hb,_,hc,b,c,t⟩|⟨_,_,l,_,hb,b,t⟩
    · rcases a with ⟨j,hj,k,hk,t⟩|⟨j,hj,t⟩
      · obtain ⟨u,hu,rfl⟩ := natZ_cases hj
        obtain ⟨v,hv,rfl⟩ := natZ_cases hk
        let x : Fin n := ⟨u,hu⟩
        let y : Fin n := ⟨v,hv⟩
        rcases t with t|t
        · exact ⟨.eq x y,meaning m ha t fun _ _ l _ z => atom_iff l z x y Eq⟩
        exact ⟨.mem x y,meaning m ha t fun _ _ l _ z => atom_iff l z x y (· ∈ ·)⟩
      obtain ⟨u,hu,rfl⟩ := natZ_cases hj
      exact ⟨_,tag_truth (f := Fin.val) m ha (⟨u,hu⟩ : Fin n) t⟩
    · obtain ⟨_,r⟩ := prev hb b
      exact ⟨_,negation m ha r t⟩
    · obtain ⟨_,r⟩ := prev hb b
      obtain ⟨_,s⟩ := prev hc c
      exact ⟨_,conjunction m ha r s t⟩
    obtain rfl := (succ_iff n _).mp l
    obtain ⟨_,r⟩ := prev hb b
    exact ⟨_,binder m hx ha hb (last_truth r) t⟩


def FiniteTest (M w X F B : Z) :=
  (∀ x ∈ B, x ∈ X) ∧ ∃ n ∈ w, ∃ k ∈ w, Succ n k ∧ ∃ A ∈ M, ProofTable M w X F k A ∧
    ∃ p ∈ M, IsFunc n X p ∧ ∀ x ∈ X, x ∈ B ↔ Extract A p n x

theorem finite_code (w x f b : ι) :
    Expressible (fun M v => FiniteTest M (v w) (v x) (v f) (v b)) := by
  unfold FiniteTest
  apply Expressible.conj
  · firstOrder
  iterate 2 apply Expressible.bounded
  apply Expressible.conj
  · unfold Succ
    firstOrder
  apply Expressible.bound
  apply Expressible.conj (proof_code _ _ _ _ _)
  unfold Extract
  firstOrder


theorem from_derivation (m : ModelsZF M) (t : Derived M X F k A) :
    ProofTable M omegaZ X F k A := by
  obtain ⟨L,l,p,i,j,h⟩ := t
  exact ⟨L,l,fun x z n a => p x z n (m.trans _ m.omega_mem a),i,j,h⟩

theorem finite_iff (m : ModelsZF M) (hx : X ∈ M) (hf : F ∈ M) :
    FiniteTest M omegaZ X F B ↔ Definable X F B := by
  constructor
  · rintro ⟨s,i,hi,_,_,l,A,ha,d,p,hp,u,r⟩
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    obtain rfl := (succ_iff n _).mp l
    obtain ⟨φ,t⟩ := read_finite m hx ha d
    have a : ∀ i : Fin n, ∃ x ∈ X, pair (natZ i.val) x ∈ p :=
      fun i => (isFunc_iff.mp u).2.2 _ (natZ_lt.mpr i.isLt)
    choose v hv k using a
    exact ⟨fun {_} => s _,n,_,v,hv,fun x h =>
      (r x h).trans (extract_iff m hx ha hp u k (last_truth t) x h)⟩
  rintro ⟨s,n,φ,v,hv,r⟩
  obtain ⟨A,ha,d,t⟩ := build m hx hf φ (fun i => Option.elim i n Fin.val) (n+1)
    (by rintro (_|i); exact Nat.lt_succ_self _; exact Nat.lt_succ_of_lt i.isLt)
  have c : Simulation.Complete M X := Simulation.complete m m.trans (fun _ h => h) hx
    (m.power _ (m.product m.omega_mem hx)) (fun _ h => h)
  obtain ⟨p,hp,u,k⟩ := Simulation.realize c v hv
  exact ⟨fun _ h => s h,_,natZ_in_omega n,_,natZ_in_omega (n+1),(succ_iff n _).mpr rfl,
    _,ha,from_derivation m d,_,hp,u,fun x h => (r x h).trans (extract_iff m hx ha hp u k t x h).symm⟩


theorem Assignments.eval (a : Assignments M N X) (t : FiniteTest M omegaZ X F B) :
    FiniteTest N omegaZ X F B := by
  obtain ⟨h,i,k,j,l,u,A,p,f,z,w,s,t⟩ := t
  exact ⟨h,i,k,j,l,u,A,a.sub p,a.up f,z,a.sub w,s,t⟩

end
end CanonicalContinuum.Low
