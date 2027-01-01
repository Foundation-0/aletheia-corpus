import Continuum.Broader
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

variable {φ : Form (Fin 2)}

theorem Minor.approx (m : Minor M V κ) : Approximated M V κ := by
  obtain ⟨s,_,_,_,o,g,rfl,t⟩ := m
  exact approximated s o g t

theorem crosses (b : Base M P R) (g : Generic M P R G)
    (l : Omega.Big V₁ κ) (q : Short M κ P) (r : Minor N V₁ κ)
    (u : Full D M) (k : K ∈ D) (w : K ∈ N)
    (h : H ∈ D) (s' : H ⊆ K) (k' : η.toZFSet ∈ D) (i' : κ ≤ η)
    (t' : ∀ A ∈ D, Short D η A → ∃ Y ∈ N, Y ⊆ K ∧ Agrees H A Y) : H ∈ N := by
  have z := r.ground
  have c := cover b g (Successor.old_ordinal b l.card.1) l.uncountable q
  refine r.approx _ (b.ground g (u.sub h)) (fun _ i => r.1.1.trans _ w (s' i)) ?_
  intro A a' y
  obtain ⟨B,e,o,f',j⟩ := c K (u.sub k) (A ∩ K) (z.sub (r.1.1.intersection a' w))
    (fun _ i => (mem_inter.mp i).2) (small_up z.sub (narrow r.1.1 a' w y))
  have d := u.closed k e f'
  obtain ⟨α,a,F,v,p⟩ := j
  have hα := low u.base k' (a.trans_le i')
  have size : Short D η B := ⟨α,a.trans_le i',F,u.graph hα d v p.1,p⟩
  obtain ⟨Y,y',ys,ag⟩ := t' _ d size
  have eq : H ∩ A = Y ∩ A := by
    ext x
    rw [mem_inter,mem_inter]
    exact ⟨fun i => ⟨(ag _ (o (mem_inter.mpr ⟨i.2,s' i.1⟩))).mp i.1,i.2⟩,
      fun i => ⟨(ag _ (o (mem_inter.mpr ⟨i.2,ys i.1⟩))).mpr i.1,i.2⟩⟩
  rw [eq]
  exact r.1.1.intersection y' a'

local notation "Δ" => η.toZFSet
local notation "D₁" => Thin D Δ A A

theorem acquires (m : ModelsZFC M) (b : Base M P R) (g : Generic M P R G)
    (l : Omega.Big V₁ κ) (q : Short M κ P) (r : Minor N V₁ κ)
    (u : Full D M) (a' : A ∈ D) (w : A ∈ N) (n : A.Nonempty)
    (k : Δ ∈ D) (i' : κ ≤ η) (j : P ∈ D) (z : R ∈ D)
    (o : t ∈ G) (h : T ∈ D) (low' : ∀ p ∈ G, pack P R t T p ∈ J)
    (read : ∀ X ∈ D₁, Holds (extension D G) φ ![val G T,X] ↔ X ∈ N)
    (mem : H ∈ D₁) (ask : Queries (Possible φ) D J D₁ Δ H) : H ∈ N := by
  obtain ⟨b',g'⟩ := Preserve.restrict b g u.base u.sub j z
  have v := b.zfc g m.2
  have left : Minor M V₁ κ := ⟨m,P,R,G,b,g,rfl,q⟩
  have d := thin_mem u.base k a' a'
  have e := u.thin k a' a'
  have co (X) (s : X ∈ D₁) : ∃ Y ∈ D₁, Holds (extension D G) φ ![val G T,Y] ∧ X ⊆ Y := by
    obtain ⟨Y,y,f',p⟩ := broader v l left r (u.sub a') (u.sub a') w w n (u.sub k) i' (e ▸ s)
    have y' : Y ∈ D₁ := e.symm ▸ y
    exact ⟨Y,y',(read _ y').mpr p,f'⟩
  obtain ⟨s',x⟩ := in_space.mp (mem_sep.mp mem).1
  apply crosses b g l q r u (u.base.product a' a') (r.1.1.product w w) x s' k i'
  intro B i a
  obtain ⟨Y,y,p,c⟩ := realize b' g' o h d x low' co ask i (small_iff.mpr a)
  exact ⟨Y,(read _ y).mp p,(in_space.mp (mem_sep.mp y).1).1,c⟩
end
end CanonicalContinuum.Width
