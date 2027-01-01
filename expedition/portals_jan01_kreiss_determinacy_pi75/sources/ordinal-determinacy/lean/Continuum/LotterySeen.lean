import Continuum.LotteryTest
namespace CanonicalContinuum.Parameters
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Long
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Ω₀" => Ordinal.omega0
open CanonicalContinuum.Validation
variable {u' t' P' R' L' : Z}
local notation "O₀" => lot L
local notation "R₁" => prior L
variable {d : Bool} {J₀ : Z} {v : Env (Fin n)}
local notation "F₁" => prod (insert s (∅ : Z)) G
variable {w : Z}
def Seen (d : Bool) (N L x i y : Z) :=
  x ∈ N ∧ i ∈ N ∧ y ∈ N ∧ Test d N L x i y

theorem seen_pred (c : Core M N) (h : Class M IsOrdinal N) (k : L ∈ N) (a : OD M L)
    (d : Bool) (x i y : ι) :
    Pred M IsOrdinal (fun v => Seen d N L (v x) (v i) (v y)) := by
  obtain ⟨φ,r⟩ := test_code d (0 : Fin 4) 1 2 3
  let f : Fin 4 → Option ι := ![none,some x,some i,some y]
  have q := ((relativize c.inside h φ).relabel f).fix (od_iff.mp a)
  apply ((Pred.inClass h x).conj ((Pred.inClass h i).conj ((Pred.inClass h y).conj q))).change
  intro v _
  unfold Seen
  apply and_congr_right
  intro b
  apply and_congr_right
  intro e
  apply and_congr_right
  intro j
  exact r N c.inner.trans _ _ (by intro l; fin_cases l; exact k; exact b; exact e; exact j)

theorem seen_mono (n₀ : ModelsZF N) (l : L ∈ N) (z₀ : L.IsTransitive)
    (h : relates R₁ w x) (a : Seen d N L x i y) : Seen d N L w i y := by
  obtain ⟨_,b,g,s,j,q,_,rfl,P,_,R,_,t,_,u,_,r,_,a,k,e,f⟩ := a
  obtain ⟨p,hp,rfl,v⟩ := r.left h
  have m := r.base n₀ l
  exact ⟨n₀.ordered (n₀.trans _ l j) (m.point hp),b,g,_,j,_,z₀ _ r.1 hp,rfl,
    _,r.1,_,r.2.1,_,r.2.2.1,_,r.2.2.2.1,r,hp,_,k,e,asked_mono m v f⟩

theorem seen_iff (n₀ : ModelsZF N) (l : L ∈ N) (z₀ : L.IsTransitive)
    (j : s ∈ L) (r : Site L s P R t u) (g : Generic N P R G) (k : u ∈ G)
    (b : i ∈ N) (a : y ∈ N) :
    input d i y ∈ val G (term d t y) ↔ ∃ x ∈ F₁, Seen d N L x i y := by
  have m := r.base n₀ l
  have w₁ : input d i y ∈ N := by cases d; exact b; exact n₀.ordered b a
  have w₂ : term d t y ∈ N := by cases d; exact a; exact n₀.trans _ l r.2.2.1
  rw [asked_truth m g k w₁ w₂]
  constructor
  · rintro ⟨q,h,f⟩
    have e := g.cond _ h
    exact ⟨_,fixed_iff.mpr ⟨_,h,rfl⟩,n₀.ordered (n₀.trans _ l j) (m.point e),b,a,
      _,j,_,z₀ _ r.1 e,rfl,_,r.1,_,r.2.1,_,r.2.2.1,_,r.2.2.2.1,r,e,_,w₁,rfl,f⟩
  rintro ⟨x,h,_,_,_,_,_,_,_,e,_,_,_,_,_,_,_,_,o,_,_,_,rfl,f⟩
  obtain ⟨q,c,i⟩ := fixed_iff.mp h
  obtain ⟨rfl,rfl⟩ := pair_inj.mp (i.symm.trans e)
  obtain ⟨rfl,rfl,rfl,rfl⟩ := r.unique o
  exact ⟨_,c,f⟩

end
end CanonicalContinuum.Parameters
