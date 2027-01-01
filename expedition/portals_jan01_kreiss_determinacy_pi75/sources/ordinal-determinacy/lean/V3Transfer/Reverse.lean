import V3Transfer.Forward
namespace V3Transfer
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Limit.Packing
open UniversalDet.Measure UniversalDet.TA UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix
open CanonicalContinuum.Collapse
open UniversalDet.Boundary
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Λ" => κ.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {Z₁ Z₂ Z₃ Z₄ : Z}
open UniversalDet.MitchellChoice.Descent


def recognized (M I P T U V i X : Z) :=
  ∃ A ∈ U, ∃ S ∈ V, ∀ j ∈ S, ∃ Y ∈ powers M I,
    (∀ y ∈ I, (y ∈ Y ↔ y ∈ A ∧ y ∈ j)) ∧
    ∀ p ∈ P, (pair (pair i X) p ∈ T ↔ pair (pair j Y) p ∈ T)

theorem rows (o : Base M P R) (l : Short M κ P) (b : Omega.Big M κ) (v : OrdNormal M Λ V)
    (a : A ∈ powers M Λ) (t : T ∈ M) :
    ∃ S ∈ V, ∀ i ∈ S, ∀ j ∈ S, ∀ p ∈ P,
      (pair (pair i (A ∩ i)) p ∈ T ↔ pair (pair j (A ∩ j)) p ∈ T) := by
  have m := o.model
  have h := b.card.1
  have c := o.order.conditions
  have d := (mem_powers.mp a).1
  let φ := fun (i p : Z) => ∃ X ∈ powers M Λ, (∀ y ∈ Λ, (y ∈ X ↔ y ∈ A ∧ y ∈ i)) ∧ pair (pair i X) p ∈ T
  let Q := filterPairs (prod Λ P) φ
  have q : Q ∈ M := rel_pairs m h c (by unfold Pred₂ φ; zf)
  obtain ⟨S,y,k⟩ := flat_short m b v c l q
  have r (i) (j : i ∈ S) (p) (c : p ∈ P) : pair i p ∈ Q ↔ pair (pair i (A ∩ i)) p ∈ T := by
    have n := (v.toIsMeasure.parts y).2 j
    refine ⟨?_,fun z => pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨n,c⟩,
      _,section_in m h n a,fun _ _ => mem_inter,z⟩⟩
    intro z
    obtain ⟨_,X,d,e,f⟩ := pair_filterPairs.mp z
    have eq : X = A ∩ i := by
      ext s
      exact ⟨fun x => mem_inter.mpr ((e _ ((mem_powers.mp d).2 x)).mp x),
        fun x => (e _ ((mem_powers.mp a).2 (mem_inter.mp x).1)).mpr (mem_inter.mp x)⟩
    exact eq ▸ f
  exact ⟨_,y,fun i j k' l' p c => (r i j p c).symm.trans ((k i j k' l' p c).trans (r k' l' p c))⟩

def reads (G T i A : Z) := ∃ p ∈ G, pair (pair i (A ∩ i)) p ∈ T

theorem decision (o : Base M P R) (g : Generic M P R G) (l : Short M κ P)
    (b : Omega.Big M κ) (v : OrdNormal M Λ V)
    (a : A ∈ powers M Λ) (t : T ∈ M)
    (f : F ∈ extension M G) (e : ∀ i ∈ Λ, pair i (A ∩ i) ∈ F ↔ reads G T i A) :
    ∃ S ∈ V, ∀ i ∈ S, (reads G T i A ↔ trial Λ F A ∈ plus (extension M G) Λ V) := by
  obtain ⟨S,s,r⟩ := rows o l b v a t
  have sub := (v.toIsMeasure.parts s).2
  refine ⟨_,s,?_⟩
  intro i h
  have y (j) (q : j ∈ S) : reads G T i A ↔ reads G T j A :=
    exists_congr fun _ => and_congr_right fun w => r _ h _ q _ (g.cond _ w)
  refine ⟨?_,?_⟩
  · intro u
    exact mem_sep.mpr ⟨trial_in (o.zf g) (o.ground g b.card.1) f (upwards (o.ground g) a),_,s,
      fun _ d => mem_sep.mpr ⟨sub d,(e _ (sub d)).mpr ((y _ d).mp u)⟩⟩
  intro z
  obtain ⟨_,D,d,a'⟩ := mem_sep.mp z
  obtain ⟨j,q,c⟩ := two v s d
  exact (y _ q).mpr ((e _ (sub q)).mp (mem_sep.mp (a' c)).2)

theorem order_down (o : Base M P R) (g : Generic M P R G) (l : Short M κ P)
    (b : Omega.Big M κ) (u : OrdNormal M Λ U) (v : OrdNormal M Λ V)
    (u' : OrdNormal (extension M G) Λ (plus (extension M G) Λ U))
    (v' : OrdNormal (extension M G) Λ (plus (extension M G) Λ V))
    (x : Mitchell (extension M G) Λ (plus (extension M G) Λ U) (plus (extension M G) Λ V)) :
    Mitchell M Λ U V := by
  have m := o.model
  have s := o.ground g
  have h := b.card.1
  have ord := isOrdinal_toZFSet κ
  obtain ⟨F,d,r⟩ := (order_test (o.zf g) (s h) ord u' v').mp x
  have f := (mem_powers.mp d).1
  have e : powers M Λ ∈ M := m.power _ h
  have c := m.product h e
  obtain ⟨T,t,_,q⟩ := (nice_iff o g c (show F ∩ prod Λ (powers M Λ) ⊆ prod Λ (powers M Λ)
    from fun _ k => (mem_inter.mp k).2)).mp (inter_in (o.zf g) f (s c))
  have t₀ := (mem_inter.mp t).2
  have a₀ := o.order.conditions
  have a₁ := u.internal
  have a₂ := v.internal
  let E := filterPairs (prod Λ (powers M Λ)) (recognized M Λ P T U V)
  have y : E ∈ M := rel_pairs m h e (by unfold Pred₂ recognized; zf)
  have z (A) (a : A ∈ powers M Λ) : ∃ S ∈ V, ∀ i ∈ S, (reads G T i A ↔ A ∈ U) := by
    obtain ⟨S,k,w⟩ := decision o g l b v a t₀ f (by
      intro i j
      have w := pair_mem_prod.mpr ⟨j,section_in m h j a⟩
      have k : pair i (A ∩ i) ∈ F ↔ pair i (A ∩ i) ∈ F ∩ prod Λ (powers M Λ) := by
        rw [mem_inter,and_iff_left w]
      rw [k,q,readBits,mem_sep,and_iff_right w]
      rfl)
    refine ⟨_,k,fun i j => (w i j).trans (((r _ (upwards s a)).symm).trans ?_)⟩
    exact ⟨fun y => by
      obtain ⟨_,_,p,d⟩ := mem_sep.mp y
      exact u.upward _ p _ a d,fun q => inside s u q⟩
  refine (order_test m h ord u v).mpr ⟨_,mem_powers.mpr ⟨y,fun _ k => (mem_sep.mp k).1⟩,?_⟩
  intro A a
  constructor
  · intro d
    obtain ⟨S,k,w⟩ := rows o l b v a t₀
    have sub := (v.toIsMeasure.parts k).2
    refine extend_set m h v a k ?_ y
    intro i j
    refine pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨sub j,section_in m h (sub j) a⟩,_,d,_,k,?_⟩
    exact fun _ n => ⟨_,section_in m h (sub n) a,fun _ _ => mem_inter,w i j _ n⟩
  intro d
  obtain ⟨S,k,w⟩ := z _ a
  obtain ⟨i,j,n⟩ := two v k d
  obtain ⟨_,B,p,D,t',r⟩ := pair_filterPairs.mp (mem_sep.mp n).2
  have bb := u.onAlgebra p
  obtain ⟨S',k',w'⟩ := z _ bb
  obtain ⟨i',j',n'⟩ := two v k' t'
  obtain ⟨X,x,m',c'⟩ := r i' n'
  have eq : X = B ∩ i' := by
    ext y
    exact ⟨fun u => mem_inter.mpr ((m' _ ((mem_powers.mp x).2 u)).mp u),
      fun u => (m' _ ((mem_powers.mp bb).2 (mem_inter.mp u).1)).mpr (mem_inter.mp u)⟩
  rw [eq] at c'
  obtain ⟨q,a',r'⟩ := (w' i' j').mpr p
  exact (w i j).mp ⟨_,a',(c' q (g.cond _ a')).mpr r'⟩

theorem order_plus (m : ModelsZFC M) (o : Base M P R) (g : Generic M P R G) (l : Short M κ P)
    (b : Omega.Big M κ) (u : OrdNormal M Λ U) (v : OrdNormal M Λ V) :
    Mitchell M Λ U V ↔ Mitchell (extension M G) Λ (plus (extension M G) Λ U)
      (plus (extension M G) Λ V) :=
  let u' := normal_plus m o g l b u
  let v' := normal_plus m o g l b v
  ⟨order_up m (o.zf g) (o.ground g) b.card.1 (isOrdinal_toZFSet κ) u v u' v',
    order_down o g l b u v u' v'⟩

end
end V3Transfer
