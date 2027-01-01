import V3Transfer.Reverse
namespace V3Transfer
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Limit.Packing
open UniversalDet.Measure UniversalDet.TA UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix
open CanonicalContinuum.Collapse
open UniversalDet.Boundary
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Λ" => κ.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {Z₁ Z₂ Z₃ Z₄ : Z}
open UniversalDet.MitchellChoice.Descent

/-- Local facts to be proved both by closure and by smallness. -/
structure Transport (M V I : Z) : Prop where
  src : ModelsZFC M
  tgt : ModelsZFC V
  sub : M ⊆ V
  mem : I ∈ M
  ord : I.IsOrdinal
  up : ∀ {U}, OrdNormal M I U → OrdNormal V I (plus V I U)
  down : ∀ {H}, OrdNormal V I H → OrdNormal M I (restrictTo M I H) ∧ plus V I (restrictTo M I H) = H
  test : ∀ {U H}, OrdNormal M I U → OrdNormal M I H →
    (Mitchell M I U H ↔ Mitchell V I (plus V I U) (plus V I H))

theorem small_transport (m : ModelsZFC M) (o : Base M P R) (g : Generic M P R G)
    (l : Short M κ P) (b : Omega.Big M κ) : Transport M (extension M G) Λ :=
  ⟨m,o.zfc g m.2,o.ground g,b.card.1,isOrdinal_toZFSet _,normal_plus m o g l b,
    normal_old m o g l b,fun u v => order_plus m o g l b u v⟩

namespace Transport
variable (t : Transport M V I)
include t

theorem trace (u : OrdNormal M I U) (s : A ⊆ powers M I) :
    plus V I U ∩ A = U ∩ A := by
  ext X
  rw [mem_inter,mem_inter]
  refine ⟨?_,fun ⟨p,q⟩ => ⟨inside t.sub u p,q⟩⟩
  rintro ⟨p,q⟩
  obtain ⟨_,_,r,e⟩ := mem_sep.mp p
  exact ⟨u.upward _ r _ (s q) e,q⟩

theorem inj (u : OrdNormal M I U) (v : OrdNormal M I H)
    (e : plus V I U = plus V I H) : U = H :=
  (restrict_plus t.sub u).symm.trans ((congrArg (restrictTo M I) e).trans (restrict_plus t.sub v))

theorem onto (w : OrdNormal V I H) : ∃ U, OrdNormal M I U ∧ plus V I U = H :=
  ⟨_,t.down w⟩

theorem rank_up (u : OrdNormal M I U) (r : AtRank M I U a) : AtRank V I (plus V I U) a := by
  induction a using ZFSet.inductionOn generalizing U with
  | h a ih =>
    have m := t.src
    have v := t.tgt
    have k := t.mem
    have k' := t.sub k
    obtain ⟨b,_,_,z⟩ := existence v k' t.ord (t.up u)
    suffices eq : a = b by rw [eq]; exact z
    ext x
    rw [recursion m.1 k t.ord u r,recursion v.1 k' t.ord (t.up u) z]
    constructor
    · rintro ⟨H,p,y,d,e,l⟩
      exact ⟨_,t.up p,(t.test p u).mp y,_,ih _ (increase m.1 k t.ord p u e r y) p e,l⟩
    rintro ⟨H,p,y,d,e,l⟩
    obtain ⟨C,c,rfl⟩ := t.onto p
    have q := (t.test c u).mpr y
    obtain ⟨j,_,_,w⟩ := existence m k t.ord c
    have r' := ih _ (increase m.1 k t.ord c u w r q) c w
    have eq := MitchellChoice.Descent.unique v.1 k' p e r'
    exact ⟨_,c,q,_,w,eq ▸ l⟩

theorem rank (u : OrdNormal M I U) : AtRank V I (plus V I U) a ↔ AtRank M I U a := by
  refine ⟨?_,fun h => t.rank_up u h⟩
  intro r
  obtain ⟨j,_,_,w⟩ := existence t.src t.mem t.ord u
  have e := MitchellChoice.Descent.unique t.tgt.1 (t.sub t.mem) (t.up u) r (t.rank_up u w)
  exact e.symm ▸ w

theorem twice (_q : Transport V W I) (u : OrdNormal M I U) :
    plus W I U = plus W I (plus V I U) := by
  ext A
  refine ⟨?_,?_⟩
  · intro h
    obtain ⟨k,B,y,c⟩ := mem_sep.mp h
    exact mem_sep.mpr ⟨k,_,inside t.sub u y,c⟩
  intro h
  obtain ⟨k,B,y,c⟩ := mem_sep.mp h
  obtain ⟨_,C,z,e⟩ := mem_sep.mp y
  exact mem_sep.mpr ⟨k,_,z,fun _ p => c (e p)⟩

theorem trans (q : Transport V W I) : Transport M W I := by
  have s : M ⊆ W := fun _ h => q.sub (t.sub h)
  refine ⟨t.src,q.tgt,s,t.mem,t.ord,?_,?_,?_⟩
  · intro U u
    rw [t.twice q u]
    exact q.up (t.up u)
  · intro H h
    obtain ⟨X,x,rfl⟩ := q.onto h
    obtain ⟨Y,y,rfl⟩ := t.onto x
    rw [← t.twice q y,restrict_plus s y]
    exact ⟨y,rfl⟩
  intro U H u h
  rw [t.twice q u,t.twice q h]
  exact (t.test u h).trans (q.test (t.up u) (t.up h))

end Transport

end
end V3Transfer
