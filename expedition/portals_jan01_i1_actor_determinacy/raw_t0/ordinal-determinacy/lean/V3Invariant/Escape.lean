import V3Invariant.Compare
import Continuum.Psi
import Foundations.Closed
namespace V3Invariant
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Search.Code.Small UniversalDet.Foundations
open UniversalDet.Foundations.Berkeley UniversalDet.Successor UniversalDet.Search.Code.Collapse
open CanonicalContinuum
noncomputable section
variable {M V X Y D A P R G H K W B C t p a x : Z} {κ δ η α β : UniversalDet.Ord}

open CanonicalContinuum.Referee
def AssertTA (M : Z) :=
  ∃ w ∈ M, Seed.Omega w ∧ ∃ o ∈ w, (∀ y ∈ o, ¬ y = y) ∧
    ∀ X ∈ M, ∀ A ∈ M, (∃ x ∈ X, x=x) → (∀ f ∈ A, IsFunc w X f) → Solution M w o X A

theorem assertTA_code : Expressible (fun M (_ : Fin 0 → Z) => AssertTA M) := by
  unfold AssertTA
  apply Expressible.bound
  apply Expressible.conj (Seed.omega_code _)
  apply Expressible.bounded
  apply Expressible.conj
  · firstOrder
  apply Expressible.univ
  apply Expressible.univ
  apply Expressible.impl
  · firstOrder
  apply Expressible.impl
  · firstOrder
  apply solution_code

theorem assertTA_iff (m : ModelsZF M) : AssertTA M ↔ Weak.Universal M := by
  constructor
  · rintro ⟨w,_,e,o,_,a,t⟩ X k ne A pay
    obtain rfl := Seed.omega_iff.mp e
    obtain rfl := Obstruction.zero_test.mp a
    obtain ⟨x,h⟩ := ne
    exact (solution_iff m k).mp (t _ k _ pay.1 ⟨x,h,rfl⟩ (fun f j => isFunc_iff_play.mpr (pay.2 f j)))
  intro h
  refine ⟨_,m.omega_mem,Seed.omega_iff.mpr rfl,_,natZ_in_omega 0,Obstruction.zero_test.mpr rfl,?_⟩
  rintro X k A p ⟨x,hx,_⟩ plays
  exact (solution_iff m k).mpr (h X k ⟨x,hx⟩ A ⟨p,fun f j => isFunc_iff_play.mp (plays f j)⟩)

theorem canonical (m : ModelsZFC M) (cnt : (M : Set Z).Countable) (u : UnboundedSupercompacts M) :
    Small.Canonical M N language :=
  canonical_of_supply m cnt u (Concrete.tower_theorem _ m cnt u)

theorem dc (m : ModelsZFC M) (cnt : (M : Set Z).Countable) (u : UnboundedSupercompacts M) :
    DC (J M) := by
  have x := canonical m cnt u
  intro X hX E hE total a
  obtain ⟨f,p,b,c⟩ := dc_zfc m _ (Berkeley.sub M hX) _ (Berkeley.sub M hE) total a
  exact ⟨f,x.closed _ p (fun i=> x.zf.trans _ hX (f i).property),b,c⟩

theorem ta (m : ModelsZFC M) (cnt : (M : Set Z).Countable) (u : UnboundedSupercompacts M)
    (t : Weak.Universal (J M)) (v : Geology.Ground M B) : Weak.Universal (J B) := by
  obtain ⟨φ,h⟩ := assertTA_code
  have code (Y) (y : ModelsZF (J Y)) : Truth Y φ ↔ Weak.Universal (J Y) :=
    (h _ y.trans (N Y).predicate Fin.elim0 (fun i=>Fin.elim0 i)).trans (assertTA_iff y)
  obtain ⟨P,R,G,b,g,rfl⟩ := v.2
  exact (code _ (canonical v.zfc (extension_countable cnt G) (unbounded_preserved b g u)).zf).mp
    ((agreement m cnt u b g φ).mp ((code _ (canonical m cnt u).zf).mpr t))

theorem extendibles (m : ModelsZFC M) (cnt : (M : Set Z).Countable) (l : UnboundedExtendibles M) :
    UnboundedExtendibles (J M) := by
  obtain ⟨κ,_,u⟩ := l Ordinal.omega0 m.1.omega_mem
  obtain ⟨δ,d,e⟩ := l κ u.2.1.1
  have a := tower_approximation Concrete.tower_theorem M m cnt l δ e ⟨κ,d,u⟩
  intro α h
  have hm : (max α δ).toZFSet ∈ M := by
    rcases le_total α δ with q|q
    · rw [max_eq_right q]
      exact e.2.1.1
    rw [max_eq_left q]
    exact Berkeley.sub M h
  obtain ⟨η,k,p⟩ := l _ hm
  exact ⟨η,(le_max_left _ _).trans_lt k, Stronger.Transfer.from_approximation
    Concrete.tower_theorem m cnt l e.2.1.1 a ((le_max_right _ _).trans_lt k) p⟩

def Escape (B C : Z) : Prop :=
  N B = N C ∧ ModelsZF (J B) ∧ DC (J B) ∧ Weak.Universal (J B) ∧ Integration.Core (J B) ∧
  UnboundedExtendibles (J B) ∧
  (∀ X ∈ J B, X.Nonempty → ∀ A, IsPayoff (J B) X A → ∃ i, Wins B X A i ∧ Wins C X A i) ∧
  (∀ X ∈ B, X.IsOrdinal → X.Nonempty → ∀ A, IsPayoff B X A → ¬ WinnerIn B X A → A ∉ J B)

theorem escape {Ω : Cardinal.{0}} (r : Integration.Joint Ω D K W) (v : Geology.Ground W B)
    (l : UnboundedExtendibles B) (n : Canonical.Identity B C) (s : Shared B C) : Escape B C := by
  have c : (B : Set Z).Countable := by
    obtain ⟨P,R,G,b,g,rfl⟩ := v.2
    exact extension_countable r.countable G
  have u := unbounded_supercompacts v.zfc.1 l
  have x := canonical v.zfc c u
  have a := dc v.zfc c u
  have w : Weak.Universal (J W) := by rw [J, ← r.identity]; exact r.ta
  have t := ta r.zfc r.countable (unbounded_supercompacts r.zfc.1 r.exteriorLarge) w v
  have g := (Closed.games v.zfc c u).2.1
  refine ⟨n.expanded,x.zf,a,t,Integration.core x.zf a t,extendibles v.zfc c l,?_,?_⟩
  · intro X h e A p
    have z : Wins B X A .first ∨ Wins B X A .second := g X h e A p
    have y := s.wins X (Berkeley.sub B h) A (Berkeley.sub B p.1)
    exact z.elim (fun k=>⟨_,k,(y _).mpr k⟩) (fun k=>⟨_,k,(y _).mpr k⟩)
  intro X h o e A p d q
  exact d (g X (x.ordinals _ h o) e A ⟨q,p.2⟩)

end
end V3Invariant
