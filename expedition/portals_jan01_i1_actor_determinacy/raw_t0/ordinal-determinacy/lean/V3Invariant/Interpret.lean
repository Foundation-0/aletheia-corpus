import V3Invariant.Move
import Continuum.JoinComposition
namespace V3Invariant
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Search.Code.Small UniversalDet.Foundations
open UniversalDet.Foundations.Berkeley UniversalDet.Successor UniversalDet.Search.Code.Collapse
open CanonicalContinuum
noncomputable section
variable {M V X Y D A P R G H K W B C t p a x : Z} {κ δ η α β : UniversalDet.Ord}

open Foundation Descriptive
variable {T U Ω Θ α₀ : Z}

abbrev Two := natZ 2

structure Situation (M : Z) : Prop where
  m : ModelsZFC M
  cnt : (M : Set Z).Countable
  u : UnboundedSupercompacts M

theorem Situation.inner (d : Situation M) : Small.Canonical M N language :=
  canonical d.m d.cnt d.u

theorem Situation.up (d : Situation M) (v : Geology.Ground M V) : Situation V := by
  obtain ⟨_,_,G,b,g,rfl⟩ := v.2
  exact ⟨v.zfc,extension_countable d.cnt G,unbounded_preserved b g d.u⟩

theorem collapse_ground (m : ModelsZFC M) (a : κ.toZFSet ∈ M) (f : FullCollapse M κ V) :
    Geology.Ground M V := by
  obtain ⟨L,g,_,ev⟩ := f.2
  exact ⟨m,_,_,_,levy_order m.1 a,reverse_generic (fun _=>levy_mem) g,
    Small.extension_eq (raw_valuation ev m.1.trans).universe_eq⟩

def Interprets (M A V B : Z) :=
  ∃ T U, Signs M Two T U A ∧ Covers V Two T U ∧ B = projection V Two T

theorem Interprets.unique (v : Geology.Ground M V)
    (a : Interprets M A V B) (b : Interprets M A V C) : B = C := by
  obtain ⟨T,U,s,c,rfl⟩ := a
  obtain ⟨S,R,t,d,rfl⟩ := b
  exact s.unique t v.1 v.sub v.zfc.1 (natZ_mem v.1.1 _) c d

theorem Interprets.payoff (v : Geology.Ground M V) (a : Interprets M A V B) :
    IsPayoff V Two B := by
  obtain ⟨T,U,s,c,rfl⟩ := a
  exact ⟨projection_mem v.zfc.1 (natZ_mem v.zfc.1 _) (v.sub s.pos.1),
    fun _ h=>(mem_projection.mp h).2.play⟩

theorem Interprets.restrict (v : Geology.Ground M V) (a : Interprets M A V B) :
    ∀ x ∈ M, x ∈ B ↔ x ∈ A := by
  obtain ⟨T,U,s,c,rfl⟩ := a
  intro x h
  rw [mem_projection,and_iff_right (v.sub h),s.yes _ h]
  constructor
  · intro p
    obtain ⟨z,rfl⟩ := p.play
    obtain ⟨_,o,_,w⟩ := s.pos.path v.zfc.1 v.sub (natZ_mem v.1.1 _) p
    exact reflect_section v.1 (natZ_mem v.1.1 _) o s.pos.1 h w
  intro p
  obtain ⟨z,rfl⟩ := p.play
  obtain ⟨_,o,_,w⟩ := s.pos.path v.1.1 (fun _ i=>i) (natZ_mem v.1.1 _) p
  exact reflect_section v.zfc (natZ_mem v.zfc.1 _) (v.sub o) (v.sub s.pos.1) (v.sub h) w

theorem Situation.pair_orders (d : Situation M) (a : IsPayoff (J M) Two A)
    {Q S : Z} (b : Forcing.Base M P R) (w : Forcing.Base M Q S) :
    ∃ T U, Signs M Two T U A ∧
      (∀ G, Generic M P R G → Covers (extension M G) Two T U) ∧
      (∀ H, Generic M Q S H → Covers (extension M H) Two T U) := by
  obtain ⟨κ,l,k⟩ := d.u _ (d.m.1.rankOrdinal (d.m.1.un b.order.conditions w.order.conditions))
  have i : Two ∈ M := natZ_mem d.m.1 _
  have n : Two.Nonempty := ⟨_,natZ_lt.mpr (show 0 < 2 by decide)⟩
  have u := (Closed.games d.m d.cnt d.u).1 κ k.2.1.1 _ (natZ_mem d.inner.zf _) n _ a
  obtain ⟨T,U,s,c⟩ := signs_of_pair d.m.1 i ⟨Berkeley.sub _ a.1,a.2⟩ u
  have one {X Y : Z} (f : Forcing.Base M X Y) (r : X ⊆ P ∪ Q) (G : Z) (g : Generic M X Y G) :
      Covers (extension M G) Two T U := by
    obtain ⟨p,x⟩ := g.nonempty
    have y := Magidor.onto_subset d.m k f.order.conditions
      (fun _ h=>rankIn_iff.mpr ⟨f.point h,(rank_lt_of_mem (r h)).trans l⟩) ⟨_,g.cond _ x⟩
    exact c _ ⟨_,_,f.order,y,_,g,eval_extension _ _⟩ (f.ground g) (f.zf g)
  exact ⟨T,U,s,one b (fun _ h=>mem_union.mpr (.inl h)),one w (fun _ h=>mem_union.mpr (.inr h))⟩

theorem Situation.pair (d : Situation M) (a : IsPayoff (J M) Two A)
    (v : Geology.Ground M V) (w : Geology.Ground M W) :
    ∃ T U, Signs M Two T U A ∧ Covers V Two T U ∧ Covers W Two T U := by
  obtain ⟨_,_,_,b,g,rfl⟩ := v.2
  obtain ⟨_,_,_,q,h,rfl⟩ := w.2
  obtain ⟨T,U,s,p,r⟩ := d.pair_orders a b q
  exact ⟨T,U,s,p _ g,r _ h⟩

theorem Situation.interpret (d : Situation M) (a : IsPayoff (J M) Two A)
    (v : Geology.Ground M V) : ∃ B, Interprets M A V B := by
  obtain ⟨T,U,s,c,_⟩ := d.pair a v v
  exact ⟨_,T,U,s,c,rfl⟩

theorem Situation.self (d : Situation M) (a : IsPayoff (J M) Two A) :
    Interprets M A M A := by
  obtain ⟨T,U,s,c,_⟩ := d.pair a (Validation.self d.m) (Validation.self d.m)
  exact ⟨T,U,s,c,s.yes.eq d.m.1 s.a⟩

theorem Situation.compose (d : Situation M) (a : IsPayoff (J M) Two A)
    (v : Geology.Ground M V) (w : Geology.Ground V W) (i : Interprets M A V B) :
    Interprets M A W C ↔ Interprets V B W C := by
  have t := Composition.nested v w
  obtain ⟨T,U,s,c,f⟩ := d.pair a v t
  have z : Interprets M A W (projection W Two T) := ⟨T,U,s,f,rfl⟩
  obtain rfl : B = projection V Two T := i.unique v ⟨T,U,s,c,rfl⟩
  have p : Interprets V (projection V Two T) W (projection W Two T) :=
    ⟨T,U,s.next v.zfc.1 v.sub (natZ_mem d.m.1 _) c,f,rfl⟩
  exact ⟨fun h=>(h.unique t z).symm ▸ p,fun h=>(h.unique w p).symm ▸ z⟩

end
end V3Invariant
