import V3Invariant.Stable
namespace V3Invariant
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Search.Code.Small UniversalDet.Foundations
open UniversalDet.Foundations.Berkeley UniversalDet.Successor UniversalDet.Search.Code.Collapse
open CanonicalContinuum
noncomputable section
variable {M V X Y D A P R G H K W B C t p a x : Z} {κ δ η α β : UniversalDet.Ord}

open Foundation Descriptive
variable {T U Ω Θ α₀ : Z}

open CanonicalContinuum.Labels CanonicalContinuum.Definition
variable {ι τ : Type} {L S F Z₀ : Z} {φ : Form ι} {n : ℕ} {j : Z → Z}
open Boundary
variable {γ : UniversalDet.Ord} {Y₀ : Z}
variable {q u y z b i l : Z}

open Measure
variable {E R₀ F₀ : Z}
local notation "Λ" => κ.toZFSet
open TA
open CanonicalContinuum.Coding
variable {Z' : Z}
local notation "Δ" => δ.toZFSet

/-- The quantifier ranges over all set-generic extensions, including the trivial one. -/
def I (M A : Z) := M.sep fun x =>
  ∀ ⦃V⦄, Geology.Ground M V → ∀ ⦃B⦄, Interprets M A V B → x ∈ Hod V B

theorem I.sub (d : Situation M) (a : IsPayoff (J M) Two A) :
    I M A ⊆ Hod M A :=
  fun _ h=>(mem_sep.mp h).2 (Validation.self d.m) (d.self a)

theorem I.transitive (d : Situation M) (a : IsPayoff (J M) Two A) :
    (I M A).IsTransitive := by
  intro x hx y hy
  refine mem_sep.mpr ⟨d.m.1.trans _ (mem_sep.mp hx).1 hy,?_⟩
  intro V v B i
  exact ((d.up v).hod (d.captured a v i)).1.trans _ ((mem_sep.mp hx).2 v i) hy

theorem I.ordinal (d : Situation M) (u : x ∈ M) (o : x.IsOrdinal) :
    x ∈ I M A := mem_sep.mpr ⟨u,fun _ v _ _=>(d.up v).ord (v.sub u) o⟩

theorem I.down (d : Situation M) (a : IsPayoff (J M) Two A) (v : Geology.Ground M V)
    (i : Interprets M A V B) : I M A ⊆ I V B := by
  intro x hx
  refine mem_sep.mpr ⟨v.sub (mem_sep.mp hx).1,?_⟩
  intro W l C c
  exact (mem_sep.mp hx).2 (Composition.nested v l) ((d.compose a v l i).mpr c)

theorem Stage.high (d : Situation M) (w : Weak.Universal (J M)) (a : IsPayoff (J M) Two A)
    (v : Geology.Ground M V) (i : Interprets M A V B) (o : δ.toZFSet ∈ M) :
    ∃ κ > δ, SupercompactIn M κ ∧ SupercompactIn V κ ∧
      ∃ X, Stage M A κ X ∧ Stage V B κ X := by
  obtain ⟨_,P,R,G,b,g,rfl⟩ := v
  obtain ⟨η,l,s⟩ := bound d.m b d.u
  have r : (max δ η).toZFSet ∈ M := by
    rcases le_total δ η with h | h
    · rw [max_eq_right h]; exact l.2.1.1
    rwa [max_eq_left h]
  obtain ⟨κ,u,k⟩ := d.u _ r
  obtain ⟨l',u'⟩ := max_lt_iff.mp u
  have t : SmallAt M P R κ := ⟨s.1.trans u',s.2.trans u'⟩
  obtain ⟨X,h,_⟩ := d.stage w a k
  exact ⟨κ,l',k,supercompact_preserved b g d.u k t.1,X,h,h.stable d w a k b t g i⟩

theorem I.member (d : Situation M) (w : Weak.Universal (J M)) (a : IsPayoff (J M) Two A)
    (k : SupercompactIn M κ) (h : Stage M A κ X) : X ⊆ I M A := by
  intro x hx
  refine mem_sep.mpr ⟨d.m.1.trans _ (Berkeley.sub _ h.1) hx,?_⟩
  intro V v B i
  obtain ⟨η,o,r,l,Y,t,u⟩ := Stage.high d w a v i k.2.1.1
  have p := d.up v
  obtain ⟨E,⟨e,c⟩,_⟩ := d.parameter a v
  obtain rfl := e.unique v i
  exact (p.hod c.1).1.trans _ (u.sub p (ta d.m d.cnt d.u w v) c l)
    ((h.chain d w a k r o t).maps hx)

theorem I.low (d : Situation M) (w : Weak.Universal (J M)) (a : IsPayoff (J M) Two A)
    (k : SupercompactIn M κ) (h : Stage M A κ X) (u : x ∈ I M A) (b : x.rank < κ) :
    x ∈ X := by
  obtain ⟨V,f,_,_⟩ := d.common k
  have v := collapse_ground d.m k.2.1.1 f
  obtain ⟨B,i⟩ := d.interpret a v
  rw [h.collapse d w a k f i]
  exact rankIn_iff.mpr ⟨(mem_sep.mp u).2 v i,b⟩

theorem I.union (d : Situation M) (w : Weak.Universal (J M)) (a : IsPayoff (J M) Two A) :
    x ∈ I M A ↔ ∃ κ, SupercompactIn M κ ∧ ∃ X, Stage M A κ X ∧ x ∈ X := by
  constructor
  · intro u
    obtain ⟨κ,t,k⟩ := d.u _ (d.m.1.rankOrdinal (mem_sep.mp u).1)
    obtain ⟨X,h,_⟩ := d.stage w a k
    exact ⟨κ,k,X,h,low d w a k h u t⟩
  rintro ⟨κ,k,X,h,u⟩
  exact member d w a k h u

theorem I.eq (d : Situation M) (w : Weak.Universal (J M)) (a : IsPayoff (J M) Two A)
    (v : Geology.Ground M V) (i : Interprets M A V B) : I M A = I V B := by
  ext x
  refine ⟨fun h=>down d a v i h,?_⟩
  intro h
  have o := v.zfc.1.rankOrdinal (mem_sep.mp h).1
  have e : x.rank.toZFSet ∈ M := by
    obtain ⟨_,_,_,_,b,_,rfl⟩ := v
    exact old_ordinal b o
  obtain ⟨κ,t,k,r,X,p,q⟩ := Stage.high d w a v i e
  obtain ⟨E,⟨j,c⟩,_⟩ := d.parameter a v
  obtain rfl := j.unique v i
  exact member d w a k p (low (d.up v) (ta d.m d.cnt d.u w v) c r q h t)

end
end V3Invariant
