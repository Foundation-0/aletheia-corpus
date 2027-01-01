import V3Invariant.Wire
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

/-- Decode the lifted relation internally. -/
def LiftResult (D R K X : Z) := ∃ Y ∈ D, (∀ z ∈ D, z ∈ Y ↔ Reads D K R z) ∧
  ∃ G ∈ D, Presentation K Y X G

theorem result_code : Code3 LiftResult := by
  intro ι r k x
  unfold LiftResult
  apply Expressible.bound
  apply Expressible.conj
  · apply Expressible.univ
    apply Expressible.iff (by firstOrder)
    apply reads_code
  apply Expressible.bound
  apply presentation_code

theorem lift_unique (m : ModelsZF D) (k : K ∈ D) (y : Y ∈ D)
    (h : ∀ z ∈ D, z ∈ Y ↔ Reads D K R z) : Y = lifted D K R := by
  ext z
  rw [lifted,mem_sep]
  constructor
  · intro a
    have b := (h _ (m.trans _ y a)).mp a
    refine ⟨?_,b⟩
    obtain ⟨_,p,_,q,r,_⟩ := b
    exact mem_prod.mpr ⟨_,p,_,q,r⟩
  exact fun a=>(h _ (m.trans _ (m.product k k) a.1)).mpr a.2

theorem LiftResult.unique (m : ModelsZF D) (k : K ∈ D)
    (b : LiftResult D R K X) (a : Presentation K (lifted D K R) Y F) : X = Y := by
  obtain ⟨_,i,h,_,_,r⟩ := b
  rw [lift_unique m k i h] at r
  exact r.unique a

def Build (D A K X : Z) := ∃ S ∈ D, (A ∈ S ∧ ∀ y ∈ S, y=A) ∧
  ∃ L ∈ D, First D L ∧ ∃ Q ∈ D, InRank D S L Q ∧
  ∃ R ∈ D, Parameters.Inside D S R ∧ (∀ z ∈ R, ∃ i ∈ L, ∃ y ∈ L, z = pair i y) ∧
  (∃ F ∈ D, Presentation L R Q F) ∧ LiftResult D R K X

theorem build_code : Code3 Build := by
  intro ι a k x
  unfold Build
  apply Expressible.bound
  apply Expressible.conj (by firstOrder)
  apply Expressible.bound
  apply Expressible.conj (first_code _)
  apply Expressible.bound
  apply Expressible.conj (inrank_code _ _ _)
  apply Expressible.bound
  apply Expressible.conj (Parameters.code _ _)
  apply Expressible.conj (by firstOrder)
  apply Expressible.conj
  · apply Expressible.bound
    apply presentation_code
  apply result_code

def Stage (M A : Z) (κ : UniversalDet.Ord) (X : Z) :=
  X ∈ J M ∧ Build (J M) A κ.toZFSet X

theorem Step.result (r : Step M V A B Δ κ j)
    (h : R ∈ Hod M A) (z : R ⊆ prod Δ Δ) (t : Presentation Δ R (Cut M A δ) F) :
    LiftResult (J M) R Λ (Cut V B κ) ∧ Cut V B κ ∈ Hod M A := by
  obtain ⟨Y,f,p,b⟩ := r.decode h z t
  have k : Λ ∈ Hod M A := r.d.ord r.k.2.1.1 (isOrdinal_toZFSet _)
  refine ⟨⟨_,Parameters.sub (lifted_in r.d.inner.zf r.a k h),?_,_,Parameters.sub f,p⟩,b⟩
  intro z _
  rw [lifted,mem_sep]
  refine ⟨And.right,fun c=>⟨?_,c⟩⟩
  obtain ⟨_,g,_,l,e,_⟩ := c
  exact mem_prod.mpr ⟨_,g,_,l,e⟩

theorem Step.stage (r : Step M V A B Δ κ j) (w : Weak.Universal (J M)) :
    Stage M A κ (Cut V B κ) ∧ Cut V B κ ∈ Hod M A := by
  obtain ⟨R,h,z,F,f,t⟩ := r.d.presentation w r.a r.l
  obtain ⟨y,b⟩ := r.result h z t
  have m := r.d.inner.zf
  have l := r.d.first.mp r.l
  have i : Δ ∈ Hod M A := r.d.ord r.l.old r.l.ord
  have u := (r.d.hod r.a).1.rank_mem i
  exact ⟨⟨Parameters.sub b,_,m.sing r.a,⟨mem_singleton.mpr rfl,fun _ j=>mem_singleton.mp j⟩,
    _,l.old,(first_iff m l.old).mpr l,_,Parameters.sub u,(inrank_iff m r.a l.old).mpr rfl,
    _,Parameters.sub h,(Parameters.member m).mp h,fun _ q=>mem_prod.mp (z q),
    ⟨_,Parameters.sub f,t⟩,y⟩,b⟩

theorem Step.stage_unique (r : Step M V A B Δ κ j) (h : Stage M A κ X) :
    X = Cut V B κ := by
  obtain ⟨S,_,s,L,l,e,Q,_,u,R,_,y,z,⟨_,_,t⟩,b⟩ := h.2
  have m := r.d.inner.zf
  obtain rfl := single s
  obtain rfl := ((first_iff m l).mp e).unique (r.d.first.mp r.l)
  obtain rfl := (inrank_iff m r.a l).mp u
  obtain ⟨_,_,p,_⟩ := r.decode ((Parameters.member m).mpr y) (fun _ i=>mem_prod.mpr (z _ i)) t
  exact b.unique m (r.d.inner.ordinals _ r.k.2.1.1 (isOrdinal_toZFSet _)) p

theorem Situation.first_exists (d : Situation M) : ∃ δ : UniversalDet.Ord, OmegaOne M δ.toZFSet := by
  obtain ⟨K,k⟩ := first_uncountable d.m.1
  exact ⟨K.rank,by rw [k.ord.toZFSet_rank_eq]; exact k⟩

theorem Situation.stage (d : Situation M) (w : Weak.Universal (J M))
    (a : IsPayoff (J M) Two A) (k : SupercompactIn M κ) : ∃! X, Stage M A κ X := by
  obtain ⟨_,l⟩ := d.first_exists
  obtain ⟨_,_,_,r⟩ := d.step w a l k
  exact ⟨_,(r.stage w).1,fun _ h=>r.stage_unique h⟩

theorem Stage.sub (d : Situation M) (w : Weak.Universal (J M))
    (a : IsPayoff (J M) Two A) (k : SupercompactIn M κ) (h : Stage M A κ X) :
    X ∈ Hod M A := by
  obtain ⟨_,l⟩ := d.first_exists
  obtain ⟨_,_,_,r⟩ := d.step w a l k
  rw [r.stage_unique h]
  exact (r.stage w).2

theorem Stage.elementary (d : Situation M) (w : Weak.Universal (J M))
    (a : IsPayoff (J M) Two A) (l : OmegaOne M Δ) (k : SupercompactIn M κ) (h : Stage M A κ X) :
    Elem (Cut M A δ) X id := by
  obtain ⟨_,_,_,r⟩ := d.step w a l k
  rw [r.stage_unique h]
  exact r.elementary (inaccessible (d.hod a.1) (d.measurable w a.1 l))

theorem Stage.collapse (d : Situation M) (w : Weak.Universal (J M))
    (a : IsPayoff (J M) Two A) (k : SupercompactIn M κ) (h : Stage M A κ X)
    (f : FullCollapse M κ V) (i : Interprets M A V B) :
    X = Cut V B κ := by
  obtain ⟨_,l⟩ := d.first_exists
  obtain ⟨Y,C,_,r⟩ := d.step w a l k
  have v := collapse_ground d.m k.2.1.1 f
  have y := collapse_ground d.m k.2.1.1 r.f
  obtain ⟨T,U,t,g,s⟩ := d.pair a v y
  have one {W E : Z} (p : Geology.Ground M W) (c : Covers W Two T U) (e : Interprets M A W E) :
      ProjectFact rank_code W Two T Λ X ↔ X = Cut W E κ := by
    have b := d.captured a p e
    have u : E = projection W Two T := e.unique p ⟨_,_,t,c,rfl⟩
    have m := d.up p
    have z := m.inner.ordinals _ (p.sub k.2.1.1) (isOrdinal_toZFSet _)
    rw [project_fact rank_code m z (u ▸ b),← u,rank_iff m.inner.zf b z]
    refine ⟨And.right,fun t=>⟨?_,t⟩⟩
    rw [t]
    exact Parameters.sub
      ((m.hod b).1.rank_mem (m.ord (p.sub k.2.1.1) (isOrdinal_toZFSet _)))
  exact (one v g i).mp ((collapse_transfer d.m.1 k.2.1.1 r.f f
    (project_fact_code rank_code 0 1 2 3) (![Two,T,Λ,X] : Fin 4 → Z)
    (by intro z; fin_cases z; exact natZ_mem d.m.1 _; exact t.pos.1; exact k.2.1.1;
        exact Berkeley.sub _ h.1)).mp ((one y s r.i).mpr (r.stage_unique h)))

end
end V3Invariant
