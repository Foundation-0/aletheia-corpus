import V3Invariant.Interpret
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

theorem reals (l : Small.Inner M N language) (x : Play (El Two)) :
    old M x ↔ old (J M) x :=
  ⟨fun h=>l.closed _ h (fun i=>l.zf.trans _ (natZ_mem l.zf _) (x i).property),
    fun h=>Berkeley.sub _ h⟩

theorem Situation.image (d : Situation M) (k : SupercompactIn M κ)
    {s : OrdinaryTower M κ} (t : PaperAt s N language) (i : s.Index)
    (f : FullCollapse M κ V) (e : N (extension M (s.filters i)) = N V)
    (a : Signs M Two T U A) (c : Covers V Two T U) :
    (s.images i).map A = projection V Two T := by
  have v := d.up (collapse_ground d.m k.2.1.1 f)
  refine image_projection d.m v.m.1 f.1 _ (natZ_mem d.m.1 _) ((s.images i).nat _) ?_ ?_ a c
  · intro x hx
    obtain ⟨n,_,rfl⟩ := natZ_cases hx
    exact (s.images i).nat _
  intro x
  have h := reals v.inner.toInner x
  have r := reals (t.tower i) x
  unfold J at h r
  rw [e] at r
  constructor
  · intro b
    have q := h.mp b
    rw [← e,← t.same i] at q
    exact Berkeley.sub _ q
  exact fun b=>h.mpr (r.mp (s.target i b))

theorem collapse_transfer {ι : Type} [Fintype ι] {F : Z → (ι → Z) → Prop}
    (m : ModelsZF M) (a : κ.toZFSet ∈ M) (f : FullCollapse M κ V) (g : FullCollapse M κ W)
    (c : Expressible F) (v : ι → Z) (i : InModel M v) : F V v ↔ F W v := by
  obtain ⟨φ,e⟩ := c
  have one {Y : Z} (h : FullCollapse M κ Y) :
      Forcing.top M (levy κ) (reverse (levy κ)) ∅ φ v ↔ F Y v :=
    (Extender.top_test m a h φ v i).trans
      (e Y (full_collapse_zf m a h).trans (fun _=>False) v (fun n=>h.1 (i n)))
  exact (one f).symm.trans (one g)

theorem generic_transfer {ι : Type} [Fintype ι] {F : Z → (ι → Z) → Prop}
    (b : Forcing.Base M P R) (g : Generic M P R G) (c : Expressible F)
    (v : ι → Z) (i : InModel M v)
    (h : ∀ p ∈ P, ∃ H, Generic M P R H ∧ p ∈ H ∧ F (extension M H) v) :
    F (extension M G) v := by
  obtain ⟨φ,e⟩ := c
  obtain ⟨p,l⟩ := g.nonempty
  let w := check p ∘ v
  have j : InModel M w := fun n=>Forcing.check_mem b.model (b.point (g.cond _ l)) (i n)
  have one {H : Z} (a : Generic M P R H) (t : p ∈ H) :
      Holds (extension M H) φ (val H ∘ w) ↔ F (extension M H) v := by
    rw [show val H ∘ w = v from funext fun _=>val_check t _]
    exact e _ (b.zf a).trans _ _ (fun n=>b.ground a (i n))
  by_contra n
  obtain ⟨q,u,z⟩ := (b.truth g (.neg φ) w j).mp (show ¬ Holds _ φ _ from fun x=> n ((one g l).mp x))
  obtain ⟨r,y,yp,yq⟩ := g.directed p l q u
  obtain ⟨H,a,rh,f⟩ := h r (g.cond _ y)
  have pp := a.upward r rh p (g.cond _ l) yp
  have qq := a.upward r rh q (g.cond _ u) yq
  exact (b.sound a qq _ _ j z) ((one a pp).mpr f)

def Captured (V X T : Z) :=
  ∃ A ∈ V, Shown V X T A ∧ Berkeley.Inside V A

theorem captured_code {ι : Type} (X T : ι) :
    Expressible (fun V (v : ι → Z) => Captured V (v X) (v T)) := by
  unfold Captured
  apply Expressible.bound
  apply Expressible.conj (shown_code _ _ _)
  exact Berkeley.inside_code _

theorem captured_iff (m : ModelsZF M) (x : X ∈ M) (t : T ∈ M) :
    Captured M X T ↔ projection M X T ∈ J M := by
  constructor
  · rintro ⟨_,a,y,h⟩
    rw [← y.eq m a]
    exact (Berkeley.inside_iff m).mp h
  exact fun h=>⟨_,projection_mem m x t,shown_projection,(Berkeley.inside_iff m).mpr h⟩

theorem Situation.collapse (d : Situation M) (k : SupercompactIn M κ)
    (a : Signs M Two T U A) (h : ∀ V, FullCollapse M κ V → Covers V Two T U)
    (f : FullCollapse M κ H) : A ∈ J M ↔ projection H Two T ∈ J H := by
  obtain ⟨s,t⟩ := towers d.m d.cnt d.u Concrete.tower_theorem _ k
  obtain ⟨_,b,_⟩ := s.base.through d.cnt s.top.1
  obtain ⟨i,_⟩ := s.all _ b
  obtain ⟨V,w,_,e⟩ := t.common i
  have l : A ∈ J M ↔ (s.images i).map A ∈ J (s.images i).target :=
    (Berkeley.inside_iff d.m.1).symm.trans
      (((Berkeley.inside_code 0).transfer (s.images i).elem d.m.1.trans (s.images i).trans
        (fun _ : Fin 1 => A) (fun _=>a.a)).trans
        (Berkeley.inside_iff (target_model d.m (s.images i)).1))
  unfold J at l
  rw [t.same i,e,d.image k t i w e a (h _ w)] at l
  have one {Y : Z} (r : FullCollapse M κ Y) : Captured Y Two T ↔ projection Y Two T ∈ J Y :=
    captured_iff (full_collapse_zf d.m.1 k.2.1.1 r) (r.1 (natZ_mem d.m.1 _)) (r.1 a.pos.1)
  exact l.trans ((one w).symm.trans
    ((collapse_transfer d.m.1 k.2.1.1 w f (captured_code 0 1) (![Two,T] : Fin 2 → Z)
      (by intro i; fin_cases i; exact natZ_mem d.m.1 _; exact a.pos.1)).trans (one f)))

theorem Situation.collapse_pair (d : Situation M) (a : IsPayoff (J M) Two A)
    (k : SupercompactIn M κ) (b : Forcing.Base M P R) :
    ∃ T U, Signs M Two T U A ∧ (∀ G, Generic M P R G → Covers (extension M G) Two T U) ∧
      ∀ Y, FullCollapse M κ Y → Covers Y Two T U := by
  obtain ⟨T,U,s,p,q⟩ := d.pair_orders a b (levy_order d.m.1 k.2.1.1)
  refine ⟨T,U,s,p,?_⟩
  rintro Y ⟨_,L,g,_,ev⟩
  rw [Small.extension_eq (raw_valuation ev d.m.1.trans).universe_eq]
  exact q _ (reverse_generic (fun _=>levy_mem) g)

def Covered (V X T U : Z) :=
  ∃ w ∈ V, Seed.Omega w ∧ ∀ x ∈ V, IsFunc w X x → (Prj V X T x ↔ ¬ Prj V X U x)

theorem covered_code {ι : Type} (X T U : ι) :
    Expressible (fun V (v : ι → Z) => Covered V (v X) (v T) (v U)) := by
  unfold Covered
  apply Expressible.bound
  apply Expressible.conj (Seed.omega_code _)
  apply Expressible.univ
  apply Expressible.impl
  · firstOrder
  apply Expressible.iff (prj_code _ _ _)
  apply Expressible.neg
  apply prj_code

theorem covered_iff (m : ModelsZF M) : Covered M X T U ↔ Covers M X T U := by
  constructor
  · rintro ⟨_,_,e,h⟩ x b
    obtain rfl := Seed.omega_iff.mp e
    exact h _ b (play_isFunc _)
  intro h
  refine ⟨_,m.omega_mem,Seed.omega_iff.mpr rfl,?_⟩
  intro x i p
  obtain ⟨y,rfl⟩ := isFunc_iff_play.mp p
  exact h y i

theorem Situation.one_collapse (d : Situation M) (k : SupercompactIn M κ)
    (a : Signs M Two T U A) (f : FullCollapse M κ H) (c : Covers H Two T U) :
    A ∈ J M ↔ projection H Two T ∈ J H := by
  apply d.collapse k a _ f
  intro V w
  apply (covered_iff (full_collapse_zf d.m.1 k.2.1.1 w)).mp
  exact (collapse_transfer d.m.1 k.2.1.1 f w (covered_code 0 1 2) (![Two,T,U] : Fin 3 → Z)
    (by intro i; fin_cases i; exact natZ_mem d.m.1 _; exact a.pos.1; exact a.neg.1)).mp
    ((covered_iff (full_collapse_zf d.m.1 k.2.1.1 f)).mpr c)

theorem Situation.captured (d : Situation M) (a : IsPayoff (J M) Two A)
    (v : Geology.Ground M V) (i : Interprets M A V B) : B ∈ J V := by
  obtain ⟨_,_,G,b,g,rfl⟩ := v.2
  obtain ⟨κ,k,s⟩ := bound d.m b d.u
  obtain ⟨T,U,t,p,q⟩ := d.collapse_pair a k b
  obtain rfl : B = projection (extension M G) Two T := i.unique v ⟨T,U,t,p _ g,rfl⟩
  have m := natZ_mem d.m.1 2
  apply (captured_iff v.zfc.1 (v.sub m) (v.sub t.pos.1)).mp
  apply generic_transfer b g (captured_code 0 1) (![Two,T] : Fin 2 → Z)
    (by intro i; fin_cases i; exact m; exact t.pos.1)
  intro z hz
  obtain ⟨r,l⟩ := towers d.m d.cnt d.u Concrete.tower_theorem _ k
  obtain ⟨_,j,_⟩ := r.base.through d.cnt r.top.1
  obtain ⟨e,_⟩ := r.all _ j
  obtain ⟨H,f,_⟩ := l.common e
  obtain ⟨L,_,g',h,k',f'⟩ := absorb d.m d.cnt d.u k b s f hz
  have w := d.up (show Geology.Ground M (extension M L) from ⟨d.m,_,_,_,b,g',rfl⟩)
  have t' := t.next w.m.1 (b.ground g') m (p _ g')
  have a' := (w.one_collapse k' t' f' (q _ f)).mpr ((d.collapse k t q f).mp a.1)
  exact ⟨_,g',h,(captured_iff w.m.1 (b.ground g' m) t'.pos.1).mpr a'⟩

theorem Situation.parameter (d : Situation M) (a : IsPayoff (J M) Two A)
    (v : Geology.Ground M V) : ∃! B, Interprets M A V B ∧ IsPayoff (J V) Two B := by
  obtain ⟨B,i⟩ := d.interpret a v
  exact ⟨_,⟨i,d.captured a v i,(i.payoff v).2⟩,fun _ h=>h.1.unique v i⟩

end
end V3Invariant
