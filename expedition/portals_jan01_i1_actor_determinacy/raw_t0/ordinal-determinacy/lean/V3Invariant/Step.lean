import V3Invariant.Height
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

theorem Situation.seed (d : Situation M) (w : Weak.Universal (J M))
    (k : SupercompactIn M κ) (s : OrdinaryTower M κ) (e : s.Index)
    (h : X ∈ J M) (l : X.rank < κ) (r : B ∈ TA.powers (J M) (CountableIn (J M) X)) :
    B ∈ TA.quasi (J M) X ↔ imageSupport (s.images e).map X ∈ (s.images e).map B := by
  have i := Berkeley.sub M h
  have lim := k.2.1.limit d.m.1 k.1.le
  have one {Y : Z} (p : Y ∈ TA.quasi (J M) X) :
      imageSupport (s.images e).map X ∈ (s.images e).map Y := by
    have b := (TA.quasi_iff.mp p).1
    obtain ⟨u,n⟩ := TA.mem_powers.mp b
    exact (seed_iff d.m i lim l s (Berkeley.sub _ u) (by rw [d.same h]; exact n)).mp
      ((d.quasi w h b).mp p) e
  refine ⟨one,fun f=>?_⟩
  have q := TA.quasi_ultra d.inner.zf (dc d.m d.cnt d.u) w h
  apply (q.measure.decides _ r).resolve_right
  intro g
  have m := Berkeley.sub M (TA.mem_powers.mp (TA.quasi_iff.mp g).1).1
  have c : Expressible (fun _ (z : Fin 2 → Z)=> ∀ x ∈ z 0, x ∉ z 1) := by firstOrder
  have a := Berkeley.sub _ (TA.mem_powers.mp r).1
  exact (c.transfer (s.images e).elem d.m.1.trans (s.images e).trans
    ![CountableIn (J M) X \ B,B] (by intro i; fin_cases i; exact m; exact a)).mp
      (fun _ z=>(mem_sdiff.mp z).2) _ (one g) f

/-- Each clause below is supplied by the actual tower and its comparison collapse. -/
structure Step (M V A B L : Z) (κ : UniversalDet.Ord) (j : Z → Z) : Prop where
  d : Situation M
  v : Situation V
  k : SupercompactIn M κ
  f : FullCollapse M κ V
  a : A ∈ J M
  b : B ∈ J V
  i : Interprets M A V B
  l : OmegaOne M L
  first : OmegaOne V κ.toZFSet
  jJ : Elem (J M) (J V) j
  jH : Elem (Hod M A) (Hod V B) j
  lift : j A = B
  top : j L = κ.toZFSet
  fix : ∀ x ∈ L, j x = x
  domain : ∀ X ∈ J M, X.rank < κ → imageSupport j X ∈ j (CountableIn (J M) X)
  seed : ∀ X ∈ J M, X.rank < κ → ∀ R ∈ TA.powers (J M) (CountableIn (J M) X),
    R ∈ TA.quasi (J M) X ↔ imageSupport j X ∈ j R

theorem Situation.step (d : Situation M) (w : Weak.Universal (J M))
    (a : IsPayoff (J M) Two A) (l : OmegaOne M L) (k : SupercompactIn M κ) :
    ∃ V B j, Step M V A B L κ j := by
  obtain ⟨V,f,first,s,t,i,e⟩ := d.common k
  have v := collapse_ground d.m k.2.1.1 f
  obtain ⟨B,⟨u,p⟩,_⟩ := d.parameter a v
  have r := d.up v
  have z := (target_model d.m (s.images i)).1
  have j := j_restrict d.m.1 _ z
  unfold J at j
  rw [t.same i,e] at j
  have m := (d.first.mp l)
  have b := first_image d.inner.zf r.inner.zf j m
  have h : (s.images i).map A = B := by
    obtain ⟨T,U,g,c,rfl⟩ := u
    exact d.image k t i f e g c
  have h' := fixed_restrict d.inner.zf r.inner.zf j a.1
  rw [h] at h'
  refine ⟨V,B,_,d,r,k,f,a.1,p.1,u,l,first,j,h',h,b.unique (r.first.mp first),
    fix_below d.m.1 (s.images i) l,?_,?_⟩
  · intro X x y
    rw [← d.same x]
    exact s.domain _ (Berkeley.sub M x) y i
  exact fun _ x y _ g=>d.seed w k s i x y g

end
end V3Invariant
