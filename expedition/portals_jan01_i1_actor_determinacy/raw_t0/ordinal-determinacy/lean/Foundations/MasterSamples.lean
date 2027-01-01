import Foundations.GenericBound

/-! Test a condition against the dense sets and conditions visible in
one countable sample. The test is absolute between the ground and the
extension and has an exact interpretation at both tower seeds. -/
namespace UniversalDet.Foundations.Persist
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order
variable {M V P R p q r g h t X Y D A : Z} {δ : Ord}
variable {U B T a : Z} {ι : Type}

def MeetsSample (P R D q a : Z) :=
  ∀ d ∈ a, d ∈ D → ∃ r ∈ a, r ∈ P ∧ r ∈ d ∧ relates R q r

def Good (P R p D X B T a : Z) :=
  ∀ q ∈ P, relates R q p → MeetsSample P R D q a →
    ∀ y ∈ B, ((∀ z ∈ y, z ∈ a ∧ z ∈ X) ∧ (∀ z ∈ a, z ∈ X → z ∈ y)) → pair q y ∈ T

theorem good_code (p r i d x b t a : ι) :
    Expressible (fun _ v => Good (v p) (v r) (v i) (v d) (v x) (v b) (v t) (v a)) := by
  unfold Good MeetsSample relates
  firstOrder

theorem sample_iff (m : ModelsZF M) (j : Image M) (hu : U ∈ M) (hp : P ∈ M)
    (hd : D ∈ M) (ps : P ⊆ U) (ds : D ⊆ U) :
    MeetsSample (j.map P) (j.map R) (j.map D) q (imageSupport j.map U) ↔
      ∀ d ∈ D, ∃ r ∈ P, r ∈ d ∧ relates (j.map R) q (j.map r) := by
  constructor
  · intro h d k
    have hm := m.trans _ hd k
    obtain ⟨r,hr,t,w,e⟩ := h _ (mem_range.mpr ⟨⟨d,ds k⟩,rfl⟩) ((j.elem.mem hm hd).mp k)
    obtain ⟨z,rfl⟩ := mem_range.mp hr
    have hz := m.trans _ hu z.property
    exact ⟨_,(j.elem.mem hz hp).mpr t,(j.elem.mem hz hm).mpr w,e⟩
  intro h d hd' k
  obtain ⟨u,rfl⟩ := mem_range.mp hd'
  have hm := m.trans _ hu u.property
  obtain ⟨r,hr,t,e⟩ := h _ ((j.elem.mem hm hd).mpr k)
  have w := m.trans _ hp hr
  exact ⟨_,mem_range.mpr ⟨⟨_,ps hr⟩,rfl⟩,(j.elem.mem w hp).mp hr,(j.elem.mem w hm).mp t,e⟩

theorem good_iff (m : ModelsZF M) (j : Image M) (hu : U ∈ M) (hp : P ∈ M)
    (hd : D ∈ M) (hx : X ∈ M) (ps : P ⊆ U) (ds : D ⊆ U) (xs : X ⊆ U)
    (w : imageSupport j.map X ∈ j.map B) :
    Good (j.map P) (j.map R) (j.map p) (j.map D) (j.map X) (j.map B) (j.map T)
      (imageSupport j.map U) ↔
    ∀ q ∈ j.map P, relates (j.map R) q (j.map p) →
      (∀ d ∈ D, ∃ r ∈ P, r ∈ d ∧ relates (j.map R) q (j.map r)) →
      pair q (imageSupport j.map X) ∈ j.map T := by
  have eq := seed_part m j hx hu xs
  constructor
  · intro a q hq l k
    apply a q hq l ((sample_iff m j hu hp hd ps ds).mpr k) _ w
    rw [eq]
    exact ⟨fun _ h => mem_inter.mp h,fun _ h g => mem_inter.mpr ⟨h,g⟩⟩
  intro a q hq l k y _ e
  have z : y = imageSupport j.map X := by
    rw [eq]
    exact ZFSet.ext fun t => ⟨fun h => mem_inter.mpr (e.1 t h),fun h =>
      e.2 t (mem_inter.mp h).1 (mem_inter.mp h).2⟩
  rw [z]
  exact a _ hq l ((sample_iff m j hu hp hd ps ds).mp k)

def samples (M U P R p D X B T : Z) :=
  (CountableIn M U).sep (Good P R p D X B T)

theorem samples_in (b : Base M P R) (hu : U ∈ M) (hp : p ∈ P) (hd : D ∈ M)
    (hx : X ∈ M) (hb : B ∈ M) (ht : T ∈ M) :
    samples M U P R p D X B T ∈ M :=
  (good_code (some 0 : Option (Fin 7)) (some 1) (some 2) (some 3) (some 4) (some 5)
    (some 6) none).sep b.model (countable_in b.model hu) ![P,R,p,D,X,B,T] (by
      intro i; fin_cases i; exact b.order.conditions; exact b.order.order; exact b.point hp
      exact hd; exact hx; exact hb; exact ht)

theorem samples_iff (b : Base M P R) (hu : U ∈ M) (hp : p ∈ P) (hd : D ∈ M)
    (hx : X ∈ M) (hb : B ∈ M) (ht : T ∈ M)
    (ps : P ⊆ U) (ds : D ⊆ U) (xs : X ⊆ U)
    (s : OrdinaryTower M δ) (k : s.Index) (lt : U.rank < δ)
    (w : imageSupport (s.images k).map X ∈ (s.images k).map B) :
    let j := s.images k
    imageSupport j.map U ∈ j.map (samples M U P R p D X B T) ↔
    ∀ q ∈ j.map P, relates (j.map R) q (j.map p) →
      (∀ d ∈ D, ∃ r ∈ P, r ∈ d ∧ relates (j.map R) q (j.map r)) →
      pair q (imageSupport j.map X) ∈ j.map T := by
  let j := s.images k
  let Z' := samples M U P R p D X B T
  have code : Expressible (fun _ (v : Fin 9 → Z) =>
      ∀ a ∈ v 7, a ∈ v 8 ↔ Good (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) a) := by
    apply Expressible.boundedAll
    apply Expressible.iff
    · firstOrder
    apply good_code
  have c := code.transfer j.elem b.model.trans j.trans ![P,R,p,D,X,B,T,CountableIn M U,Z'] (by
    intro i; fin_cases i; exact b.order.conditions; exact b.order.order; exact b.point hp
    exact hd; exact hx; exact hb; exact ht; exact countable_in b.model hu
    exact samples_in b hu hp hd hx hb ht)
  have mem : ∀ a ∈ CountableIn M U, a ∈ Z' ↔ Good P R p D X B T a :=
    fun _ h => mem_sep.trans (and_iff_right h)
  exact (c.mp mem _ (s.domain _ hu lt k)).trans (good_iff b.model j hu b.order.conditions hd hx ps ds xs w)

end
end UniversalDet.Foundations.Persist
