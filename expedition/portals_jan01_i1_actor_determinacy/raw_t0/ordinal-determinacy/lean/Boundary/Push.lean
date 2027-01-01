import Boundary.Events
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

variable {f g : Z → Z} {p : Z → Prop}

def push (D J U : Z) (f : Z → Z) :=
  (powers D J).sep fun A => AE U fun i => f i ∈ A

theorem push_iff (h : A ∈ powers D J) :
    A ∈ push D J U f ↔ AE U fun i => f i ∈ A :=
  mem_sep.trans (and_iff_right h)

theorem push_measure (m : ModelsZF D) (u : IsMeasure D I U) (hj : J ∈ D)
    (hf : Fn D f) (h : AE U fun i => f i ∈ J) :
    IsMeasure D J (push D J U f) := by
  have hu := u.internal
  have old : push D J U f ∈ D := by
    unfold push
    apply Rel.sep m (m.power _ hj)
    model
  apply from_tests m hj old sep_subset
  · intro A ha
    by_cases k : AE U fun i => f i ∈ A
    · exact .inl ((push_iff ha).mpr k)
    have a := (mem_powers.mp ha).1
    apply Or.inr
    apply (push_iff (mem_powers.mpr ⟨m.difference hj a,fun _ t => (mem_sdiff.mp t).1⟩)).mpr
    exact (h.and u (AE.other k m u (by model))).mono u fun _ _ t => mem_sdiff.mpr t
  · intro s hs
    have t := AE.count m u hs (P := fun A i => A ∈ push D J U f → f i ∈ A) (by model)
      (fun A _ => by
        by_cases b : A ∈ push D J U f
        · exact AE.mono (mem_sep.mp b).2 u fun _ _ e _ => e
        · exact .of_all u fun _ _ e => (b e).elim)
    obtain ⟨i,_,a,b⟩ := (h.and u t).get u
    exact ⟨_,a,b⟩

theorem push_event (m : ModelsZF D) (u : IsMeasure D I U) (hj : J ∈ D)
    (_hf : Fn D f) (h : AE U fun i => f i ∈ J) (hp : Pred D p) :
    AE (push D J U f) p ↔ AE U fun i => p (f i) := by
  constructor
  · rintro ⟨A,a,b⟩
    exact AE.mono (mem_sep.mp a).2 u fun _ _ k => b _ k
  · intro t
    apply AE.of_sep (I := J)
    apply (push_iff (mem_powers.mpr ⟨Rel.sep m hj hp,sep_subset⟩)).mpr
    exact (h.and u t).mono u fun _ _ k => mem_sep.mpr k

theorem agree (_m : ModelsZF D) (u : IsMeasure D I U) (v : IsMeasure D I V)
    (h : U ⊆ V) : U = V := by
  ext A
  refine ⟨fun a => h a,fun a => ?_⟩
  exact (u.decides _ (v.onAlgebra a)).resolve_right fun b => v.excludes a (h b)

def point (D I i : Z) := (powers D I).sep fun A => i ∈ A

theorem point_measure (m : ModelsZF D) (hi : I ∈ D) (a : i ∈ I) :
    IsMeasure D I (point D I i) := by
  have b := m.trans _ hi a
  have old : point D I i ∈ D := by
    unfold point
    apply Rel.sep m (m.power _ hi)
    model
  apply from_tests m hi old sep_subset
  · intro A ha
    by_cases k : i ∈ A
    · exact .inl (mem_sep.mpr ⟨ha,k⟩)
    exact .inr (mem_sep.mpr ⟨mem_powers.mpr ⟨m.difference hi (mem_powers.mp ha).1,
      fun _ t => (mem_sdiff.mp t).1⟩,mem_sdiff.mpr ⟨a,k⟩⟩)
  · exact fun _ _ => ⟨_,a,fun _ _ e => (mem_sep.mp e).2⟩

theorem point_event (m : ModelsZF D) (hi : I ∈ D) (a : i ∈ I) :
    AE (point D I i) p ↔ p i := by
  have e := m.trans _ hi a
  have sing : ({i} : Z) ∈ point D I i := by
    refine mem_sep.mpr ⟨mem_powers.mpr ⟨by simpa using m.pair i e i e,?_⟩,by simp⟩
    exact fun _ k => (mem_singleton.mp k).symm ▸ a
  exact ⟨fun ⟨_,b,c⟩ => c _ (mem_sep.mp b).2,
    fun h => ⟨_,sing,fun _ k => (mem_singleton.mp k).symm ▸ h⟩⟩

def Principal (D I U : Z) := ∃ i ∈ I, U = point D I i

theorem principal_of_singleton (m : ModelsZF D) (u : IsMeasure D I U)
    (a : ({i} : Z) ∈ U) : Principal D I U := by
  have e := (u.parts a).2 (show i ∈ ({i} : Z) by simp)
  refine ⟨_,e,agree m u (point_measure m (dom u) e) ?_⟩
  intro A k
  obtain ⟨x,_,r,t⟩ := u.somewhere a k
  exact mem_sep.mpr ⟨u.onAlgebra k,mem_singleton.mp r ▸ t⟩

def Projects (D I J U V : Z) (p : Z → Z) :=
  graphOn J p ∈ D ∧ (∀ t ∈ J, p t ∈ I) ∧ push D I V p = U


end
end UniversalDet.Boundary

