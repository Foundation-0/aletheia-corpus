import Literature.Realized

namespace VerificationMaster.CutRanks
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Literature.Propagation Literature.Pullback Literature.Pullback.CutTree Classical
variable {W D K L M N N₀ T I J X Y U V F G A B i j k H P Q f g x y z a b q r R E S s t : Z}
set_option maxHeartbeats 1900000

/-- Choice restricted to a subset of the reals suffices for arbitrary
positions of a winning cut tree. -/
def LocalDC (D : Z) : Prop :=
  ∀ S ∈ D, S ⊆ Cantor D → ∀ R ∈ D, (∀ x ∈ S, ∃ y ∈ S, pair x y ∈ R) →
    ∀ a : Letter S, ∃ f : Play (Letter S), playZ f ∈ D ∧ f 0 = a ∧
      ∀ i, pair (f i).val (f (i+1)).val ∈ R

theorem local_dc (w : ModelsZFC W) (lr : IsLR W D) : LocalDC D := by
  intro S h sub R r total a
  have m := lr.1.1
  have idx : ImageOf D (Cantor D) S := by
    apply image_fn m (cantor_mem m) (f := fun x => if x ∈ S then x else a.val)
      (by have b := m.trans _ h a.property; model)
    · intro x _
      split
      · assumption
      exact a.property
    intro y b
    exact ⟨_,sub b,by simp only [b,↓reduceIte]⟩
  exact Reduction.dependent w lr h idx r total a

def residual (K E s : Z) := K.sep fun a => pair s a ∈ E

theorem terminates (m : ModelsZF D) (dc : LocalDC D) (u : IsMeasure D K U)
    (r : R ∈ D) (e : E ∈ D) (g : game D K (Cantor D) (powers D K) omegaZ R E) :
    ∃ s ∈ Cantor D, residual K E s ∈ U ∧
      ∀ t ∈ Cantor D, pair s t ∈ R → residual K E t ∉ U := by
  let Y := (Cantor D).sep fun s => residual K E s ∈ U
  have k := dom u
  have old := u.internal
  have h : Y ∈ D := Rel.sep m (cantor_mem m) (by unfold residual; model)
  obtain ⟨x,l,o⟩ := g.1
  have init : x ∈ Y := mem_sep.mpr ⟨l,u.upward _ u.unit _
    (mem_powers.mpr ⟨(show Fn D (residual K E) by unfold residual; model).val
      (m.trans _ (cantor_mem m) l),sep_subset⟩) (fun _ y => mem_sep.mpr ⟨y,o _ y⟩)⟩
  by_contra! fail
  have step : ∀ s ∈ Y, ∃ t ∈ Y, pair s t ∈ R := by
    intro s a
    obtain ⟨b,c⟩ := mem_sep.mp a
    obtain ⟨t,l,z,q⟩ := fail s b c
    exact ⟨_,mem_sep.mpr ⟨l,q⟩,z⟩
  obtain ⟨p,old,_,next⟩ := dc _ h sep_subset _ r step ⟨_,init⟩
  let q : Play (Letter (Cantor D)) := fun n => ⟨_,(mem_sep.mp (p n).property).1⟩
  have f := play_isFunc q
  have v (n : ℕ) : ev (playZ p) (natZ n) = (p n).val :=
    ev_eq (isFunc_iff.mp (play_isFunc p)).2.1 ((seqZ_apply _ _ _).mpr rfl)
  let Zs (n : Z) := residual K E (ev (playZ p) n)
  have z : Fn D Zs := by unfold Zs residual; model
  have b := im_count m (omega_small m (X := omegaZ) (fun _ a => a)) z
  have on (A : Z) (a : A ∈ im omegaZ Zs) : A ∈ U := by
    obtain ⟨n,l,rfl⟩ := im_iff.mp a
    obtain ⟨n,rfl⟩ := omegaZ_cases l
    rw [show Zs (natZ n) = residual K E (p n).val from congrArg (residual K E) (v n)]
    exact (mem_sep.mp (p n).property).2
  have hs : im omegaZ Zs ∈ traces D K :=
    small_mono b fun _ y => u.onAlgebra (on _ y)
  obtain ⟨A,l,t⟩ := u.common m hs
  obtain ⟨a,y⟩ := u.nonempty l
  apply g.2.2 a ((u.parts l).2 y) _ old f
  intro i hi j _ h s _ w _ d c
  obtain ⟨n,rfl⟩ := omegaZ_cases hi
  obtain rfl := (succ_iff n _).mp h
  have se : s = (p n).val := ((seqZ_apply _ n _).mp d).symm
  have we : w = (p (n+1)).val := ((seqZ_apply _ (n+1) _).mp c).symm
  rw [se,we]
  have b : Zs (natZ n) ∈ im omegaZ Zs := im_iff.mpr ⟨_,natZ_in_omega n,rfl⟩
  have hit := t _ b (on _ b) y
  unfold Zs at hit
  rw [v] at hit
  exact ⟨next n,(mem_sep.mp hit).2⟩

/-- The opposite prediction at a terminal surviving position is the
entire measure, even for multivalued continuation codes. -/
theorem prediction (m : ModelsZF D) (dc : LocalDC D) (u : IsMeasure D K U)
    (r : R ∈ D) (e : E ∈ D) (g : game D K (Cantor D) (powers D K) omegaZ R E) :
    ∃ s ∈ Cantor D, CutTree.picked D K K R E s = U := by
  obtain ⟨s,l,a,no⟩ := terminates m dc u r e g
  have k := dom u
  have mon (t : Z) (h : t ∈ Cantor D) (b : pair s t ∈ R)
      (A : Z) (v : A ∈ U) (d : ∀ x ∈ K, pair s x ∈ E → x ∈ A → pair t x ∈ E) : False := by
    have old := m.trans _ (cantor_mem m) h
    apply no t h b
    apply u.upward _ (u.inter _ a _ v) _
      (mem_powers.mpr ⟨Rel.sep m k (by model),sep_subset⟩)
    intro x c
    obtain ⟨p,q⟩ := mem_inter.mp c
    obtain ⟨z,y⟩ := mem_sep.mp p
    exact mem_sep.mpr ⟨z,d _ z y q⟩
  refine ⟨_,l,?_⟩
  ext A
  rw [CutTree.picked,mem_sep]
  constructor
  · rintro ⟨b,t,h,v,d⟩
    exact (u.decides _ b).resolve_right fun y => mon t h v _ y
      fun x c z q => (d x c).mpr ⟨z,(mem_sdiff.mp q).2⟩
  intro v
  obtain ⟨t,h,b,d⟩ := g.2.1 _ l _ (u.onAlgebra v)
  exact ⟨u.onAlgebra v,t,h,b,d.resolve_left fun y => mon t h b _ v
    fun x c z q => (y x c).mpr ⟨z,q⟩⟩

theorem real_index (m : ModelsZF D) (dc : LocalDC D)
    (k : K ∈ D) (n : K.Nonempty) (g : Available D K) :
    ImageOf D (Cantor D) (measures D K) := by
  obtain ⟨R,r,E,e,q⟩ := g
  obtain ⟨x,h⟩ := n
  have p := point_measure m k h
  have c := cantor_mem m
  have b := m.power _ k
  have a : Fn D (CutTree.picked D K K R E) := by
    unfold CutTree.picked answer other
    model
  let f := fun s => if CutTree.picked D K K R E s ∈ measures D K
    then CutTree.picked D K K R E s else point D K x
  have j : Fn D f := by
    have y := p.internal
    have d := measures_internal m k
    unfold f
    generalize CutTree.picked D K K R E = u at a ⊢
    model
  apply image_fn m c j
  · intro s _
    unfold f
    split
    · assumption
    exact measures_iff.mpr p
  intro U u
  obtain ⟨s,l,v⟩ := prediction m dc (measures_iff.mp u) r e q
  exact ⟨_,l,by simp only [f,v,u,↓reduceIte]⟩

theorem real_index_lr (w : ModelsZFC W) (lr : IsLR W D)
    (k : K ∈ D) (n : K.Nonempty) (g : Available D K) :
    ImageOf D (Cantor D) (measures D K) :=
  real_index lr.1.1 (local_dc w lr) k n g

end
end VerificationMaster.CutRanks
