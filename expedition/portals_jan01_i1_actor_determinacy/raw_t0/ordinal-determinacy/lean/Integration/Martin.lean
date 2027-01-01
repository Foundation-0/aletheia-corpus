import Integration.Transfer

/-! Analytic inputs are confined to this branch. Each published
hypothesis occurs explicitly in the statements where it is used. -/
namespace UniversalDet.Integration
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure Forcing TA Boundary
variable {D I J U V X Y K W F G R i j : Z}


def MartinPart (D : Z) :=
  IsMeasure D (degrees D) (martin D) ∧
  (∀ I U, Wellorderable D I → IsMeasure D I U →
    Criterion D I U (Cantor D) (degrees D) (martin D) ∧
    (∀ V, FineMeasure D (Cantor D) V →
      Criterion D I U (Cantor D) (CountableIn D (Cantor D)) V ∧
      (Boundary.Square D I (degrees D) U (martin D) ↔
       Boundary.Square D I (CountableIn D (Cantor D)) U V))) ∧
  ∃ K, Theta D K ∧ ∀ I ∈ K, ∀ U, IsMeasure D I U → ¬ Principal D I U →
    ¬ Boundary.Square D I (degrees D) U (martin D) ∧
    ¬ ProductTest D I (degrees D) U (martin D) ∧
    ∀ V, FineMeasure D (Cantor D) V → ¬ Boundary.Square D I (CountableIn D (Cantor D)) U V

theorem martin_part (m : ModelsZF D) (a : Boundary.AD D) (cu : CategoryUnion)
    (cd : CategoryDifference) (c : ConeTheorem) : MartinPart D := by
  obtain ⟨K,k,_⟩ := theta_exists m
  refine ⟨martin_measure c D m a,?_,K,k,fun _ l _ => ordinal_boundary cu cd c m a k l⟩
  intro I U o u
  have p := (martin_boundary cu cd c m a o u).2
  refine ⟨p,?_⟩
  intro V v
  have q := fine_criterion cu cd m a o u v
  exact ⟨q,(p.1.trans p.2.1).trans (q.1.trans q.2.1).symm⟩

def ClubPart (D : Z) :=
  ∃ K, OmegaOne D K ∧
    let U := clubFilter D K
    let V := martin D
    let J := degrees D
    let p := ck D K
    IsMeasure D K U ∧ RegressiveNormal D K U ∧ ¬ Principal D K U ∧ IsMeasure D J V ∧
    Boundary.Projects D K J U V p ∧ ¬ Boundary.Square D K J U V ∧ ¬ ProductTest D K J U V ∧
    ∃ hp : Fn D p,
      (∀ a b : Unary D, (Same U a b ↔ Same V (pre a hp) (pre b hp)) ∧
        (Boundary.Belongs U a b ↔ Boundary.Belongs V (pre a hp) (pre b hp))) ∧
      (∀ x (h : x ∈ D), Same V (pre (Unary.ground h) hp) (Unary.ground h)) ∧
      ¬ InternalFactor K J U V hp

theorem projection (m : ModelsZF D) (a : Boundary.AD D)
    (cu : CategoryUnion) (cd : CategoryDifference) (c : ConeTheorem)
    (s : Sacks) (z : Solovay) : ClubPart D := by
  obtain ⟨K,k⟩ := first_uncountable m
  obtain ⟨u,r,b,v,p,e,f,h,t,l⟩ := club_boundary cu cd c s z m a k
  exact ⟨K,k,u,r,b,v,p,h,t,ck_fn m k,e,f,l⟩

/-- Under TA the ordinal measure can instead be obtained by taking
the height of a quasi-club sample. This avoids both cone and club
inputs for the real-image failure with the fine measure. -/
theorem fine_failure (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (cu : CategoryUnion) (cd : CategoryDifference) :
    (∃ K, OmegaOne D K ∧ ∃ U, IsMeasure D K U ∧ ¬ Principal D K U ∧
      ¬ Boundary.Square D K (CountableIn D (Cantor D)) U (quasi D (Cantor D))) ∧
    ¬ RealUA D := by
  obtain ⟨K,k⟩ := first_uncountable m
  have hx := k.old
  have v := quasi_ultra m dc ta hx
  have maps : AE (quasi D K) (fun x => height K x ∈ K) :=
    AE.of_all v.measure (fun _ => k.height_map m dc)
  have h : Fn D (height K) := by unfold height; model
  have u := push_measure m v.measure hx h maps
  have np : ¬ Principal D K (push D K (quasi D K) (height K)) := by
    rintro ⟨x,a,e⟩
    have b := m.trans _ hx a
    apply height_free m dc k (fun _ t => t) v
    refine ⟨x,(push_event (p := fun y => y = x) m v.measure hx h maps (by model)).mp ?_⟩
    rw [e]
    exact (point_event m hx a).mpr rfl
  have ord := Wellorderable.ordinal m hx k.ord
  have img := omega_image m k
  have no := fun t => np (((ta_criterion cu cd m dc ta ord u).2.1.mp
    ((ta_criterion cu cd m dc ta ord u).1.mp t)).principal m u (cantor_mem m) img)
  exact ⟨⟨_,k,_,u,np,no⟩,one_support m u (quasi_ultra m dc ta (cantor_mem m)).measure
    img (countable_image m) no⟩

theorem relative (w : ModelsZFC W) (lr : IsLR W D) (a : Boundary.AD D)
    (g : Goldberg420) (cu : CategoryUnion) (cd : CategoryDifference)
    (c : ConeTheorem) (z : Solovay) :
    TA.UA D ∧ OrdinalUA D ∧ ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D := by
  obtain ⟨p,b,d⟩ := lr_boundary g cu cd c z w lr a
  exact ⟨(ordinal_iff lr.1.1).mpr p,p,b,d,martin_part lr.1.1 a cu cd c⟩

variable {Ω : Cardinal.{0}}

theorem Joint.analytic (r : Joint Ω D K W) (cu : CategoryUnion) (cd : CategoryDifference)
    (c : ConeTheorem) (s : Sacks) (z : Solovay) :
    Core D ∧ MartinPart D ∧ ClubPart D ∧ ¬ RealUA D :=
  ⟨r.comparisons,martin_part r.zf r.ad cu cd c,projection r.zf r.ad cu cd c s z,
   (fine_failure r.zf r.dc r.ta cu cd).2⟩

/-- The full optional application keeps the very same exterior. -/
theorem complete (v : Vopenka Ω) (h : Foundations.Berkeley.TowerTheorem)
    (n : ∀ M : Z, ModelsZFC M → ∀ κ : Ord, ExtendibleIn M κ → Foundations.OneSide M κ)
    (b : ∀ W, Cover37 W) (t : ∀ W, TA.Application.Hamkins39 W)
    (cu : CategoryUnion) (cd : CategoryDifference) (c : ConeTheorem) (s : Sacks) (z : Solovay) :
    ∃ D K W, Joint Ω D K W ∧ UnboundedExtendibles D ∧
      Core D ∧ MartinPart D ∧ ClubPart D ∧ ¬ RealUA D := by
  obtain ⟨D,K,W,r⟩ := joint v h n
  exact ⟨D,K,W,r,(r.transfer (b W) (t W)).1,r.analytic cu cd c s z⟩

end
end UniversalDet.Integration
