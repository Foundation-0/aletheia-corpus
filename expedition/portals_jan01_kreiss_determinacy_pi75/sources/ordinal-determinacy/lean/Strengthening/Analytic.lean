import Category.Consequences
import Cone.Result
import Integration.Martin

namespace UniversalDet.Stronger
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D I U V W : Z}

theorem martin_part (m : ModelsZF D) (a : AD D) : MartinPart D :=
  Integration.martin_part m a Category.union Category.difference Cone.proved

theorem fine_criterion (m : ModelsZF D) (a : AD D) (o : Wellorderable D I)
    (u : IsMeasure D I U) (v : FineMeasure D (Cantor D) V) :
    Criterion D I U (Cantor D) (CountableIn D (Cantor D)) V :=
  Boundary.fine_criterion Category.union Category.difference m a o u v

theorem fine_failure (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D) :
    (∃ K, OmegaOne D K ∧ ∃ U, IsMeasure D K U ∧ ¬ Principal D K U ∧
      ¬ Boundary.Square D K (CountableIn D (Cantor D)) U (quasi D (Cantor D))) ∧
    ¬ RealUA D :=
  Integration.fine_failure m dc ta Category.union Category.difference

/-- Both enlarged measures live on the very same internal real image.
The obstruction already rules out the variable product test. -/
def ExampleOnReals (D : Z) : Prop :=
  ∃ K, OmegaOne D K ∧ ∃ U, U = Boundary.push D K (quasi D K) (height K) ∧
    IsMeasure D K U ∧ ¬ Principal D K U ∧
    let J := CountableIn D (Cantor D)
    let V := quasi D (Cantor D)
    FineMeasure D (Cantor D) V ∧ ¬ Boundary.Square D K J U V ∧
      ¬ ProductTest D K J U V ∧ ImageOf D (Cantor D) (K ∪ J) ∧ Joined D K J U V

theorem example_on_reals (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D) :
    ExampleOnReals D := by
  -- Expose the precise witness constructed in Integration.fine_failure.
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
  have no := fun t => np (((ta_criterion Category.union Category.difference m dc ta ord u).2.1.mp
    ((ta_criterion Category.union Category.difference m dc ta ord u).1.mp t)).principal m u (cantor_mem m) img)
  have q := quasi_ultra m dc ta (cantor_mem m)
  exact ⟨K,k,_,rfl,u,np,q,no,fun h => no (square_of_test m u q.measure h),
    image_union m img (countable_image m),joined m u q.measure no⟩

/-- The projection and relative applications have distinct remaining inputs. -/
theorem club (m : ModelsZF D) (a : AD D) (s : Sacks) (z : Solovay) : ClubPart D :=
  Integration.projection m a Category.union Category.difference Cone.proved s z

theorem relative (w : ModelsZFC W) (lr : IsLR W D) (a : AD D)
    (g : Goldberg420) (z : Solovay) :
    TA.UA D ∧ OrdinalUA D ∧ ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D :=
  Integration.relative w lr a g Category.union Category.difference Cone.proved z

end
end UniversalDet.Stronger
