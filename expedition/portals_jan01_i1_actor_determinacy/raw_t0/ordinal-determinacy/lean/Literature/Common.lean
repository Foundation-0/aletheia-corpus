import Literature.Bound

/-! The image of the actual supremum is already enough for the
common real support obstruction. No club identification is used here. -/
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}

def omegaPush (D K : Z) := Boundary.push D K (martin D) (ck D K)

theorem martin (m : ModelsZF D) (ad : AD D) :
    IsMeasure D (degrees D) (Boundary.martin D) := martin_measure Stronger.Cone.proved D m ad

theorem high (m : ModelsZF D) (ad : AD D) (k : OmegaOne D K) (h : i ∈ K) :
    AE (Boundary.martin D) fun d => i ∈ ck D K d := by
  obtain ⟨z,b,t⟩ := has_code m (k.ord.mem (k.next m h)) (k.small _ (k.next m h))
  have v := martin m ad
  exact (martin_fine m v b).mono v fun _ _ e =>
    (ck_iff m k).mpr ⟨_,k.next m h,mem_insert _ _,_,e,t⟩

theorem pushed (m : ModelsZF D) (ad : AD D) (k : OmegaOne D K) :
    IsMeasure D K (omegaPush D K) ∧ ¬ Principal D K (omegaPush D K) ∧
      Boundary.Projects D K (degrees D) (omegaPush D K) (Boundary.martin D) (ck D K) := by
  have v := martin m ad
  have f := ck_fn m k
  have all (s : Z) (a : s ∈ degrees D) := ck_total m ad k a
  have u := push_measure m v k.old f (AE.of_all v all)
  refine ⟨u,?_,graph_mem m (dom v) f,all,rfl⟩
  rintro ⟨i,h,e⟩
  have hi := m.trans _ k.old h
  have b : AE (omegaPush D K) (fun z => i ∈ z) :=
    (push_event m v k.old f (AE.of_all v all) (by model)).mpr (high m ad k h)
  rw [e] at b
  exact mem_irrefl _ ((point_event (p := fun z => i ∈ z) m k.old h).mp b)

def Obstruction (D K U : Z) :=
  IsMeasure D K U ∧ ¬ Principal D K U ∧ IsMeasure D (degrees D) (Boundary.martin D) ∧
    Boundary.Projects D K (degrees D) U (Boundary.martin D) (ck D K) ∧
    ¬ Boundary.Square D K (degrees D) U (Boundary.martin D) ∧
    ¬ ProductTest D K (degrees D) U (Boundary.martin D) ∧
    ImageOf D (Cantor D) (K ∪ degrees D) ∧ Joined D K (degrees D) U (Boundary.martin D) ∧
    ∃ hp : Fn D (ck D K),
      (∀ a b : Unary D, (Same U a b ↔ Same (Boundary.martin D) (pre a hp) (pre b hp)) ∧
        (Boundary.Belongs U a b ↔ Boundary.Belongs (Boundary.martin D) (pre a hp) (pre b hp))) ∧
      (∀ x (h : x ∈ D), Same (Boundary.martin D) (pre (Unary.ground h) hp) (Unary.ground h)) ∧
      ¬ InternalFactor K (degrees D) U (Boundary.martin D) hp

theorem obstruction (m : ModelsZF D) (ad : AD D) (k : OmegaOne D K) :
    Obstruction D K (omegaPush D K) := by
  obtain ⟨u,n,p⟩ := pushed m ad k
  have v := martin m ad
  have img := omega_image m k
  have fail := real_image_failure Stronger.Category.union Stronger.Category.difference
    oracle_coding (martin_measure Stronger.Cone.proved) m ad (.ordinal m k.old k.ord) u img n
  obtain ⟨b,c⟩ := Boundary.factor m u v (ck_fn m k) p
  exact ⟨u,n,v,p,fail,fun t => fail (square_of_test m u v t),
    image_union m img (degree_image oracle_coding m),joined m u v fail,
    ck_fn m k,b,c,fun h => fail h.square⟩

theorem commonreal (m : ModelsZF D) (ad : AD D) :
    (∃ K, OmegaOne D K ∧ Obstruction D K (omegaPush D K)) ∧
    ¬ RealUA D ∧ ¬ ArbitraryUA D := by
  obtain ⟨K,k⟩ := first_uncountable m
  have o := obstruction m ad k
  have fail := one_support m o.1 o.2.2.1 (omega_image m k) (degree_image oracle_coding m)
    o.2.2.2.2.1
  exact ⟨⟨_,k,o⟩,fail,fun ua => fail fun _ h _ => ua _ h⟩

theorem relative_negative (_w : ModelsZFC X) (lr : IsLR X D) (ad : AD D) :
    ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D := by
  have h := commonreal lr.1.1 ad
  exact ⟨h.2.1,h.2.2,Stronger.martin_part lr.1.1 ad⟩

end
end UniversalDet.Literature
