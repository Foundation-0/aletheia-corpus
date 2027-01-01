import Boundary.Canonical
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}


/-- The five clauses in order. The only imported facts of
determinacy are the category facts and Martin's cone dichotomy. -/
theorem martin_boundary (cat : CategoryUnion) (pet : CategoryDifference) (cone : ConeTheorem)
    (m : ModelsZF D) (ad : AD D) (o : Wellorderable D I) (u : IsMeasure D I U) :
    IsMeasure D (degrees D) (martin D) ∧
    Criterion D I U (Cantor D) (degrees D) (martin D) :=
  ⟨martin_measure cone D m ad,martin_criterion cat pet oracle_coding (martin_measure cone) m ad o u⟩

theorem ordinal_boundary (cat : CategoryUnion) (pet : CategoryDifference) (cone : ConeTheorem)
    (m : ModelsZF D) (ad : AD D) {K : Z} (k : Theta D K)
    (l : I ∈ K) (u : IsMeasure D I U) (np : ¬ Principal D I U) :
    ¬ Square D I (degrees D) U (martin D) ∧
    ¬ ProductTest D I (degrees D) U (martin D) ∧
    ∀ V, FineMeasure D (Cantor D) V → ¬ Square D I (CountableIn D (Cantor D)) U V := by
  have h := below_theta cat pet oracle_coding (martin_measure cone) m ad k l u np
  exact ⟨h,fun t => h (square_of_test m u (martin_measure cone D m ad) t),
    fun _ => fine_below cat pet m ad k l u np⟩

theorem club_boundary (cat : CategoryUnion) (pet : CategoryDifference) (cone : ConeTheorem)
    (sacks : Sacks) (sol : Solovay) (m : ModelsZF D) (ad : AD D) {K : Z} (k : OmegaOne D K) :
    let U := clubFilter D K
    let V := martin D
    let J := degrees D
    let p := ck D K
    let hp := ck_fn m k
    IsMeasure D K U ∧ RegressiveNormal D K U ∧ ¬ Principal D K U ∧ IsMeasure D J V ∧
    Projects D K J U V p ∧
    (∀ a b : Unary D, (Same U a b ↔ Same V (pre a hp) (pre b hp)) ∧
      (Belongs U a b ↔ Belongs V (pre a hp) (pre b hp))) ∧
    (∀ x (h : x ∈ D), Same V (pre (Unary.ground h) hp) (Unary.ground h)) ∧
    ¬ Square D K J U V ∧ ¬ ProductTest D K J U V ∧ ¬ InternalFactor K J U V hp := by
  have mt := martin_measure cone
  obtain ⟨u,r,f,t,no⟩ := club_separation cat pet oracle_coding mt sacks sol m ad k
  obtain ⟨h,w⟩ := club_factor sacks sol mt m ad k
  exact ⟨u,r,f,mt D m ad,t,h,w,no,fun a => no (square_of_test m u (mt D m ad) a),
    fun e => no e.square⟩

theorem support_boundary (cat : CategoryUnion) (pet : CategoryDifference)
    (cone : ConeTheorem) (sol : Solovay) (m : ModelsZF D) (ad : AD D) :
    ¬ RealUA D ∧ ¬ ArbitraryUA D :=
  ⟨no_real_ua cat pet oracle_coding (martin_measure cone) sol m ad,
    no_arbitrary_ua cat pet oracle_coding (martin_measure cone) sol m ad⟩

theorem lr_boundary (gold : Goldberg420) (cat : CategoryUnion) (pet : CategoryDifference)
    (cone : ConeTheorem) (sol : Solovay) {W : Z} (zfc : ModelsZFC W) (lr : IsLR W D) (ad : AD D) :
    OrdinalUA D ∧ ¬ RealUA D ∧ ¬ ArbitraryUA D :=
  lr_separation gold cat pet oracle_coding (martin_measure cone) sol zfc lr ad

/-- Explicit conditional conjunction with any positive result on ordinals.
The second conjunct does not depend on the first. -/
theorem coexistence (m : ModelsZF D) (dc : Forcing.DC D) (ta : Weak.Universal D)
    (ua : OrdinalUA D) :
    OrdinalUA D ∧ ∃ K, OmegaOne D K ∧ Fn D (level D K) ∧
      Fn D (fun i => quasi D (level D K i)) ∧
      (∀ i ∈ D, i.IsOrdinal → graphOn i (fun j => pair (level D K j) (quasi D (level D K j))) ∈ D ∧
        ∀ j ∈ i, towerPair D (level D K j) (level D K i)) ∧
      (∀ X ∈ D, X.IsOrdinal → ∃ i ∈ D, i.IsOrdinal ∧ X ∈ level D K i) := by
  obtain ⟨K,k,l,h,r,c⟩ := proper_class m dc ta
  exact ⟨ua,_,k,l,h,fun i e o => ⟨(r i e o).1,
    fun j a => pair_failure m dc ta k e o a⟩,c⟩


end
end UniversalDet.Boundary

