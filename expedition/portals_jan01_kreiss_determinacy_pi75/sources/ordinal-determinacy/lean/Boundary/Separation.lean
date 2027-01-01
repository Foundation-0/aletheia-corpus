import Boundary.Theta
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}


def ArbitraryUA (D : Z) :=
  ∀ X ∈ D, ∀ U V, IsMeasure D X U → IsMeasure D X V → Square D X X U V

theorem no_real_ua (cat : CategoryUnion) (pet : CategoryDifference)
    (code : OracleCoding) (mt : MartinTheorem) (sol : Solovay)
    (m : ModelsZF D) (ad : AD D) : ¬ RealUA D := by
  obtain ⟨K,k⟩ := first_uncountable m
  have u := (sol D m ad K k).1
  have p := omega_image m k
  exact one_support m u (mt D m ad) p (degree_image code m)
    (real_image_failure cat pet code mt m ad (.ordinal m k.old k.ord) u p (club_free m k))

theorem no_arbitrary_ua (cat : CategoryUnion) (pet : CategoryDifference)
    (code : OracleCoding) (mt : MartinTheorem) (sol : Solovay)
    (m : ModelsZF D) (ad : AD D) : ¬ ArbitraryUA D :=
  fun ua => no_real_ua cat pet code mt sol m ad fun _ hx _ => ua _ hx

/-- The least transitive ZF inner world containing all ordinals
and all reals of W. This names L(R) by its universal property. -/
def RealInner (W D : Z) :=
  ModelsZF D ∧ D ⊆ W ∧ (∀ i ∈ W, i.IsOrdinal → i ∈ D) ∧ Cantor W ⊆ D
def IsLR (W D : Z) := RealInner W D ∧ ∀ E, RealInner W E → D ⊆ E

theorem lr_unique {W E : Z} (a : IsLR W D) (b : IsLR W E) : D = E :=
  ZFSet.ext fun _ => ⟨fun h => a.2 _ b.1 h,fun h => b.2 _ a.1 h⟩

/-- Goldberg 4.20 and 3.3, restricted throughout to ordinal domains. -/
def Goldberg420 :=
  ∀ W D, ModelsZFC W → IsLR W D → AD D →
    ∀ I ∈ D, I.IsOrdinal → ∀ U V, IsMeasure D I U → IsMeasure D I V → ProductTest D I I U V

theorem lr_separation (gold : Goldberg420) (cat : CategoryUnion) (pet : CategoryDifference)
    (code : OracleCoding) (mt : MartinTheorem) (sol : Solovay)
    {W : Z} (zfc : ModelsZFC W) (lr : IsLR W D) (ad : AD D) :
    OrdinalUA D ∧ ¬ RealUA D ∧ ¬ ArbitraryUA D := by
  have m := lr.1.1
  exact ⟨fun _ a b _ _ u v => square_of_test m u v (gold W D zfc lr ad _ a b _ _ u v),
    no_real_ua cat pet code mt sol m ad,no_arbitrary_ua cat pet code mt sol m ad⟩

theorem club_factor (sacks : Sacks) (sol : Solovay) (mt : MartinTheorem)
    (m : ModelsZF D) (ad : AD D) {K : Z} (k : OmegaOne D K) :
    let hp := ck_fn m k
    (∀ a b : Unary D, (Same (clubFilter D K) a b ↔ Same (martin D) (pre a hp) (pre b hp)) ∧
      (Belongs (clubFilter D K) a b ↔ Belongs (martin D) (pre a hp) (pre b hp))) ∧
    ∀ x (hx : x ∈ D), Same (martin D) (pre (Unary.ground hx) hp) (Unary.ground hx) :=
  factor m (sol D m ad K k).1 (mt D m ad) (ck_fn m k) (club_projection sacks sol mt m ad k)


end
end UniversalDet.Boundary

