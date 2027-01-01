import Continuum.LabelFixed
namespace V3Reflection
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
open CanonicalContinuum CanonicalContinuum.Labels
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "W₀" => omegaZ
local notation "Ω₀" => Ordinal.omega0
local notation "T₀" => Fixed M x

theorem own (a : x ∈ M) : Def M (Params {x}) x :=
  parameter a (.inr (mem_singleton.mpr rfl))

theorem fixedZF (m : ModelsZF M) (i : x ∈ M) : ModelsZF T₀ :=
  Parameters.model m ((own i).singleton m)

/-- Choice for a fixed graph parameter, not requiring the graph itself to be a set of ordinals. -/
theorem fixedZFC (m : ModelsZF M) (i : x ∈ M) : ModelsZFC T₀ := by
  have v := fixedZF m i
  refine ⟨v,?_⟩
  intro A a h
  let F := filterPairs (prod A (⋃₀ A)) (Pick M x)
  have b := v.union _ a
  have q : F ⊆ prod A (⋃₀ A) := by unfold F filterPairs; exact sep_subset
  have r : Def M (Params {x}) F := Parameters.pairs m (Parameters.definable m a)
    (Parameters.definable m b)
    ((Pred.of_code m (pick_code none (some none) (some (some ())))).fix (own i))
  have e : F ∈ T₀ := Parameters.introduce m (m.sing i) r
    (fun _ j => v.trans _ (v.product a b) (q j))
  refine ⟨F,e,isFunc_iff.mpr ⟨q,?_,?_⟩,fun _ _ _ k => (pair_filterPairs.mp k).2.1⟩
  · exact fun _ _ _ p t => pick_unique m (pair_filterPairs.mp p).2 (pair_filterPairs.mp t).2
  intro y j
  obtain ⟨z,p⟩ := pick_exists m i (v.trans _ a j) (h y j)
  have l := mem_sUnion_of_mem p.1 j
  exact ⟨_,l,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨j,l⟩,p⟩⟩

theorem substitute (h : Def M (Params {y}) A) (d : Def M (Params {x}) y) :
    Def M (Params {x}) A := by
  apply h.compose
  rintro _ i (o|k)
  · exact parameter i (.inl o)
  obtain rfl := mem_singleton.mp k
  exact d

theorem mono (m : ModelsZF M) (d : Def M (Params {x}) y) : Fixed M y ⊆ T₀ := by
  intro a i
  obtain ⟨B,h,b,e,f⟩ := (Parameters.hereditary_iff m).mp i
  exact (Parameters.hereditary_iff m).mpr ⟨_,h,b,e,fun _ j => substitute (f _ j) d⟩

theorem word : y ∈ sequences M K ↔ y ∈ M ∧ IsFunc W₀ K y := by
  rw [sequences,mem_sep,mem_inter,mem_powerset]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.1,h.1⟩,h.2⟩⟩

theorem graph_iff (m : ModelsZF M) (i : x ∈ M) (k : K ∈ M) (o : K.IsOrdinal)
    (h : IsFunc W₀ K y) : y ∈ T₀ ↔ Def M (Params {x}) y := by
  refine ⟨Parameters.definable m,fun d => Parameters.introduce m (m.sing i) d ?_⟩
  have t := fixedZF m i
  exact fun _ j => t.trans _ (t.product t.omega_mem (Parameters.ord_mem m k o)) (h.1 j)

theorem generator (m : ModelsZF M) (k : K ∈ M) (o : K.IsOrdinal)
    (i : x ∈ sequences M K) : x ∈ sequences T₀ K := by
  obtain ⟨a,b⟩ := word.mp i
  exact word.mpr ⟨(graph_iff m a k o b).mpr (own a),b⟩

def rows (M x : Z) := sequences (Fixed M x) W₀
def reals (M : Z) := sequences M W₀

theorem rows_mem (m : ModelsZF M) (a : x ∈ M) : rows M x ∈ T₀ :=
  sequences_in (fixedZF m a) (fixedZF m a).omega_mem

theorem rows_sub : rows M x ⊆ T₀ := fun _ h => (word.mp h).1

theorem rows_self (m : ModelsZF M) (a : x ∈ reals M) : x ∈ rows M x :=
  generator m m.omega_mem (isOrdinal_toZFSet _) a

theorem rows_iff (m : ModelsZF M) (a : x ∈ M) (b : y ∈ reals M) :
    y ∈ rows M x ↔ Def M (Params {x}) y := by
  unfold rows
  rw [word,and_iff_left (word.mp b).2]
  exact graph_iff m a m.omega_mem (isOrdinal_toZFSet _) (word.mp b).2

theorem same (m : ModelsZF M) (i : x ∈ reals M) (j : y ∈ reals M)
    (r : rows M x = rows M y) : Fixed M x = Fixed M y := by
  apply ZFSet.ext
  intro z
  have ax : x ∈ rows M y := r ▸ rows_self m i
  have ay : y ∈ rows M x := r.symm ▸ rows_self m j
  exact ⟨fun b => mono m (Parameters.definable m (rows_sub ax)) b,
    fun b => mono m (Parameters.definable m (rows_sub ay)) b⟩

theorem criterion (m : ModelsZF M) (i : x ∈ reals M) (j : y ∈ reals M) :
    rows M x = rows M y ↔ x ∈ rows M y ∧ y ∈ rows M x := by
  refine ⟨fun h => ⟨h ▸ rows_self m i,h.symm ▸ rows_self m j⟩,?_⟩
  rintro ⟨a,b⟩
  have h : Fixed M x = Fixed M y := ZFSet.ext fun _ =>
    ⟨fun e => mono m (Parameters.definable m (rows_sub a)) e,
     fun e => mono m (Parameters.definable m (rows_sub b)) e⟩
  exact congrArg (sequences · W₀) h

def family (M Y : Z) := (space M Y).sep fun A => Def M (Params {Y}) A

theorem family_iff : A ∈ family M Y ↔ A ⊆ Y ∧ Def M (Params {Y}) A := by
  rw [family,mem_sep,in_space]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2⟩⟩

theorem family_sub (m : ModelsZF M) (a : x ∈ M) (b : Y ∈ T₀) :
    family M Y ⊆ T₀ := by
  intro A h
  obtain ⟨u,d⟩ := family_iff.mp h
  exact Parameters.introduce m (m.sing a) (substitute d (Parameters.definable m b))
    (fun _ j => Parameters.trans m _ b (u j))


end
end V3Reflection
