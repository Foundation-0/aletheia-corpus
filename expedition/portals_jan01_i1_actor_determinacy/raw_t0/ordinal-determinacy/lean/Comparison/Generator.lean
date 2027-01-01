import Comparison.Closure
import UniversalDet.GroundBounds

/-! Internal generators of the quasi-club filter. A generator can
name any internally countable set K of constants. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing
variable {K W : Z}

theorem close (m : ModelsZF D) (dc : DC D) (hy : Y ∈ D)
    (h : K ∈ CountableIn D Y) : ∃ H ∈ CountableIn D Y, K ⊆ H ∧ Closed Y H := by
  let C := CountableIn D Y
  have hc := countable_in m hy
  let E := filterPairs (prod C C) (Extends Y)
  have he : E ∈ D := by
    have code : Expressible (fun _ (v : Option (Option (Option (Fin 1))) → Z) =>
        Extends (v (some (some (some 0)))) (v (some none)) (v none)) := by
      unfold Extends Answers Adjoins
      firstOrder
    obtain ⟨φ,t⟩ := code
    have w : InModel D ![Y] := by intro i; fin_cases i; exact hy
    have bnd := m.product hc hc
    apply m.filter bnd _ _ w φ
    intro x hx y hy' z hz
    exact t D m.trans _ _ (((w.cons (m.trans _ bnd hz)).cons hx).cons hy')
  have tot (A : Z) (ha : A ∈ C) : ∃ B ∈ C, pair A B ∈ E := by
    obtain ⟨B,hb,k⟩ := enlarge m dc hy ha
    exact ⟨B,hb,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨ha,hb⟩,k⟩⟩
  obtain ⟨p,hp,first,step⟩ := dc _ hc _ he tot ⟨K,h⟩
  let H := ⋃₀ ZFSet.range (fun n => (p n).val)
  have small : H ∈ CountableIn D Y :=
    union_small m dc hy (range_small m hc hp (fun n => (p n).property))
  have part (n : ℕ) : (p n).val ⊆ H :=
    fun _ k => mem_sUnion.mpr ⟨_,mem_range.mpr ⟨n,rfl⟩,k⟩
  have next (n : ℕ) : Extends Y (p n).val (p (n+1)).val := (pair_filterPairs.mp (step n)).2
  have mono {i j : ℕ} (le : i ≤ j) : (p i).val ⊆ (p j).val := by
    induction le with
    | refl => exact fun _ e => e
    | step _ ih => exact fun _ e => (next _).1 _ (ih e)
  have atStage {x : Z} (hx : x ∈ H) : ∃ n, x ∈ (p n).val := by
    obtain ⟨a,ha,k⟩ := mem_sUnion.mp hx
    obtain ⟨n,rfl⟩ := mem_range.mp ha
    exact ⟨n,k⟩
  refine ⟨H,small,by simpa only [first] using part 0,?_⟩
  intro x hx y hy'
  obtain ⟨i,a⟩ := atStage hx
  obtain ⟨j,b⟩ := atStage hy'
  have k := (next (max i j)).2 x (mono (le_max_left _ _) a) y (mono (le_max_right _ _) b)
  refine ⟨fun _ t e => part _ (k.1 _ t e),fun _ t e => part _ (k.2.1 _ t e),?_⟩
  intro ask
  obtain ⟨z,hz,t⟩ := k.2.2 ask
  exact ⟨_,part _ hz,t⟩

def SmallSet (D w Y K : Z) :=
  (∀ x ∈ K, x ∈ Y) ∧ ((¬ ∃ z ∈ K, z = z) ∨
    ∃ f ∈ D, IsFunc w K f ∧ ∀ z ∈ K, ∃ i ∈ w, pair i z ∈ f)

theorem small_iff : K ∈ CountableIn D Y ↔ K ∈ D ∧ SmallSet D omegaZ Y K := by
  unfold CountableIn SmallSet
  rw [mem_sep,mem_inter,mem_powerset]
  exact ⟨fun k => ⟨k.1.2,fun _ e => k.1.1 e,k.2⟩,
    fun k => ⟨⟨fun _ e => k.2.1 _ e,k.1⟩,k.2.2⟩⟩

def Generates (D w X A Y K : Z) :=
  BaseTrans Y ∧ (∀ x ∈ X, x ∈ Y) ∧ SmallSet D w Y K ∧
  ∀ H ∈ D, SmallSet D w Y H → (∀ x ∈ K, x ∈ H) → Closed Y H → ∃ s ∈ A, Slice H X s

def Large (D w X A : Z) := ∃ Y ∈ D, ∃ K ∈ D, Generates D w X A Y K

def quasi (D X : Z) := (powers D (CountableIn D X)).sep (Large D omegaZ X)

theorem large_code {α : Type} (w x a : α) :
    Expressible (fun V v => Large V (v w) (v x) (v a)) := by
  unfold Large Generates BaseTrans SmallSet Closed Answers Adjoins Slice
  firstOrder

theorem quasi_mem (m : ModelsZF D) (hx : X ∈ D) : quasi D X ∈ D :=
  (large_code (α := Option (Fin 2)) (some 0) (some 1) none).sep m
    (m.power _ (countable_in m hx)) ![omegaZ,X] (by intro i; fin_cases i; exact m.omega_mem; exact hx)

theorem quasi_iff : A ∈ quasi D X ↔ A ∈ powers D (CountableIn D X) ∧
    ∃ Y ∈ D, Y.IsTransitive ∧ X ⊆ Y ∧ ∃ K ∈ CountableIn D Y,
      ∀ H ∈ CountableIn D Y, K ⊆ H → Closed Y H → H ∩ X ∈ A := by
  constructor
  · intro h
    obtain ⟨ha,Y,hy,K,hk,t,s,p,q⟩ := mem_sep.mp h
    refine ⟨ha,Y,hy,fun x e _ l => t x e _ l,fun _ e => s _ e,
      K,small_iff.mpr ⟨hk,p⟩,?_⟩
    intro H hH inc c
    obtain ⟨hm,u⟩ := small_iff.mp hH
    obtain ⟨z,hz,l⟩ := q H hm u (fun _ e => inc e) c
    exact slice_iff.mp l ▸ hz
  · rintro ⟨ha,Y,hy,t,s,K,hk,p⟩
    obtain ⟨k,u⟩ := small_iff.mp hk
    refine mem_sep.mpr ⟨ha,Y,hy,K,k,fun _ e _ l => t _ e l,fun _ e => s e,u,?_⟩
    intro H hm q inc c
    exact ⟨_,p H (small_iff.mpr ⟨hm,q⟩) (fun _ e => inc _ e) c,slice_iff.mpr rfl⟩

theorem proper (m : ModelsZF D) (dc : DC D) (h : A ∈ quasi D X) : A.Nonempty := by
  obtain ⟨_,Y,hy,_,_,K,hk,p⟩ := quasi_iff.mp h
  obtain ⟨H,hh,s,c⟩ := close m dc hy hk
  exact ⟨_,p H hh s c⟩

theorem trace_small (m : ModelsZF D) (hx : X ∈ D) (h : H ∈ CountableIn D Y) :
    H ∩ X ∈ CountableIn D X :=
  subset_count m h (m.intersection (countable_parts h).1 hx)
    (fun _ k => (mem_inter.mp k).1) (fun _ k => (mem_inter.mp k).2)

theorem trace_restrict (h : X ⊆ Y) (H : Z) : H ∩ Y ∩ X = H ∩ X := by
  ext x
  simp only [mem_inter]
  exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,h t.2⟩,t.2⟩⟩

end
end UniversalDet.TA
