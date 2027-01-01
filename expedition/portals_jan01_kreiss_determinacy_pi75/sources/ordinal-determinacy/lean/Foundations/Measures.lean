import Foundations.OrdinalEnumeration

/-! Both clauses of the frozen measure premise from the tower
comparison result already needed in the canonical construction. -/
namespace UniversalDet.Foundations.Berkeley
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {M J C I U : Z} {η : Ord}

theorem ultra_up (d : ModelsZF J) (hc : C ∈ J) (u : Ultra J I C U)
    (cl : ∀ x : Play Z, seqZ x ∈ M → (∀ n, x n ∈ J) → seqZ x ∈ J) : Ultra M I C U where
  onAlgebra := u.onAlgebra
  unit := u.unit
  proper := u.proper
  upward := u.upward
  inter := u.inter
  decides := u.decides
  complete := fun x h k => u.complete x (cl x h (fun n => d.trans _ hc (u.onAlgebra (k n)))) k

theorem enumerate_measures (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (h : TowerTheorem)
    (hi : η.toZFSet ∈ (N M).carrier) (hc : C ∈ (N M).carrier)
    (alg : Algebra (N M).carrier η.toZFSet C) :
    ∃ μ : Ord, μ.toZFSet ∈ (N M).carrier ∧ ∃ B ∈ (N M).carrier, ∃ F ∈ (N M).carrier,
      (∀ U : Z, U ∈ B ↔ U ∈ (N M).carrier ∧ Ultra (N M).carrier η.toZFSet C U) ∧
      Onto μ.toZFSet B F ∧ ∀ i k U : Z, pair i U ∈ F → pair k U ∈ F → i = k := by
  classical
  let J := (N M).carrier
  let B := Point.family J η.toZFSet C
  have b := canonical_of_supply m cnt unb (h _ m cnt unb)
  have d := b.zf
  have hb : B ∈ J := Point.family_in d hi hc
  obtain ⟨δ,lt,s,k,seed⟩ := AtSeed.choose m cnt unb h hc ⟨η,hi,alg⟩ (sub M hc)
  let j := s.images k
  have o := Point.ordinal_image m.1 j (sub M hi) (isOrdinal_toZFSet _)
  have t (U : Z) (hu : U ∈ B) :
      ∃ x, Point.Least (j.map η.toZFSet) (Point.Value j.map C U) x := by
    obtain ⟨u,w⟩ := Point.mem_family.mp hu
    exact Point.least o (Point.on_seed m.1 (sub M hi) (sub M hc) (sub M u)
      (ultra_up d hc w b.closed) s lt k)
  choose! r l using t
  have ord (U : Z) (hu : U ∈ B) : (r U).IsOrdinal := o.mem (l _ hu).1
  have inj (U : Z) (u : U ∈ B) (V : Z) (v : V ∈ B) (e : r U = r V) : U = V := by
    have p := (l U u).2.1
    rw [e] at p
    exact Point.value_unique (Point.mem_family.mp u).2.onAlgebra
      (Point.mem_family.mp v).2.onAlgebra p (l V v).2.1
  obtain ⟨R,hr,eq⟩ := Point.order_in m.1 d (sub M) hi (isOrdinal_toZFSet _) hc hb seed l
  obtain ⟨μ,rμ,F,hf,u,g⟩ := Point.enumerate d hb hr ord inj eq
  exact ⟨μ,rμ,B,hb,F,hf,fun _ => Point.mem_family,u,g⟩

theorem measures (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (h : TowerTheorem) : Measures M (N M).carrier where
  absorb := fun _ hi _ hc _ _ hu u => absorb m cnt unb h hi hc hu u
  enumerate := fun _ hi _ hc alg => enumerate_measures m cnt unb h hi hc alg

theorem measure_literature (h : TowerTheorem) : Measure.Literature N :=
  fun _ m cnt large => measures m cnt (unbounded_supercompacts m.1 large) h

end
end UniversalDet.Foundations.Berkeley
