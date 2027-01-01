import Foundations.ImageTrace

/-! Countable closure from a surjection by an alphabet. Choose a
section in the outer ZFC model. The final image uses only ZF inside
the union. -/
namespace UniversalDet.Foundations.Berkeley
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Iteration
variable {M J X Y F : Z} {η : Ord}

theorem through_onto (m : ModelsZFC M) (j : ModelsZF J) (sub : J ⊆ M)
    (hx : X ∈ J) (hy : Y ∈ J) (hf : F ∈ J) (f : Onto Y X F)
    (old : ∀ y : Play (Letter Y), playZ y ∈ M → playZ y ∈ J)
    (x : Play Z) (l : ∀ n, x n ∈ X) (h : seqZ x ∈ M) : seqZ x ∈ J := by
  obtain ⟨g,hg,k⟩ := section_exists m.1 m.2 (sub hx) (sub hy) (sub hf) f
  let u : Play (Letter X) := fun n => ⟨_,l n⟩
  let v := g ∘ u
  have hv := old v (compose_play m.1 m.1.omega_mem (sub hx) (sub hy) g hg u h)
  have eq : seqZ x = compose omegaZ Y X (playZ v) F := by
    ext z
    constructor
    · intro b
      obtain ⟨n,rfl⟩ := mem_range.mp b
      exact pair_mem_compose.mpr ⟨natZ_in_omega n,l n,_,(v n).property,
        mem_range.mpr ⟨n,rfl⟩,k (u n)⟩
    intro b
    obtain ⟨i,_,a,_,rfl,t,_,e,r⟩ := mem_pairSep.mp b
    obtain ⟨n,b⟩ := mem_range.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp b
    have p : x n = a := isFunc_unique f.1 (k (u n)) r
    exact mem_range.mpr ⟨n,by rw [p]⟩
  rw [eq]
  exact j.compose_mem j.omega_mem hy hx hv hf

theorem old_alphabet (m : ModelsZF M) (large : LargeSections M)
    (algebra : ∀ η : Ord, Measure.Algebra (N M).carrier η.toZFSet (sets M η.toZFSet))
    (hy : Alphabet (N M).carrier Y) (y : Play (Letter Y)) (h : playZ y ∈ M) :
    playZ y ∈ (N M).carrier := by
  obtain ⟨η,k,a⟩ := hy
  obtain ⟨γ,l,u,c⟩ := large _ (sub M k)
  refine into m u (c (fun n => (y n).val) ?_ h)
  intro n
  exact sets_sub (Limit.Packing.sub l.le)
    ((algebra η _).mpr ((a _).mp (y n).property))

theorem closed (m : ModelsZFC M) (high : Companion.Abundant M) (large : LargeSections M)
    (algebra : ∀ η : Ord, Measure.Algebra (N M).carrier η.toZFSet (sets M η.toZFSet))
    (surj : ∀ X ∈ (N M).carrier, ZFSet.Nonempty X → ∃ Y ∈ (N M).carrier,
      Alphabet (N M).carrier Y ∧ ∃ F ∈ (N M).carrier, Onto Y X F)
    (x : Play Z) (h : seqZ x ∈ M) (u : ∀ n, x n ∈ (N M).carrier) :
    seqZ x ∈ (N M).carrier := by
  let X := rankIn (N M).carrier (seqZ x).rank
  have hx : X ∈ (N M).carrier := rank_mem m high large (m.1.rankOrdinal h)
  have l (n : ℕ) : x n ∈ X :=
    rankIn_iff.mpr ⟨u n,Closing.rank_entry ((seqZ_apply x n _).mpr rfl)⟩
  obtain ⟨Y,hy,a,F,hf,f⟩ := surj X hx ⟨_,l 0⟩
  exact through_onto m (union_zf m high large) (sub M) hx hy hf f
    (old_alphabet m.1 large algebra a) x l h

end
end UniversalDet.Foundations.Berkeley
