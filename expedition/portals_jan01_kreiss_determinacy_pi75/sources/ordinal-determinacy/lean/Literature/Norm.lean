import Literature.DropTop
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Fusion
open Pullback
variable {S T E R' U' V' O : Z}
namespace Labels


theorem Lowered.uniform (q : Lowered D I U P Q) (m : ModelsZF D)
    (d : Uniform D U P) : Uniform D U Q := by
  intro A a R r _ t
  obtain ⟨B,b,k⟩ := q.dense _ a
  have h := (mem_powers.mp (mem_sep.mp b).1).1
  let S := prod B (Cantor D) ∩ R
  have s : S ∈ D := m.intersection (m.product h (cantor_mem m)) r
  have e (x) (j : x ∈ B) : ∃ y ∈ Cantor D, pair x y ∈ S := by
    obtain ⟨y,l,z⟩ := t _ (k j)
    exact ⟨_,l,mem_inter.mpr ⟨pair_mem_prod.mpr ⟨j,l⟩,z⟩⟩
  obtain ⟨C,c,v,F,f,u,w⟩ := d _ b _ s (fun _ z => (mem_inter.mp z).1) e
  exact ⟨_,q.lifts c,fun _ z => k (v z),_,f,u,fun _ z => (mem_inter.mp (w _ z)).2⟩

theorem Lowered.family (q : Lowered D I U P Q)
    (d : Family D L U P) : Family D L U Q := by
  intro A a
  obtain ⟨B,b,k⟩ := q.dense _ a
  obtain ⟨C,c,v,w⟩ := d _ b
  exact ⟨_,q.lifts c,fun _ z => k (v z),w⟩

theorem input (m : ModelsZF D) (u : IsMeasure D I U) (o : I.IsOrdinal)
    (i : omegaZ ∈ I) (p : P ∈ D) (onto : I ⊆ im (Cantor D) (ev P))
    (d : Uniform D U P) (l : L ∈ D) (k : L.IsOrdinal) (s : Family D L U P) :
    Narrow.Input D I U := by
  obtain ⟨Q,q⟩ := lower m u o i p onto
  exact ⟨_,q.old,q.fn,q.onto,q.uniform m d,_,l,k,_,
    table_old m l (pos_old m u.internal q.old),scales_of m u l (q.family s)⟩

theorem base (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (t : Theta D K) (b : I ∈ K) (a : Propagation.Initial D I) (idx : Pullback.Indexed D)
    (g : ∀ i ∈ I, Pullback.CutTree.Available D i)
    (p : P ∈ D) (onto : I ⊆ im (Cantor D) (ev P))
    (d : ∀ U, IsMeasure D I U → Pullback.Uniform D U P ∧
      ∃ L ∈ D, L.IsOrdinal ∧ Family D L U P) :
    (∀ U V, IsMeasure D I U → IsMeasure D I V → ProductTest D I I U V) ∧
      TA.Square.UAAt D I := by
  apply Narrow.base w lr ad t b a idx g
  intro U u
  obtain ⟨v,_,l,k,s⟩ := d _ u
  exact input lr.1.1 u (t.2.1.mem b) a.1 p onto v l k s

theorem assemble (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (t : Theta D K) (b : I ∈ K) (a : Propagation.Initial D I) (idx : Pullback.Indexed D)
    (g : ∀ i ∈ I, Pullback.CutTree.Available D i)
    (p : P ∈ D) (onto : I ⊆ im (Cantor D) (ev P))
    (d : ∀ U, IsMeasure D I U → Pullback.Uniform D U P ∧
      ∃ L ∈ D, L.IsOrdinal ∧ Family D L U P)
    (strong : ∀ L ∈ K, I ∈ L → Propagation.Initial D L → Propagation.Strength D I L)
    (small : ∀ X ∈ D, X.IsOrdinal → ∀ U, IsMeasure D X U → Reduction.Carried D U) :
    (∀ X ∈ D, X.IsOrdinal → ∀ U V, IsMeasure D X U → IsMeasure D X V → ProductTest D X X U V) ∧
    TA.UA D ∧ OrdinalUA D ∧ ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D :=
  Propagation.from_inputs w lr ad t b a (base w lr ad t b a idx g p onto d).2 strong small

end Labels

end Fusion

end
end UniversalDet.Literature
