import Foundations.UpperSeed

/-! Theorem 2.28 for the literally countably closed forcings used by
the frozen proof. No rank restriction on the ordinal codomain. -/
namespace UniversalDet.Foundations.Persist
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order
variable {M V P R p q r g h t X Y D A : Z} {δ : Ord}
open GHCode

theorem least_upper (b : Board M Y δ M) (c : Board M Y δ (extension M g))
    (hd : δ.toZFSet ∈ M) (reps : RepresentsAll b.tower)
    (a : Base M P R) (ht : IsTop P R t) (cl : Total M P R)
    (small : P.rank < δ) (gen : Generic M P R g) :
    LeastUpper (M := extension M g) b := by
  rintro f hf ⟨α,r⟩ z hz upper
  obtain ⟨i⟩ := b.some_index
  have ha : α.toZFSet ∈ M := (r i) ▸ b.score_old hf i
  obtain ⟨H,hH,cat⟩ := catalog_exists b hd reps ha
  have h := demand_true b c cat hf r hz upper
  obtain ⟨G,hG,eG⟩ := (eval_extension _ _ _).mp hz
  have cmp := c.comparison_in false (f := f) (c.sub hf) hz
  obtain ⟨A,hA,eA⟩ := (eval_extension _ _ _).mp cmp
  rw [← eG,← eA] at h
  obtain ⟨p,hp,w⟩ := pair_truth (F := Demand) a ht gen demand_code hG hA
    (args_in b.ground b.bound hH hf z) h
  have all := all_comparisons b hd reps ha cat hf r a cl (gen.cond p hp) hG hA w
  have club := club_of_masters b.model b.count a ht cl b.limit small
    (b.ground.un f.inside z.inside) ((rank_union _ _).trans_lt (max_lt f.small z.small))
    hA b.tower all gen hp c.tower
  rw [eA] at club
  exact club

theorem stable (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (lim : IsSuccLimit δ) (hd : δ.toZFSet ∈ M)
    (s : OrdinaryTower M δ) (r : RepresentsAll s)
    (b : Base M P R) (ht : IsTop P R t) (cl : Total M P R)
    (small : P.rank < δ) (gen : Generic M P R g)
    (u : OrdinaryTower (extension M g) δ) (v : RepresentsAll u) : Stable s u := by
  intro Y hy o ne f hf α ha z
  let a := board s m cnt lim hy o ne
  let c : Board M Y δ (extension M g) :=
    ⟨m.1,b.zfc gen m.2,extension_countable cnt g,b.ground gen,
     cl.old b gen,lim,hy,o,ne,u⟩
  exact (c.rep_iff (f := f) (c.sub hf)).mp
    (preserve a c hd r v (least_upper a c hd r b ht cl small gen) hf ha ((a.rep_iff hf).mpr z))

theorem representation (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (lim : IsSuccLimit δ) (hd : δ.toZFSet ∈ M)
    (s : OrdinaryTower M δ) (r : RepresentsAll s)
    (b : Base M P R) (ht : IsTop P R t) (cl : LiteralClosed M P R)
    (small : P.rank < δ) (gen : Generic M P R g)
    (u : OrdinaryTower (extension M g) δ) (v : RepresentsAll u)
    (hx : X ∈ M) (lt : X.rank < δ) (hy : Y ∈ M) (o : Y.IsOrdinal)
    {F : Z} (hf : F ∈ M) (fn : IsFunc (CountableIn M X) Y F)
    {α : Ord} (ha : α.toZFSet ∈ M) (e : Represents s X F α.toZFSet) :
    Represents u X F α.toZFSet := by
  have he : ∅ ∈ CountableIn M X := mem_sep.mpr
    ⟨mem_inter.mpr ⟨mem_powerset.mpr (fun _ l => (notMem_empty _ l).elim),m.1.empty⟩,
      .inl (fun ⟨_,l,_⟩ => notMem_empty _ l)⟩
  obtain ⟨y,h,_⟩ := fn.2 _ he
  exact stable m cnt lim hd s r b ht (Total.closed m b cl) small gen u v Y hy o ⟨y,(pair_mem_prod.mp (fn.1 h)).2⟩
    ⟨_,_,hx,lt,fn⟩ hf α ha e

end
end UniversalDet.Foundations.Persist
