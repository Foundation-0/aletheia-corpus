import V3Main.Restored
import Continuum.LongConclusion
import Continuum.GraphBijection
import Continuum.SmallBijection
import Continuum.RealDiagram

namespace V3Main
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Limit.Packing UniversalDet.MitchellChoice UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Collapse CanonicalContinuum.Definition
variable {D W G M P R B C X A I J F S H K p q r x y z i j t k a b : Z}
variable {α β γ δ κ ε η : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Ω₀" => Ordinal.omega0

open CanonicalContinuum.Arithmetic CanonicalContinuum.Matrix
variable {T Y c : Z}

theorem power_transport (m : ModelsZFC T) (ia : α.toZFSet ∈ T) (n : Next T α β)
    (aa : A ∈ T) (yy : Y ∈ T) (ys : EqualSize T α.toZFSet Y)
    (sz : Lists T β.toZFSet A) (p : Lists T A (space T Y)) :
    EqualSize T β.toZFSet (space T α.toZFSet) := by
  obtain ⟨F,f,⟨g,_⟩,one⟩ := ys
  have back := Collapse.reverse_list m.1 ia yy f g one
  have image := Star.list_power m.1 yy ia back
  exact Arithmetic.power_size m.1 ia (Coding.history m n.mem) n
    ((sz.chain p m.1 n.mem aa (m.1.power _ yy)).chain image m.1 n.mem (m.1.power _ yy)
      (m.1.power _ ia))

/-- An orientation need only exist for each pair. Each incoming edge has a color
    which, together with the target, determines its source. All counting graphs
    are built by separation in T, without an external choice of edge or color. -/
theorem arrows (m : ModelsZFC T) (aa : A ∈ T) (rr : R ∈ T) (ia : α.toZFSet ∈ T)
    (h : Ω₀ ≤ α) (n : Next T α β) (sz : Lists T α.toZFSet R) (e : c ∈ T)
    (u : ∀ a ∈ A, ∀ b ∈ R, ∀ x ∈ A, ∀ y ∈ A, pair x (pair b a) ∈ c → pair y (pair b a) ∈ c → x = y)
    (d : ∀ x ∈ A, ∀ y ∈ A, (∃ b ∈ R, pair x (pair b y) ∈ c) ∨ ∃ b ∈ R, pair y (pair b x) ∈ c) :
    Lists T β.toZFSet A := by
  have l := n.above m.1 ia
  have sq := (packing m.1 (n.initial m.1 ia) (h.trans l.le)).2
  by_cases ne : A.Nonempty
  · obtain ⟨δ,v⟩ := size_exists m aa ne
    obtain ⟨F,f,⟨g,_⟩,one⟩ := v.bijection m aa ne
    by_cases l' : δ ≤ β
    · exact v.cover.adjust (sub l') (fun _ a => a)
    have big := sub (le_of_not_ge l')
    obtain ⟨H,k,hf,hc⟩ := sz
    let P := fun S D A R F H C E p x : Z =>
      ∃ i ∈ S, ∃ j ∈ D, ∃ a ∈ A, ∃ b ∈ R, ∃ q ∈ E,
        p = pair i j ∧ pair i a ∈ F ∧ pair j b ∈ H ∧ q = pair b a ∧ pair x q ∈ C
    let L := filterPairs (prod (prod β.toZFSet β.toZFSet) A)
      (P β.toZFSet α.toZFSet A R F H c (prod R A))
    have bundle := m.1.product rr aa
    have kL : L ∈ T := by
      let w := fun i : Fin 8 => some (some (some i))
      have expr : Expressible (fun _ (v : Forcing.Three (Fin 8) → Z) =>
          P (v (w 0)) (v (w 1)) (v (w 2)) (v (w 3)) (v (w 4)) (v (w 5)) (v (w 6))
            (v (w 7)) (v (some none)) (v none)) := by unfold P; firstOrder
      have env : InModel T ![β.toZFSet,α.toZFSet,A,R,F,H,c,prod R A] := by
        intro j; fin_cases j <;> first | exact n.mem | assumption
      exact Long.filter_in m.1 (m.1.product (m.1.product n.mem n.mem) aa) expr env
        (fun _ _ _ => Iff.rfl)
    have un : UniqueValues L := by
      intro p x y vx vy
      obtain ⟨sx,i,_,j,_,a,ha,b,hb,_,_,p1,t1,t2,rfl,t3⟩ := pair_filterPairs.mp vx
      obtain ⟨sy,i',_,j',_,a',_,b',_,_,_,p2,s1,s2,rfl,s3⟩ := pair_filterPairs.mp vy
      obtain ⟨rfl,rfl⟩ := pair_inj.mp (p1.symm.trans p2)
      obtain rfl := isFunc_unique g t1 s1
      obtain rfl := hf t2 s2
      exact u a ha b hb x (pair_mem_prod.mp sx).2 y (pair_mem_prod.mp sy).2 t3 s3
    by_cases covered : Iteration.Covers (prod β.toZFSet β.toZFSet) A L
    · exact sq.chain ⟨L,kL,un,covered⟩ m.1 n.mem (m.1.product n.mem n.mem) aa
    unfold Iteration.Covers at covered
    push Not at covered
    obtain ⟨x,hx,omitx⟩ := covered
    let Q := fun A F C E x b i : Z =>
      ∃ a ∈ A, ∃ q ∈ E, pair i a ∈ F ∧ q = pair b x ∧ pair a q ∈ C
    let H' := filterPairs (prod R β.toZFSet) (Q A F c (prod R A) x)
    have hw : H' ∈ T := by
      let w := fun i : Fin 5 => some (some (some i))
      have expr : Expressible (fun _ (v : Forcing.Three (Fin 5) → Z) =>
          Q (v (w 0)) (v (w 1)) (v (w 2)) (v (w 3)) (v (w 4)) (v (some none)) (v none)) := by
        unfold Q; firstOrder
      have env : InModel T ![A,F,c,prod R A,x] := by
        intro j; fin_cases j <;> first | exact m.1.trans _ aa hx | assumption
      exact Long.filter_in m.1 (m.1.product rr n.mem) expr env (fun _ _ _ => Iff.rfl)
    apply False.elim
    apply n.large
    apply Lists.chain ⟨H,k,hf,hc⟩ _ m.1 ia rr n.mem
    refine ⟨H',hw,?_,?_⟩
    · intro b i j v₁ v₂
      obtain ⟨s,a,ha,_,_,i1,rfl,e1⟩ := pair_filterPairs.mp v₁
      obtain ⟨t,y,hy,_,_,i2,rfl,e2⟩ := pair_filterPairs.mp v₂
      obtain rfl := u x hx b (pair_mem_prod.mp s).1 a ha y hy e1 e2
      exact one i (big (pair_mem_prod.mp s).2) j (big (pair_mem_prod.mp t).2) a i1 i2
    · intro i hi
      obtain ⟨a,fa,_⟩ := g.2 i (big hi)
      have ha := (pair_mem_prod.mp (g.1 fa)).2
      rcases d x hx a ha with ⟨b,hb,edge⟩ | ⟨b,hb,edge⟩
      · obtain ⟨j,hj,z⟩ := hc b hb
        have o := pair_mem_prod.mpr ⟨hi,sub l.le hj⟩
        exact (omitx _ o (pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨o,hx⟩,i,hi,j,hj,a,ha,b,hb,
          _,pair_mem_prod.mpr ⟨hb,ha⟩,rfl,fa,z,rfl,edge⟩)).elim
      · exact ⟨b,hb,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hb,hi⟩,a,ha,_,pair_mem_prod.mpr
          ⟨hb,hx⟩,fa,rfl,edge⟩⟩
  · exact (Lists.idle m.1 n.mem).adjust (fun _ a => a) (fun x hx => (ne ⟨x,hx⟩).elim)

end
end V3Main
