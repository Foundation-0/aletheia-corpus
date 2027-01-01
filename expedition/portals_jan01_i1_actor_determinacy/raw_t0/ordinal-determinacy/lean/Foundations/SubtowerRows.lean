import Foundations.SubtowerGeneric

/-! Restrict the ground membership table of a sequence to bounded
witnesses in the generic. No bound on the alphabet is needed. -/
namespace UniversalDet.Foundations.Subtower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda

def readRow (M X t J i q : Z) :=
  ∃ y ∈ X, ∃ p ∈ M, p = pair i y ∧ ∃ z ∈ M, z = pair t p ∧ pair z q ∈ J

def rows (M X P t J : Z) := filterPairs (prod omegaZ P) (readRow M X t J)

theorem rows_mem (m : ModelsZF M) (hx : X ∈ M) (hp : P ∈ M) (ht : t ∈ M) (hj : J ∈ M) :
    rows M X P t J ∈ M := by
  have a : InModel M ![X,t,J] := by intro i; fin_cases i; exact hx; exact ht; exact hj
  let j := fun i : Fin 3 => some (some (some i))
  apply table_mem m (m.product m.omega_mem hp) _ a _
    (fun W v => readRow W (v (j 0)) (v (j 1)) (v (j 2)) (v (some none)) (v none))
  · unfold readRow
    firstOrder
  exact fun _ _ _ _ _ _ => Iff.rfl

def readings (M B t J G : Z) := B.sep fun p => ∃ q ∈ G, ∃ z ∈ M, z = pair t p ∧ pair z q ∈ J

theorem readings_mem (m : ModelsZF M) (hb : B ∈ M) (ht : t ∈ M) (hj : J ∈ M) (hg : G ∈ M) :
    readings M B t J G ∈ M := by
  have c : Expressible (fun W (v : Option (Fin 3) → Z) =>
    ∃ q ∈ v (some 0), ∃ z ∈ W, z = pair (v (some 1)) (v none) ∧ pair z q ∈ v (some 2)) := by
    firstOrder
  exact c.sep m hb ![G,t,J] (by intro i; fin_cases i; exact hg; exact ht; exact hj)

theorem bounded_table (u : Run M κ g) (unb : UnboundedSupercompacts M)
    (hx : X ∈ M) (f : Play (Letter X)) (h : playZ f ∈ extension M g) :
    ∃ T ∈ rankIn M κ, T ⊆ space M κ ∧
      ∀ Q, T ⊆ Q → Base M Q (induced (Tower.order M κ) Q) →
        Generic M Q (induced (Tower.order M κ) Q) (g ∩ Q) →
        playZ f ∈ extension M (g ∩ Q) := by
  have m := u.model.1
  have b := u.forcing
  have v := m.product m.omega_mem hx
  obtain ⟨t,ht,J,hj,r⟩ := trace_set b u.gen (eval_extension _ _) h v
  obtain ⟨Y,hy,_,k⟩ := u.bounded_hits unb (rows_mem m hx b.order.conditions ht hj) (by
    intro i hi
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    have e := pair_mem_prod.mpr ⟨hi,(f n).property⟩
    obtain ⟨q,hq,z⟩ := (r _ e).mp (mem_range.mpr ⟨n,rfl⟩)
    have p := m.trans _ v e
    exact ⟨_,hq,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hi,u.gen.cond _ hq⟩,
      _,(f n).property,_,p,rfl,_,m.ordered ht p,rfl,z⟩⟩)
  let T := Y ∩ space M κ
  have a : T ∈ rankIn M κ := Cross.subset_in hy (m.intersection (low hy) b.order.conditions)
    (fun _ l => (mem_inter.mp l).1)
  refine ⟨_,a,fun _ l => (mem_inter.mp l).2,?_⟩
  intro Q s d gen
  let W := extension M (g ∩ Q)
  have w := d.zf gen
  have i := d.ground gen
  have j := readings_mem w (i v) (i ht) (i hj) (d.generic_mem gen)
  have e : playZ f = readings W (prod omegaZ X) t J (g ∩ Q) := by
    ext p
    constructor
    · intro hp
      obtain ⟨n,rfl⟩ := mem_range.mp hp
      obtain ⟨q,y,qg,z⟩ := k _ (natZ_in_omega n)
      obtain ⟨_,x,hx',_,_,rfl,_,l,rfl,o⟩ := pair_filterPairs.mp z
      have t' := pair_mem_prod.mpr ⟨natZ_in_omega n,hx'⟩
      have eq := (at_nat f n).mp ((r _ t').mpr ⟨_,qg,o⟩)
      subst x
      exact mem_sep.mpr ⟨t',_,mem_inter.mpr ⟨qg,s (mem_inter.mpr ⟨y,u.gen.cond _ qg⟩)⟩,
        _,i l,rfl,o⟩
    intro hp
    obtain ⟨p',_,q,_,_,rfl,o⟩ := mem_sep.mp hp
    exact (r _ p').mpr ⟨_,(mem_inter.mp q).1,o⟩
  rwa [e]

theorem localized (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (sk : SupercompactIn M κ)
    (gen : Generic M (space M κ) (Tower.order M κ) g)
    (hx : X ∈ M) (f : Play (Letter X)) (h : playZ f ∈ extension M g) :
    ∃ Q ∈ rankIn M κ, ∃ S ∈ rankIn M κ, Base M Q S ∧
      Generic M Q S (g ∩ Q) ∧ playZ f ∈ extension M (g ∩ Q) := by
  let u : Run M κ g := ⟨m,sk,gen⟩
  obtain ⟨T,ht,t,r⟩ := bounded_table u unb hx f h
  obtain ⟨Q,hq,s,_,b,k⟩ := restricts u cnt unb ht t
  have a := Cross.subset_in ((Magidor.cut m.1 sk).product hq hq) b.order.order b.order.domain
  exact ⟨_,hq,_,a,b,k,r _ s b k⟩

end
end UniversalDet.Foundations.Subtower
