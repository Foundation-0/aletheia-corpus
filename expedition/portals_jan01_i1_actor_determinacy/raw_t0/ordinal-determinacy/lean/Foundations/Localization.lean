import Foundations.Columns
import UniversalDet.ReadTable
import UniversalDet.ForcingZF

/-! A subset of any small ground set in a full collapse extension
already belongs to an initial collapse extension. The cut works for all
generic evaluations of a fixed name after intersecting with that set. -/
namespace UniversalDet.Foundations
noncomputable section
open ZFSet Search.Code Search.Code.Collapse Forcing Iteration
variable {M H X T D Q G g τ : Z} {δ α : Ord}

def decisions (X Q T : Z) :=
  (prod X Q).sep fun z => ∃ x ∈ X, ∃ p ∈ Q, z = pair x p ∧
    (pair x p ∈ T ∨ ¬ ∃ q ∈ Q, (∀ u ∈ p, u ∈ q) ∧ pair x q ∈ T)

theorem decisions_mem (m : ModelsZF M) (hx : X ∈ M) (hq : Q ∈ M) (ht : T ∈ M) :
    decisions X Q T ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 3) → Z) =>
    ∃ x ∈ v (some 0), ∃ p ∈ v (some 1), v none = pair x p ∧
      (pair x p ∈ v (some 2) ∨
        ¬ ∃ q ∈ v (some 1), (∀ u ∈ p, u ∈ q) ∧ pair x q ∈ v (some 2))) := by firstOrder
  exact c.sep m (m.product hx hq) ![X,Q,T] (by intro i; fin_cases i; exact hx; exact hq; exact ht)

theorem decisions_dense (X Q T : Z) :
    ∀ x ∈ X, ∀ p ∈ Q, ∃ q ∈ Q, p ⊆ q ∧ pair x q ∈ decisions X Q T := by
  intro x hx p hp
  by_cases yes : ∃ q ∈ Q, (∀ u ∈ p, u ∈ q) ∧ pair x q ∈ T
  · obtain ⟨q,hq,sub,h⟩ := yes
    exact ⟨q,hq,fun _ u => sub _ u,mem_sep.mpr
      ⟨pair_mem_prod.mpr ⟨hx,hq⟩,x,hx,q,hq,rfl,.inl h⟩⟩
  exact ⟨p,hp,fun _ u => u,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hx,hp⟩,x,hx,p,hp,rfl,.inr yes⟩⟩

def readSubset (X T g : Z) := X.sep fun x => ∃ p ∈ g, pair x p ∈ T

theorem read_mem (m : ModelsZF M) (hx : X ∈ M) (ht : T ∈ M) (hg : g ∈ M) :
    readSubset X T g ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    ∃ p ∈ v (some 0), pair (v none) p ∈ v (some 1)) := by firstOrder
  exact c.sep m hx ![g,T] (by intro i; fin_cases i; exact hg; exact ht)

theorem meet_row (m : ModelsZF M) (ha : α.toZFSet ∈ M) (hd : D ∈ M)
    (gen : LevyGeneric M α g) {x : Z} (hm : x ∈ M)
    (dense : ∀ p ∈ levy α, ∃ q ∈ levy α, p ⊆ q ∧ pair x q ∈ D) :
    ∃ q ∈ g, pair x q ∈ D := by
  have b := levy_order m ha
  let E := (levy α).sep fun q => pair x q ∈ D
  have hE : E ∈ M := by
    have c : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      pair (v (some 0)) (v none) ∈ v (some 1)) := by firstOrder
    exact c.sep m b.order.conditions ![x,D] (by intro i; fin_cases i; exact hm; exact hd)
  have hits : ∃ q ∈ g, q ∈ E := by
    apply b.meet gen hE
    intro p hp
    obtain ⟨q,hq,sub,e⟩ := dense p (gen.cond _ hp)
    exact ⟨q,mem_sep.mpr ⟨hq,e⟩,reverse_mem.mpr ⟨hq,gen.cond _ hp,sub⟩⟩
  obtain ⟨q,hq,e⟩ := hits
  exact ⟨q,hq,(mem_sep.mp e).2⟩

/-- Uniform localization of membership in a name, for all full generics. -/
theorem local_table (m : ModelsZF M) (large : ExtendibleIn M δ)
    (hx : X ∈ M) (small : X.rank < δ) (hn : τ ∈ M) :
    ∃ α < δ, Ordinal.omega0 < α ∧ Order.IsSuccLimit α ∧ ∃ T ∈ M,
      ∀ G, LevyGeneric M δ G → val G τ ∩ X = readSubset X T (G ∩ levy α) := by
  have hd := large.2.1.1
  have b := levy_order m hd
  let T := table M (levy δ) (reverse (levy δ)) ∅ τ X
  have ht : T ∈ M := table_mem b m.empty hn hx
  have hD := decisions_mem m hx b.order.conditions ht
  obtain ⟨α,lt,w,lim,dense⟩ := cut_dense m (.inl large) hx small hD (decisions_dense _ _ _)
  have ha := m.trans _ hd (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
  refine ⟨α,lt,w,lim,T,ht,?_⟩
  intro G gen
  have init := initial_generic m hd gen lt.le
  have htop : IsTop (levy δ) (reverse (levy δ)) ∅ := Collapse.top _
  have read : TableFor (levy δ) (reverse (levy δ)) G X τ T := reads b gen (htop.member gen) hn hx
  ext x
  rw [mem_inter,readSubset,mem_sep]
  constructor
  · rintro ⟨hit,k⟩
    obtain ⟨s,hs,pos⟩ := (read.truth x k).mp hit
    obtain ⟨q,hq,e⟩ := meet_row m ha hD init (m.trans _ hx k) (dense _ k)
    obtain ⟨y,_,r,_,eq,case'⟩ := (mem_sep.mp e).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    refine ⟨k,q,hq,case'.resolve_right ?_⟩
    intro no
    obtain ⟨z,hz,zq,zs⟩ := gen.directed _ (mem_inter.mp hq).1 _ hs
    exact no ⟨z,gen.cond _ hz,fun _ h => (reverse_mem.mp zq).2.2 h,
      read.decreasing _ k _ (gen.cond _ hs) _ (gen.cond _ hz) zs pos⟩
  · rintro ⟨k,p,hp,e⟩
    exact ⟨(read.truth _ k).mpr ⟨_,(mem_inter.mp hp).1,e⟩,k⟩

theorem local_subset (m : ModelsZF M) (large : ExtendibleIn M δ) (gen : LevyGeneric M δ G)
    (hx : X ∈ M) (small : X.rank < δ) (inside : g ∈ extension M G) (sub : g ⊆ X) :
    ∃ α < δ, Ordinal.omega0 < α ∧ Order.IsSuccLimit α ∧ g ∈ extension M (G ∩ levy α) := by
  obtain ⟨τ,hn,rfl⟩ := (eval_extension _ _ _).mp inside
  obtain ⟨α,lt,w,lim,T,ht,same⟩ := local_table m large hx small hn
  have hd := large.2.1.1
  have a := levy_order m (m.trans _ hd (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt))
  have init := initial_generic m hd gen lt.le
  have mem := read_mem (a.zf init) (a.ground init hx) (a.ground init ht) (a.generic_mem init)
  have eq : val G τ ∩ X = val G τ :=
    ZFSet.ext fun _ => mem_inter.trans (and_iff_left_of_imp (fun k => sub k))
  rw [← same _ gen,eq] at mem
  exact ⟨α,lt,w,lim,mem⟩

/-- In the exact semantic presentation used by SmallAbsorption, the
intermediate filter can be read using only columns below one α < δ. -/
theorem local_filter (m : ModelsZF M) (large : ExtendibleIn M δ)
    (full : FullCollapse M δ H) (inside : g ∈ H)
    {P R : Z} (o : GroundOrder M P R) (small : P.rank < δ) (gen : Generic M P R g) :
    ∃ G, LevyGeneric M δ G ∧ H = extension M G ∧
      ∃ α < δ, Ordinal.omega0 < α ∧ Order.IsSuccLimit α ∧ g ∈ extension M (G ∩ levy α) := by
  obtain ⟨_,G,hG,_,ev⟩ := full
  have h : LevyGeneric M δ G := reverse_generic (fun _ => levy_mem) hG
  have eq := Small.extension_eq (raw_valuation ev m.trans).universe_eq
  rw [eq] at inside
  exact ⟨G,h,eq,local_subset m large h o.conditions small inside (fun _ k => gen.cond _ k)⟩

end
end UniversalDet.Foundations
