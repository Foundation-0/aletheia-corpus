import Continuum.Labels
namespace CanonicalContinuum.Tag
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Rebuild
noncomputable section
variable {M N V I R X S K J H G F T W B D Y E U A C p q r i j k x y z a b c : Z}

theorem strict_ne (h : strict D Y p q) : p ≠ q := by
  rcases h with ⟨_,_,_,_,rfl,rfl,l⟩|⟨_,_,_,_,_,_,rfl,rfl,_⟩|⟨_,_,_,_,rfl,rfl⟩
  · exact fun e => mem_irrefl _ ((mark_eq.mp e) ▸ l)
  · exact mark_tip
  exact atom_tip

theorem to_mark (h : strict D Y p (mark j)) : ∃ i ∈ D, p = mark i ∧ i ∈ j := by
  rcases h with ⟨i,a,_,_,rfl,e,l⟩|⟨_,_,_,_,_,_,_,e,_⟩|⟨_,_,_,_,_,e⟩
  · exact ⟨_,a,rfl,(mark_eq.mp e).symm ▸ l⟩
  · exact (mark_tip e).elim
  exact (mark_tip e).elim

theorem no_to_atom : ¬ strict D Y p (atom x) := by
  rintro (⟨_,_,_,_,_,e,_⟩|⟨_,_,_,_,_,_,_,e,_⟩|⟨_,_,_,_,_,e⟩)
  · exact atom_mark e
  · exact atom_tip e
  exact atom_tip e

theorem no_from_tip : ¬ strict D Y (tip x i) p := by
  rintro (⟨_,_,_,_,e,_⟩|⟨_,_,_,_,_,_,e,_⟩|⟨_,_,_,_,e,_⟩)
  · exact tip_mark e
  · exact tip_mark e
  exact tip_atom e

theorem strict_trans (o : D.IsOrdinal) (h : strict D Y p q) (l : strict D Y q r) :
    strict D Y p r := by
  rcases l with ⟨i,_,j,hj,rfl,rfl,v⟩|⟨i,_,x,hx,j,hj,rfl,rfl,v⟩|⟨_,_,_,_,rfl,_⟩
  · obtain ⟨k,u,rfl,w⟩ := to_mark h
    exact .inl ⟨_,u,_,hj,rfl,rfl,(o.mem hj).isTransitive _ v w⟩
  · obtain ⟨k,u,rfl,w⟩ := to_mark h
    exact .inr (.inl ⟨_,u,_,hx,_,hj,rfl,rfl,.inr
      (v.elim (fun e => e ▸ w) (fun l => (o.mem hj).isTransitive _ l w))⟩)
  exact (no_to_atom h).elim

def Raw (D Y A E J F p q : Z) :=
  p = q ∨ (∃ i ∈ D, ∃ j ∈ D, p = pair A i ∧ q = pair A j ∧ i ∈ j) ∨
    (∃ i ∈ D, ∃ x ∈ Y, ∃ j ∈ D, p = pair A i ∧
      (∃ r ∈ F, r = pair x j ∧ q = pair J r) ∧ (i = j ∨ i ∈ j)) ∨
    (∃ x ∈ Y, ∃ j ∈ D, p = pair E x ∧ ∃ r ∈ F, r = pair x j ∧ q = pair J r)

theorem tag_iff : (∃ r ∈ prod Y D, r = pair x j ∧ q = pair eTag r) ↔
    x ∈ Y ∧ j ∈ D ∧ q = tip x j := by
  constructor
  · rintro ⟨_,h,rfl,e⟩
    exact ⟨(pair_mem_prod.mp h).1,(pair_mem_prod.mp h).2,e⟩
  rintro ⟨a,b,rfl⟩
  exact ⟨_,pair_mem_prod.mpr ⟨a,b⟩,rfl,rfl⟩

theorem raw_iff : Raw D Y mTag aTag eTag (prod Y D) p q ↔ (p = q ∨ strict D Y p q) := by
  unfold Raw strict mark atom
  simp_rw [tag_iff]
  simp only [and_assoc]
  constructor
  · rintro (h|h|⟨i,a,x,b,j,k,e,_,_,v,r⟩|⟨x,a,j,b,e,_,_,v⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨_,a,_,b,_,k,e,v,r⟩))
    exact .inr (.inr (.inr ⟨_,a,_,b,e,v⟩))
  rintro (h|h|⟨i,a,x,b,j,k,e,v,r⟩|⟨x,a,j,b,e,v⟩)
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨_,a,_,b,_,k,e,b,k,v,r⟩))
  exact .inr (.inr (.inr ⟨_,a,_,b,e,a,b,v⟩))

theorem labels_mem (m : ModelsZF M) (h : D ∈ M) (k : Y ∈ M) : labels D Y ∈ M := by
  let l := fun i : Fin 6 => some (some (some i))
  have e : Expressible (fun _ (v : Option (Option (Option (Fin 6))) → Z) =>
      Raw (v (l 0)) (v (l 1)) (v (l 2)) (v (l 3)) (v (l 4)) (v (l 5)) (v (some none)) (v none)) := by
    unfold Raw
    firstOrder
  obtain ⟨φ,t⟩ := e
  have a := nodes_mem m h k
  have b := m.product a a
  have p : InModel M ![D,Y,mTag,aTag,eTag,prod Y D] := by
    intro i; fin_cases i
    · exact h
    · exact k
    · exact m.empty
    · exact m.sing m.empty
    · exact m.sing (m.sing m.empty)
    · exact m.product k h
  apply m.filter b _ _ p φ
  intro x u y v z w
  exact (t _ m.trans (fun _ => False) _ (((p.cons (m.trans _ b w)).cons u).cons v)).trans raw_iff

theorem ordered (m : ModelsZF M) (h : D ∈ M) (k : Y ∈ M) (o : D.IsOrdinal) :
    OrderData M (nodes D Y) (labels D Y) := by
  refine ⟨⟨m,nodes_mem m h k,labels_mem m h k,by unfold labels filterPairs; exact sep_subset,
    fun _ a => labels_iff.mpr ⟨⟨a,a⟩,.inl rfl⟩,?_⟩,?_⟩
  · intro x y z l r
    obtain ⟨⟨a,_⟩,u⟩ := labels_iff.mp l
    obtain ⟨⟨_,b⟩,v⟩ := labels_iff.mp r
    refine labels_iff.mpr ⟨⟨a,b⟩,?_⟩
    rcases u with rfl|u
    · exact v
    rcases v with rfl|v
    · exact .inr u
    exact .inr (strict_trans o u v)
  intro i j l r
  rcases (labels_iff.mp l).2 with e|a
  · exact e
  rcases (labels_iff.mp r).2 with e|b
  · exact e.symm
  exact (strict_ne (strict_trans o a b) rfl).elim

end
end CanonicalContinuum.Tag
