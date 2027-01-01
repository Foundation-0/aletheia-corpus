import Foundations.ProgramBuild

/-! Derivation induction produces names for every table of truth
values over a named domain. Free parameters may be arbitrary named
elements, not just ordinals. -/
namespace UniversalDet.Foundations.Names
noncomputable section
open ZFSet Search.Code Search.Code.Small OrdinalDefinition Construct
variable {J M C F X A B x p : Z} {δ : Ord} {s : OrdinaryTower M δ} {n : ℕ}

theorem determine {R : Z → Prop} (j : ModelsZF J) (ha : A ∈ J) (hb : B ∈ J)
    (u : ∀ p ∈ J, p ∈ A ↔ R p) (v : ∀ p ∈ J, p ∈ B ↔ R p) : B = A := by
  ext z
  exact ⟨fun k => (u z (j.trans _ hb k)).mpr ((v z (j.trans _ hb k)).mp k),
    fun k => (v z (j.trans _ ha k)).mpr ((u z (j.trans _ ha k)).mp k)⟩

variable (j : ModelsZF J) (basic : Basic J s) (merge : Pairs J s)
include j basic merge

theorem add_pair (i : ℕ) (hx : Named J C F s x) (hp : Named J C F s p) :
    Named J C F s (insert (pair (natZ i) x) p) := by
  have mem := j.adjoin (j.ordered (natZ_mem j i) (hx.mem j)) (hp.mem j)
  have k : addOp J (natZ i) x p p (insert (pair (natZ i) x) p) := fun _ _ => mem_insert_iff
  exact operate j basic merge act_addOp (numeral j basic merge i) hx hp hp mem
    ⟨k,fun _ l h => determine j mem l k h⟩

theorem params (v : Fin n → Z) (hv : InModel X v) (u : ∀ i, Named J C F s (v i)) :
    ∃ p, Named J C F s p ∧ IsFunc (natZ n) X p ∧ Fits Fin.val v p := by
  induction n with
  | zero =>
    have z : natZ 0 = ∅ := by simp [natZ]
    refine ⟨∅,z ▸ numeral j basic merge 0,?_,fun i => i.elim0⟩
    rw [z]
    exact ⟨fun _ k => (notMem_empty _ k).elim,fun _ k => (notMem_empty _ k).elim⟩
  | succ n ih =>
    obtain ⟨t,ht,k,fit⟩ := ih (v ∘ Fin.castSucc) (fun i => hv _) (fun i => u _)
    refine ⟨_,add_pair j basic merge n (u (Fin.last n)) ht,extend k (hv _),?_⟩
    intro i
    induction i using Fin.lastCases with
    | last => exact mem_insert _ _
    | cast l => exact mem_insert_of_mem _ (fit l)

theorem tables (hx : Named J C F s X) (hf : F ∈ J) (ha : A ∈ J)
    (h : Derived J X F (natZ n) A) : Named J C F s A := by
  obtain ⟨H,_,g,i,hi,e⟩ := h
  induction i using ZFSet.inductionOn generalizing n A with
  | _ i ih =>
    have prev : ∀ {k : ℕ} {B : Z}, B ∈ J → Prev H i (natZ k) B → Named J C F s B := by
      rintro k B hb ⟨l,hl,d⟩
      exact ih l hl hb (j.trans _ hi hl) d
    have a (n : ℕ) : Named J C F s (natZ n) := numeral j basic merge n
    rcases g i hi _ (natZ_mem j n) _ ha e with b|⟨_,hb,b,t⟩|⟨_,hb,_,hc,b,c,t⟩|⟨_,_,l,_,hb,b,t⟩
    · rcases b with ⟨p,hp,q,hq,t⟩|⟨p,hp,t⟩
      · obtain ⟨u,_,rfl⟩ := natZ_cases hp
        obtain ⟨v,_,rfl⟩ := natZ_cases hq
        rcases t with t|t
        · exact operate j basic merge act_eqOp (a n) hx (a u) (a v) ha
            ⟨t,fun _ l r => determine j ha l t r⟩
        exact operate j basic merge act_memOp (a n) hx (a u) (a v) ha
          ⟨t,fun _ l r => determine j ha l t r⟩
      obtain ⟨u,_,rfl⟩ := natZ_cases hp
      exact operate j basic merge act_testOp (a n) hx (a u) (constant_right j basic merge hf) ha
        ⟨t,fun _ l r => determine j ha l t r⟩
    · exact operate j basic merge act_negOp (a n) hx (prev hb b) (prev hb b) ha
        ⟨t,fun _ l r => determine j ha l t r⟩
    · exact operate j basic merge act_bothOp (a n) hx (prev hb b) (prev hc c) ha
        ⟨t,fun _ l r => determine j ha l t r⟩
    obtain rfl := (succ_iff n _).mp l
    exact operate j basic merge act_someOp (a n) hx (prev hb b) (prev hb b) ha
      ⟨t,fun _ l r => determine j ha l t r⟩

theorem definable (hx : Named J C F s X) (hf : F ∈ J)
    (h : Definable X F B) (old : ∀ x ∈ X, Named J C F s x) : Named J C F s B := by
  have hb := definable_in j (hx.mem j) hf h
  obtain ⟨sub,n,φ,v,hv,r⟩ := h
  obtain ⟨A,ha,d,t⟩ := build j (hx.mem j) hf φ (fun i => Option.elim i n Fin.val) (n+1)
    (by rintro (_|i); exact Nat.lt_succ_self _; exact Nat.lt_succ_of_lt i.isLt)
  obtain ⟨p,hp,u,k⟩ := params j basic merge v hv (fun i => old _ (hv i))
  have l : extractOp J X A p (natZ n) B := by
    intro z _
    have g (e : z ∈ X) := (r _ e).trans (extract_iff j (hx.mem j) ha (hp.mem j) u k t z e).symm
    exact ⟨fun b => ⟨sub b,(g (sub b)).mp b⟩,fun b => (g b.1).mpr b.2⟩
  exact operate j basic merge act_extractOp hx (tables j basic merge hx hf ha d)
    hp (numeral j basic merge n) hb ⟨l,fun _ m c => determine j hb m l c⟩

end
end UniversalDet.Foundations.Names
