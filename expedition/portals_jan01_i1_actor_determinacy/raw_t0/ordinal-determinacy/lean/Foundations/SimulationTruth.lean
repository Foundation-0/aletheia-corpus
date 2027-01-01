import Foundations.Simulation

/-! Interpret both tables simultaneously, including deletion of the slot
introduced by an existential quantifier. -/
namespace UniversalDet.Foundations.Simulation
noncomputable section
open ZFSet OrdinalDefinition
variable {W X Y G A B C : Z} {ι : Type} {φ ψ : Form ι} {f : ι → ℕ} {n : ℕ}

def Complete (W X : Z) : Prop :=
  ∅ ∈ W ∧ ∀ n : ℕ, ∀ p ∈ W, IsFunc (natZ n) X p → ∀ a ∈ X,
    insert (pair (natZ n) a) p ∈ W

theorem meaning (t : W.IsTransitive) (ha : A ∈ W) {R : Z → Prop}
    (r : Table W (natZ n) X A R)
    (ev : ∀ p ∈ W, IsFunc (natZ n) X p → ∀ v, Fits f v p → (R p ↔ Holds X φ v)) :
    Interprets W X φ f n A :=
  ⟨fun _ h => ((r _ (t _ ha h)).mp h).1,
    fun _ hp u _ k => (r _ hp).trans ((and_iff_right u).trans (ev _ hp u _ k))⟩

theorem binder (t : W.IsTransitive) (cx : Complete W X) (ha : A ∈ W)
    (hb : B ∈ W) {χ : Form (Option ι)}
    (e : Interprets W X χ (fun i => Option.elim i n f) (n+1) B)
    (r : someOp W (natZ n) X B B A) : Interprets W X (.ex χ) f n A := by
  apply meaning t ha r
  intro p hp u v k
  constructor
  · rintro ⟨q,hq,s⟩
    have z := e.1 _ hq
    obtain ⟨a,ha,g⟩ := (isFunc_iff.mp z).2.2 _ (natZ_lt.mpr (Nat.lt_succ_self n))
    have fit : Fits (fun i => Option.elim i n f) (bindVar a v) q := by
      rintro (_|i)
      · exact g
      exact s _ (k i)
    exact ⟨a,ha,(e.2 _ (t _ hb hq) z _ fit).mp hq⟩
  rintro ⟨a,ha,w⟩
  have fit : Fits (fun i => Option.elim i n f) (bindVar a v) (insert (pair (natZ n) a) p) := by
    rintro (_|i)
    · exact mem_insert _ _
    exact mem_insert_of_mem _ (k i)
  exact ⟨_,(e.2 _ (cx.2 n p hp u a ha) (extend u ha) _ fit).mpr w,
    fun _ z => mem_insert_of_mem _ z⟩

theorem negation (t : W.IsTransitive) (ha : A ∈ W)
    (e : Interprets W X φ f n B) (r : negOp W (natZ n) X B B A) :
    Interprets W X (.neg φ) f n A :=
  meaning t ha r fun _ hp u _ k => not_congr (e.2 _ hp u _ k)

theorem conjunction (t : W.IsTransitive) (ha : A ∈ W)
    (e : Interprets W X φ f n B) (g : Interprets W X ψ f n C)
    (r : bothOp W (natZ n) X B C A) : Interprets W X (.conj φ ψ) f n A :=
  meaning t ha r fun _ hp u _ k => and_congr (e.2 _ hp u _ k) (g.2 _ hp u _ k)

theorem paired (t : W.IsTransitive) (hw : omegaZ ∈ W)
    (cx : Complete W X) (cy : Complete W Y) (test : Test W omegaZ G X Y)
    (χ : Form ι) (g : ι → ℕ) (n : ℕ) :
    ∃ B ∈ W, ∃ b ∈ W, pair B b ∈ G ∧ Interprets W X χ g n B ∧ Interprets W Y χ g n b := by
  obtain ⟨⟨_,_,fix,_,_⟩,eq,mem,neg,both,someOp'⟩ := test
  have low (k : ℕ) := t _ hw (natZ_in_omega k)
  have fixed (k : ℕ) := fix _ (natZ_in_omega k)
  induction χ generalizing n with
  | eq i j =>
    obtain ⟨A,h,a,l,k,r,s⟩ := eq _ (natZ_in_omega n) _ (low (g i)) _ (low (g i))
      _ (low (g j)) _ (low (g j)) (fixed _) (fixed _)
    exact ⟨_,h,_,l,k,meaning t h r fun _ _ u _ z => atom_iff u z i j Eq,
      meaning t l s fun _ _ u _ z => atom_iff u z i j Eq⟩
  | mem i j =>
    obtain ⟨A,h,a,l,k,r,s⟩ := mem _ (natZ_in_omega n) _ (low (g i)) _ (low (g i))
      _ (low (g j)) _ (low (g j)) (fixed _) (fixed _)
    exact ⟨_,h,_,l,k,meaning t h r fun _ _ u _ z => atom_iff u z i j (· ∈ ·),
      meaning t l s fun _ _ u _ z => atom_iff u z i j (· ∈ ·)⟩
  | pred i =>
    obtain ⟨A,h,a,l,k,r,s⟩ := mem _ (natZ_in_omega n) _ (low (g i)) _ (low (g i))
      _ (low (g i)) _ (low (g i)) (fixed _) (fixed _)
    exact ⟨_,h,_,l,k,meaning t h r fun _ _ u _ z =>
      (atom_iff u z i i (· ∈ ·)).trans (iff_false_intro (mem_irrefl _)),
      meaning t l s fun _ _ u _ z =>
      (atom_iff u z i i (· ∈ ·)).trans (iff_false_intro (mem_irrefl _))⟩
  | neg χ ih =>
    obtain ⟨B,h,b,l,k,r,s⟩ := ih g n
    obtain ⟨A,u,a,v,d,o,p⟩ := neg _ (natZ_in_omega n) _ h _ l _ h _ l k k
    exact ⟨_,u,_,v,d,negation t u r o,negation t v s p⟩
  | conj χ ψ left right =>
    obtain ⟨B,h,b,l,k,r,s⟩ := left g n
    obtain ⟨C,i,c,j,f,r',s'⟩ := right g n
    obtain ⟨A,u,a,v,d,o,p⟩ := both _ (natZ_in_omega n) _ h _ l _ i _ j k f
    exact ⟨_,u,_,v,d,conjunction t u r r' o,conjunction t v s s' p⟩
  | ex χ ih =>
    obtain ⟨B,h,b,l,k,r,s⟩ := ih (fun i => Option.elim i n g) (n+1)
    obtain ⟨A,u,a,v,d,o,p⟩ := someOp' _ (natZ_in_omega n) _ h _ l _ h _ l k k
    exact ⟨_,u,_,v,d,binder t cx u h r o,binder t cy v l s p⟩

end
end UniversalDet.Foundations.Simulation
