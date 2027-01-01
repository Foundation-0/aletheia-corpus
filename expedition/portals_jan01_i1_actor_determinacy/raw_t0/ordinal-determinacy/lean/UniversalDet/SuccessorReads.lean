import UniversalDet.SuccessorWalk

/-!
# A closed unbounded set from a descending-sequence test

A set order enumerates countable subsets of X and can always be
strengthened to enumerate one more prescribed point. If every old
descending sequence gives a union in A, the tower criterion implies
that A contains a club. This is used below with a table of decisions.
-/
namespace UniversalDet.Successor
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing Iteration
variable {M X B R O A : Z} {δ : Ord}

def Reads (M w B R O A X : Z) :=
  ∀ f ∈ M, IsFunc w B f →
    (∀ i ∈ w, ∀ k ∈ w, Succ i k → ∀ x ∈ B, ∀ y ∈ B,
      pair i x ∈ f → pair k y ∈ f → relates R y x) →
    ∀ t ∈ M, (∀ x ∈ t, x ∈ X) →
      (∀ x ∈ X, x ∈ t ↔ ∃ i ∈ w, ∃ y ∈ B, pair i y ∈ f ∧ pair y x ∈ O) → t ∈ A

theorem reads_iff : Reads M omegaZ B R O A X ↔
    ∀ f : Play (Letter B), playZ f ∈ M → (∀ i, relates R (f (i+1)).val (f i).val) →
      ∀ t ∈ M, t ⊆ X → (∀ x ∈ X, x ∈ t ↔ ∃ i : ℕ, pair (f i).val x ∈ O) → t ∈ A := by
  have go (f : Play (Letter B)) (x) :
      (∃ i ∈ omegaZ, ∃ y ∈ B, pair i y ∈ playZ f ∧ pair y x ∈ O) ↔
      ∃ i : ℕ, pair (f i).val x ∈ O := by
    constructor
    · rintro ⟨i,hi,y,_,e,k⟩
      obtain ⟨n,rfl⟩ := omegaZ_cases hi
      obtain rfl := (at_nat _ _).mp e
      exact ⟨n,k⟩
    rintro ⟨i,k⟩
    exact ⟨_,natZ_in_omega i,_,(f i).property,(at_nat _ _).mpr rfl,k⟩
  constructor
  · intro h f hf step t ht sub eq
    refine h _ hf (play_isFunc f) ?_ _ ht (fun _ hx => sub hx)
      (fun x hx => (eq x hx).trans (go f x).symm)
    intro i hi k _ hik x _ y _ e g
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    obtain rfl := (succ_iff _ _).mp hik
    obtain rfl := (at_nat _ _).mp e
    obtain rfl := (at_nat _ _).mp g
    exact step n
  intro h f hf fn step t ht sub eq
  obtain ⟨p,rfl⟩ := isFunc_iff_play.mp fn
  exact h p hf (fun n => step _ (natZ_in_omega n) _ (natZ_in_omega (n+1))
    ((succ_iff _ _).mpr rfl) _ (p n).property _ (p (n+1)).property
      ((at_nat _ _).mpr rfl) ((at_nat _ _).mpr rfl)) _ ht (fun _ k => sub _ k)
        (fun x hx => (eq x hx).trans (go p x))

theorem reads_up (b : Base M B R) (hx : X ∈ M) (ha : A ∈ M)
    (ho : O ∈ M) (j : Image M) (h : Reads M omegaZ B R O A X) :
    Reads j.target omegaZ (j.map B) (j.map R) (j.map O) (j.map A) (j.map X) := by
  have code : Expressible (fun W (v : Fin 6 → Z) =>
      Reads W (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) := by
    unfold Reads Succ relates
    firstOrder
  have hv : InModel M ![omegaZ,B,R,O,A,X] := by
    intro i; fin_cases i
    · exact b.model.omega_mem
    · exact b.order.conditions
    · exact b.order.order
    · exact ho
    · exact ha
    · exact hx
  rw [← j.omega]
  exact (code.transfer j.elem b.model.trans j.trans _ hv).mp h

theorem outputs_sub (b : Base M B R) (hx : X ∈ M) (ho : O ∈ M)
    (small : ∀ p ∈ B, ∃ a ∈ CountableIn M X, ∀ x ∈ X, pair p x ∈ O → x ∈ a)
    (j : Image M) (y : Z) (hy : y ∈ imageSupport j.map B)
    (x : Z) (k : x ∈ j.map X) (l : pair y x ∈ j.map O) :
    x ∈ imageSupport j.map X := by
  obtain ⟨p,rfl⟩ := mem_range.mp hy
  obtain ⟨a,ha,h⟩ := small _ p.property
  have code : Expressible (fun _ (v : Fin 4 → Z) =>
      ∀ u ∈ v 0, pair (v 1) u ∈ v 2 → u ∈ v 3) := by firstOrder
  have hv : InModel M ![X,p.val,O,a] := by
    intro i; fin_cases i
    · exact hx
    · exact b.point p.property
    · exact ho
    · exact (countable_parts ha).1
  have e : x ∈ j.map a := (code.transfer j.elem b.model.trans j.trans _ hv).mp h _ k l
  rw [countable_image b.model j ha] at e
  obtain ⟨u,rfl⟩ := mem_range.mp e
  exact mem_range.mpr ⟨⟨u.val,(countable_parts ha).2 u.property⟩,rfl⟩

theorem seed_reads (m : ModelsZFC M) (b : Base M B R) (nb : B.Nonempty)
    (hx : X ∈ M) (nx : X.Nonempty) (ha : A ∈ M)
    (ho : O ∈ M) (small : ∀ p ∈ B, ∃ a ∈ CountableIn M X, ∀ x ∈ X, pair p x ∈ O → x ∈ a)
    (add : ∀ p ∈ B, ∀ x ∈ X, ∃ q ∈ B, relates R q p ∧ pair q x ∈ O)
    (h : Reads M omegaZ B R O A X)
    (s : OrdinaryTower M δ) (xb : X.rank < δ) (bb : B.rank < δ) (k : s.Index) :
    imageSupport (s.images k).map X ∈ (s.images k).map A := by
  let j := s.images k
  let Y := imageSupport j.map X
  let T := imageSupport j.map B
  have n := target_model m j
  have base := seed_base b j n.1 (seed_mem s k b.order.conditions bb)
  have hit : ∀ q ∈ T, ∀ x ∈ Y,
      ∃ r ∈ T, relates (induced (j.map R) T) r q ∧ pair r x ∈ j.map O := by
    intro q hq x hh
    obtain ⟨p,rfl⟩ := mem_range.mp hq
    obtain ⟨u,rfl⟩ := mem_range.mp hh
    obtain ⟨r,hr,l,t⟩ := add _ p.property _ u.property
    have mem : j.map r ∈ T := mem_range.mpr ⟨⟨r,hr⟩,rfl⟩
    exact ⟨_,mem,imposed.mpr ⟨j.elem.entry m.1.trans j.trans b.order.order l,mem,hq⟩,
      j.elem.entry m.1.trans j.trans ho t⟩
  obtain ⟨x,xt⟩ := nx
  obtain ⟨p,pt⟩ := nb
  have yn : Y.Nonempty := ⟨_,mem_range.mpr ⟨⟨x,xt⟩,rfl⟩⟩
  have tn : T.Nonempty := ⟨_,mem_range.mpr ⟨⟨p,pt⟩,rfl⟩⟩
  obtain ⟨f,hf,desc,cov⟩ := cover_countable base (dc_zfc n) (j.elem.maps ho)
    (seed_count s k hx xb) yn tn hit
  have inc : T ⊆ j.map B := by
    intro z hz
    obtain ⟨t,rfl⟩ := mem_range.mp hz
    exact (j.elem.mem (b.point t.property) b.order.conditions).mp t.property
  let F : Play (Letter (j.map B)) := fun i => ⟨(f i).val,inc (f i).property⟩
  have ysub := (countable_parts (seed_count s k hx xb)).2
  apply reads_iff.mp (reads_up b hx ha ho j h) F hf
    (fun i => (imposed.mp (desc i)).1) _ (seed_mem s k hx xb) ysub
  intro u hu
  exact ⟨cov u,fun ⟨i,l⟩ => outputs_sub b hx ho small j _ (f i).property _ hu l⟩

theorem reads_club (m : ModelsZFC M) (b : Base M B R) (nb : B.Nonempty)
    (hx : X ∈ M) (nx : X.Nonempty) (ha : A ∈ M) (sub : A ⊆ CountableIn M X)
    (ho : O ∈ M) (small : ∀ p ∈ B, ∃ a ∈ CountableIn M X, ∀ x ∈ X, pair p x ∈ O → x ∈ a)
    (add : ∀ p ∈ B, ∀ x ∈ X, ∃ q ∈ B, relates R q p ∧ pair q x ∈ O)
    (h : Reads M omegaZ B R O A X)
    (s : OrdinaryTower M δ) (xb : X.rank < δ) (bb : B.rank < δ) :
    ∃ C, ClosedUnbounded M X C ∧ C ⊆ A := by
  exact s.criterion _ hx xb _ ha sub (seed_reads m b nb hx nx ha ho small add h s xb bb)

end
end UniversalDet.Successor
