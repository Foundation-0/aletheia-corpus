import MLDetect

/-! Local rereading for two different presentations of the same set universe.
    The orders and the ground models can differ. -/
namespace UniversalDet.MitchellChoice.Reread
noncomputable section
open ZFSet Forcing Iteration TA Search.Code
variable {M D P R Q S p q G g t : Z} {α : Type} [Fintype α]

abbrev Env (α : Type) := (Fin 7) ⊕ (α ⊕ α)

def Request (W h : Z) (v : Env α → Z) :=
  ∃ H ∈ W, Meets (v (.inl 0)) (v (.inl 1)) (v (.inl 2)) H ∧
    v (.inl 3) ∈ H ∧ Value W H (v (.inl 4)) h ∧
    Value W H (v (.inl 5)) (v (.inl 6)) ∧
    ∀ i, Value W H (v (.inr (.inl i))) (v (.inr (.inr i)))

theorem request_code :
    Expressible (fun W (v : Option (Env α) → Z) => Request W (v none) (v ∘ some)) := by
  unfold Request
  simp only [Function.comp_apply]
  apply Expressible.bound
  apply Expressible.conj
  · apply meets_code
  apply Expressible.conj
  · firstOrder
  apply Expressible.conj
  · apply value_code
  apply Expressible.conj
  · apply value_code
  apply finite_test
  intro i
  apply value_code

/-- Every nearby generic for the second presentation yielding the same
    extension has a first presentation through p, interpreting the chosen
    names as the same parameters and the nearby generic. -/
theorem nearby (d : Base D P R) (b : Base M Q S) (sub : D ⊆ M)
    (top : IsTop Q S q) (old : Generic D P R G) (gen : Generic M Q S g)
    (eq : extension D G = extension M g) (hp : p ∈ G)
    (ht : t ∈ D) (e : val G t = g)
    {u v : α → Z} (hu : InModel D u) (hv : InModel M v) (a : val G ∘ u = v) :
    ∃ s ∈ g, ∀ h, Generic M Q S h → extension M h = extension M g → s ∈ h →
      ∃ H, Generic D P R H ∧ p ∈ H ∧ extension D H = extension D G ∧
        val H t = h ∧ val H ∘ u = v := by
  have k := d.order.conditions
  obtain ⟨A,hA,sweep⟩ := all_names b top (sub k)
  obtain ⟨l,hl,r⟩ := (eval_extension D G A).mp (eq.symm ▸ b.ground gen hA)
  let x : Env α → Z := Sum.elim ![P,R,powers D P,p,t,l,A] (Sum.elim u v)
  have hx : InModel M x := by
    rintro (i|i|i)
    · fin_cases i
      · exact sub k
      · exact sub d.order.order
      · exact sub (d.model.power _ k)
      · exact sub (d.point (old.cond _ hp))
      · exact sub ht
      · exact sub hl
      exact hA
    · exact sub (hu i)
    exact hv i
  have z := d.zf old
  have hG := d.generic_mem old
  have test : Request (extension M g) g x := by
    rw [← eq]
    refine ⟨_,hG,meets_iff.mpr old,hp,(value_iff z hG (d.ground old ht)).mpr e,
      (value_iff z hG (d.ground old hl)).mpr r,fun i => ?_⟩
    exact (value_iff z hG (d.ground old (hu i))).mpr (congrFun a i)
  obtain ⟨s,hs,keep⟩ := open_generic b top gen (V := Request) request_code hx test
  refine ⟨s,hs,?_⟩
  intro h hg same stem
  obtain ⟨H,hH,y,keepP,e₁,e₂,e₃⟩ := keep h hg stem
  have y' : Generic D P R H := meets_iff.mp y
  have f := b.zf hg
  have inc : D ⊆ extension M h := fun _ w => b.ground hg (sub w)
  have lA : val H l = A := (value_iff f hH (inc hl)).mp e₂
  have ht' : val H t = h := (value_iff f hH (inc ht)).mp e₁
  have c : extension M h = extension D G := same.trans eq.symm
  refine ⟨H,y',keepP,?_,ht',funext fun i => (value_iff f hH (inc (hu i))).mp (e₃ i)⟩
  have hG' : G ∈ extension M h := c.symm ▸ hG
  obtain ⟨n,hn,nG⟩ := sweep _ hg G hG' (fun _ e => old.cond _ e)
  have z' := d.zf y'
  have ha : A ∈ extension D H := (eval_extension _ _ _).mpr ⟨_,hl,lA⟩
  have hh : h ∈ extension D H := (eval_extension _ _ _).mpr ⟨_,ht,ht'⟩
  have g' : G ∈ extension D H := nG ▸ val_mem z' hh (z'.trans _ ha hn)
  exact evaluations_eq (eval_extension _ _) (eval_extension _ _) z' z (d.ground y')
    (d.ground old) (c ▸ hH) g'

#print axioms nearby
end
end UniversalDet.MitchellChoice.Reread
