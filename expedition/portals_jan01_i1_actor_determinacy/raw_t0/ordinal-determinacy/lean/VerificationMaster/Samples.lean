import VerificationMaster.Index

namespace VerificationMaster.SC
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Search.Code.Small Measure TA Boundary
variable {M I U J W F A B X Y R x y H T D S : Z} {δ κ η α β : Ord} {p : Z → Z → Prop}

/-- A convenient consequence of supercompactness for any set W. We
keep the support fixed at the full internal powerset. Smallness is an
almost-everywhere property and completeness is tested internally. -/
structure Samples (M W U : Z) (δ : Ord) : Prop where
  ground : W ∈ M
  law : IsMeasure M (powers M W) U
  small : AE U (Fits M δ.toZFSet)
  fine : ∀ x ∈ W, AE U fun s => x ∈ s
  closed : ∀ i ∈ δ.toZFSet, All M U i
  normal : ∀ p, Rule M p → (∀ x ∈ W, AE U (p x)) → AE U fun s => ∀ x ∈ s, p x s

theorem samples (m : ModelsZFC M) (hw : W ∈ M)
    (sk : Sieve.supercompact (Sieve.inside M) δ.toZFSet) :
    ∃ U, Samples M W U δ := by
  have hd : δ.toZFSet ∈ M := sk.1.1.1.1
  obtain ⟨l,k,t,F,hf,e,j⟩ := index m hw hd
  obtain ⟨I,U,hI,h,fine,c⟩ := sk.2 _ (ord_iff.mpr ⟨t,isOrdinal_toZFSet l⟩)
    (k.eq_or_lt.imp (congrArg _) Ordinal.toZFSet_mem_toZFSet_iff.mpr)
  have a := m.1
  have i : I ∈ M := hI
  have u := measure a fine.1
  let f := project W F
  have b : Fn M f := by unfold f project; model
  have w : powers M W ∈ M := a.power _ hw
  have z : AE U fun s => f s ∈ powers M W :=
    .of_all u fun s hs => mem_powers.mpr ⟨b.val (a.trans _ i hs),sep_subset⟩
  let V := push M (powers M W) U f
  have lift {p : Z → Prop} (d : Pred M p) : AE V p ↔ AE U fun s => p (f s) :=
    push_event a u w b z d
  refine ⟨V,hw,push_measure a u w b z,?_,?_,?_,?_⟩
  · have g : AE V (fun y => ∃ s ∈ I, y = f s) :=
      (lift (by model)).mpr (.of_all u fun s hs => ⟨s,hs,rfl⟩)
    obtain ⟨A,p,q⟩ := g
    refine ⟨_,p,fun y hy => ?_⟩
    obtain ⟨s,hs,rfl⟩ := q _ hy
    obtain ⟨a',_,r⟩ := (h s).mp hs
    exact projected a hw hf a' e j r
  · intro x hx
    have v := a.trans _ hw hx
    apply (lift (by model)).mpr
    obtain ⟨A,p,q⟩ := fine.2.1 _ (value e hx)
    exact ⟨_,p,fun s hs => mem_sep.mpr ⟨hx,((q _).mp hs).2⟩⟩
  · intro d hd' p r q
    have o := a.trans _ hd hd'
    have test : Pred M (fun s => ∀ x ∈ d, p x s) :=
      Rel.ball a (Tm.const o) (r.use (Tm.var none) (Tm.var (some ())))
    apply (lift test).mpr
    apply all a u o (c _ hd') (fun x s => p x (f s))
    · exact r.use (Tm.var (some ())) (b.use (Tm.var none))
    exact fun x hx => (lift (r.fixed x (a.trans _ o hx))).mp (q x hx)
  intro p r q
  have step : Rule M (fun n s => ∀ x ∈ W, ev F x = n → p x (f s)) := by
    unfold Rule
    apply Rel.ball a (Tm.const hw)
    apply Rel.imp
    · model
    exact r.use (Tm.var none) (b.use (Tm.var (some none)))
  have good (n : Z) (_ : n ∈ l.toZFSet) : AE U (fun s => ∀ x ∈ W, ev F x = n → p x (f s)) := by
    by_cases k : ∃ x ∈ W, ev F x = n
    · obtain ⟨x,hx,rfl⟩ := k
      have s := (lift (r.fixed x (a.trans _ hw hx))).mp (q x hx)
      refine s.mono u fun i _ hi y hy eq => ?_
      have id := j y x _ (at_iff.mpr (Boundary.entry e hy))
        (at_iff.mpr (eq.symm ▸ Boundary.entry e hx))
      exact id.symm ▸ hi
    exact .of_all u fun _ _ x hx eq => (k ⟨x,hx,eq⟩).elim
  have o := diag a u t fine.2.2 (fun s hs => ((h s).mp hs).2.1) step good
  have d : Pred M (fun s => ∀ x ∈ s, p x s) :=
    Rel.ball a (Tm.var ()) (r.use (Tm.var none) (Tm.var (some ())))
  apply (lift d).mpr
  exact o.mono u fun _ _ k x hx =>
    k _ (mem_sep.mp hx).2 x (mem_sep.mp hx).1 rfl

end
end VerificationMaster.SC
