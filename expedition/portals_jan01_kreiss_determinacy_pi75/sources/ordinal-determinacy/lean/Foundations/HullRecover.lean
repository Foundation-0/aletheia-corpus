import Foundations.HullCompress

/-! Recover a transitive set in a different model using only the
membership relation between indices of an internal enumeration. -/
namespace UniversalDet.Foundations.Hull
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
open Limit.Packing

def Trace : Forcing.Binary (Fin 2) := fun _ v i j =>
  ∃ a ∈ v 0, ∃ b ∈ v 0, pair i a ∈ v 1 ∧ pair j b ∈ v 1 ∧ b ∈ a

def code (M J X F : Z) := Tower.relation Trace M ![X,F] J J

theorem code_mem (m : ModelsZF M) (j : J ∈ M) (x : X ∈ M) (f : F ∈ M)
    (l : Level omegaZ J) : code M J X F ∈ ambient M J := by
  have c : Definable Trace := by intro β v i k; unfold Trace; firstOrder
  apply small_mem (relation_mem m c (v := ![X,F]) (by intro i; fin_cases i; exact x; exact f) j j)
  intro p h
  obtain ⟨_,i,_,k,rfl⟩ := mem_prod.mp (mem_sep.mp h).1
  exact l.2.2 _ i _ k

theorem trace_founded (u : IsFunc J X F) : Lift.Founded Q J (code M J X F) := by
  intro f _ g
  have h (a : Z) (n : ℕ) (v : pair (f n).val a ∈ F) : False := by
    induction a using ZFSet.inductionOn generalizing n with
    | _ a ih =>
      obtain ⟨_,_,_,_,_,_,b,c,p⟩ := relation_iff.mp (g n)
      obtain rfl := isFunc_unique u v b
      exact ih _ p _ c
  obtain ⟨_,b,_⟩ := u.2 _ (f 0).property
  exact h _ 0 b

theorem decoded (t : X.IsTransitive) (v : Approx.Surjects J X F)
    (c : Lift.Collapse Q J (code M J X F) D k) : X = D := by
  have h (x : Z) (i : x ∈ X) (a : Z) (b : a ∈ J) (g : pair a x ∈ F) : k a = x := by
    induction x using ZFSet.inductionOn generalizing a with
    | _ x ih =>
      ext y
      rw [c.members _ b]
      constructor
      · rintro ⟨z,u,r,rfl⟩
        obtain ⟨_,_,_,_,_,p,e,f,d⟩ := relation_iff.mp r
        obtain rfl := isFunc_unique v.1 g e
        rwa [ih _ d p _ u f]
      intro l
      obtain ⟨_,u,e⟩ := v.2 _ (t _ i l)
      exact ⟨_,u,relation_iff.mpr ⟨b,u,_,i,_,t _ i l,g,e,l⟩,ih _ l (t _ i l) _ u e⟩
  ext x
  rw [c.range]
  constructor
  · intro i
    obtain ⟨_,b,e⟩ := v.2 _ i
    exact ⟨_,b,h _ i _ b e⟩
  rintro ⟨_,b,rfl⟩
  obtain ⟨_,e,_⟩ := v.1.2 _ b
  have i := (pair_mem_prod.mp (v.1.1 e)).2
  rwa [h _ i _ b e]

theorem recover (m : ModelsZF M) (q : ModelsZFC Q) (j : J ∈ M) (w : J ∈ Q)
    (l : Level omegaZ J) (p : ambient M J ⊆ ambient Q J)
    (x : X ∈ M) (t : X.IsTransitive) (e : Lists M J X) : X ∈ Q := by
  by_cases a : X.Nonempty
  · obtain ⟨_,f,u,g⟩ := e
    obtain ⟨_,i,h⟩ := UniversalDet.Columns.total m j x a f u g
    have d := (mem_inter.mp (p (code_mem m j x i l))).2
    obtain ⟨_,_,c⟩ := Lift.collapse q w d (trace_founded h.1)
    rw [decoded t h c]
    exact c.target
  have eq : X = ∅ := by
    ext z
    exact ⟨fun i => (a ⟨_,i⟩).elim,fun i => (notMem_empty _ i).elim⟩
  exact eq.symm ▸ q.1.empty

end
end UniversalDet.Foundations.Hull
