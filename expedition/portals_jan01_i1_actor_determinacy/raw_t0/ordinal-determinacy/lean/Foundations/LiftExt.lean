import Foundations.LiftTruth

/-! Pointwise equality agrees with extensional equality, before
making any use of well-foundedness. -/
namespace UniversalDet.Foundations.Lift
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}

namespace Scale
variable (d : Scale Q I R J j)
include d

theorem equal_at (h : a ∈ J) (v : ι → Term Q I) [Fintype ι] (i k : ι) :
    Lift.Same j (on (v i) h) (on (v k) h) ↔ TrueAt j a (.eq i k) v :=
  d.diag h (equal_mem d.source.1 d.lo _ _) (Lift.point_mem d.source.1 d.lo (.eq i k) v)
    (fun _ _ => Iff.rfl)

theorem member_at (h : a ∈ J) (v : ι → Term Q I) [Fintype ι] (i k : ι) :
    Lift.Belongs j (on (v i) h) (on (v k) h) ↔ TrueAt j a (.mem i k) v :=
  d.diag h (member_mem d.source.1 d.lo _ _) (Lift.point_mem d.source.1 d.lo (.mem i k) v)
    (fun _ _ => Iff.rfl)

def Diff (i k : Fin 2) : Form (Option (Fin 2)) :=
  (.conj (.mem none (some i)) (.neg (.mem none (some k))))

theorem no_diff (h : a ∈ J) (v : Fin 2 → Term Q I) (i k : Fin 2)
    (s : ∀ l, Lift.Belongs j l (on (v i) h) → Lift.Belongs j l (on (v k) h)) :
    TrueAt j a (Diff i k).ex.neg v := by
  apply (d.neg h _ v).mpr
  intro z
  obtain ⟨f,g⟩ := (d.exists_term h _ v).mp z
  obtain ⟨b,t⟩ := (d.conj h (.mem none (some i)) (.neg (.mem none (some k))) _).mp g
  exact (d.neg h _ _).mp t ((d.member_at h _ none (some k)).mp
    (s _ ((d.member_at h _ none (some i)).mpr b)))

theorem ext_at (h : a ∈ J) (f g : Term Q I)
    (s : ∀ l, Lift.Belongs j l (on f h) ↔ Lift.Belongs j l (on g h)) :
    Lift.Same j (on f h) (on g h) := by
  let v := ![f,g]
  have t := (d.conj h (Diff 0 1).ex.neg (Diff 1 0).ex.neg v).mpr
    ⟨d.no_diff h v 0 1 (fun l => (s l).mp),d.no_diff h v 1 0 (fun l => (s l).mpr)⟩
  apply (d.equal_at h v 0 1).mpr
  apply d.mono h (Lift.point_mem d.source.1 d.lo ((Diff 0 1).ex.neg.conj (Diff 1 0).ex.neg) v)
      (Lift.point_mem d.source.1 d.lo (.eq 0 1) v) _ t
  intro x i e
  change f.get x = g.get x
  ext y
  exact ⟨fun z => Classical.byContradiction fun l =>
    e.1 ⟨_,d.source.1.trans _ (f.maps i) z,z,l⟩,
    fun z => Classical.byContradiction fun l => e.2 ⟨_,d.source.1.trans _ (g.maps i) z,z,l⟩⟩

theorem trans {f g h : Point Q I J} (p : Lift.Same j f g) (q : Lift.Same j g h) :
    Lift.Same j f h :=
  d.join f.inside g.inside h.inside (equal_mem d.source.1 d.lo _ _)
    (equal_mem d.source.1 d.lo _ _) (equal_mem d.source.1 d.lo _ _)
    (fun _ _ _ _ _ _ e r => Eq.trans e r) p q

theorem ext {f g : Point Q I J} :
    Lift.Same j f g ↔ ∀ l, Lift.Belongs j l f ↔ Lift.Belongs j l g := by
  refine ⟨fun e _ => ⟨d.subst_right e,d.subst_right (d.symm e)⟩,?_⟩
  intro s
  obtain ⟨p,u,_⟩ := d.first f.inside g.inside f.fn
  obtain ⟨q,v,_⟩ := d.second f.inside g.inside g.fn
  exact d.trans u (d.trans (d.ext_at _ p q (fun l =>
    ⟨fun r => d.subst_right v ((s l).mp (d.subst_right (d.symm u) r)),
     fun r => d.subst_right u ((s l).mpr (d.subst_right (d.symm v) r))⟩)) (d.symm v))

end Scale
end
end UniversalDet.Foundations.Lift
