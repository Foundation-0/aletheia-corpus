import Foundations.HullSample

/-! Closure under internal sequences passes to the transitive
collapse. The inverse is the identity on the original support. -/
namespace UniversalDet.Foundations.Hull
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
open Comparison.Hull

theorem down_model (d : D.IsTransitive) (x : ModelsZFC X) (a : omegaZ ∈ D)
    (e : Elementary (fun _ => False) D X j) : ModelsZFC D :=
  let v := Limit.Down.model e d x.1 a
  ⟨v,(e.choice v x.1).mpr x.2⟩

theorem sub_model (t : J.IsTransitive) (p : J ⊆ H) : J ⊆ model H :=
  fun _ i => mem_model.mpr ⟨_,p i,Comparison.Hull.fixed H t p _ i⟩

theorem fix (t : J.IsTransitive) (p : J ⊆ H) (h : TraceExtensional H)
    (i : x ∈ J) : uncollapse H x = x := by
  have e := uncollapse_collapse h (p i)
  rwa [Comparison.Hull.fixed H t p _ i] at e

theorem image_seq (m : ModelsZF M) (g : graphOn D j ∈ M) {f : ℕ → Z}
    (a : seqZ f ∈ M) (p : ∀ n, f n ∈ D) : seqZ (j ∘ f) ∈ M := by
  let T : Forcing.Binary (Fin 2) := fun W v n z =>
    ∃ y ∈ W, pair n y ∈ v 0 ∧ pair y z ∈ v 1
  have c : Definable T := by intro β v n z; unfold T; firstOrder
  have w (i) : j (f i) ∈ M := snd_in m.trans
    (m.trans _ g (pair_graphOn.mpr ⟨p i,rfl⟩))
  apply Lift.sequence m c (v := ![seqZ f,graphOn D j])
    (by intro i; fin_cases i; exact a; exact g) _ w
  intro i z _
  constructor
  · rintro ⟨_,_,h,k⟩
    obtain rfl := (seqZ_apply f i _).mp h
    exact (pair_graphOn.mp k).2.symm
  intro e
  have l := (seqZ_apply f i _).mpr rfl
  exact ⟨_,snd_in m.trans (m.trans _ a l),l,pair_graphOn.mpr ⟨p i,e.symm⟩⟩

theorem reflect_seq (d : ModelsZF D) (t : X.IsTransitive)
    (e : Elementary (fun _ => False) D X j) (b : ∀ n, j (natZ n) = natZ n)
    {f : ℕ → Z} (p : ∀ n, f n ∈ D) (h : a ∈ D) (q : j a = seqZ (j ∘ f)) :
    a = seqZ f := by
  have k (n) := d.ordered (natZ_mem d n) (p n)
  have l (n) : j (pair (natZ n) (f n)) = pair (natZ n) (j (f n)) := by
    rw [e.ordered d.trans t (natZ_mem d n) (p n) (k n),b]
  ext x
  constructor
  · intro i
    have u := d.trans _ h i
    have v := (e.mem u h).mp i
    rw [q] at v
    obtain ⟨n,r⟩ := mem_range.mp v
    have y : pair (natZ n) (f n) = x :=
      (e.2 2 (.eq 0 1) ![pair (natZ n) (f n),x] (by intro i; fin_cases i; exact k n; exact u)).mpr
        ((l n).trans r)
    exact mem_range.mpr ⟨n,y⟩
  intro i
  obtain ⟨n,rfl⟩ := mem_range.mp i
  apply (e.mem (k n) h).mpr
  rw [l,q]
  exact (seqZ_apply _ _ _).mpr rfl

theorem closed (m : ModelsZFC M) (x : ModelsZFC X) (h : H ∈ M) (s : H ⊆ X)
    (t : Level omegaZ J) (p : J ⊆ H) (w : Witnesses H X (fun _ => False))
    (c : Lift.Closed M H) : ModelsZFC (model H) ∧ Lift.Closed M (model H) := by
  have e := elementary x.1.trans s w
  have g := trace_extensional x.1.trans s w
  have v := down_model (transitive H) x (sub_model t.trans p t.1) e
  refine ⟨v,?_⟩
  intro f a k
  have y := c _ (image_seq m.1 (inverse m h g) a k) (fun n => (uncollapse_spec (k n)).1)
  have i := mem_model.mpr ⟨_,y,rfl⟩
  have z := reflect_seq v.1 x.1.trans e (fun n => fix t.trans p g
    (t.trans _ t.1 (natZ_in_omega n))) k i (uncollapse_collapse g y)
  rwa [← z]

end
end UniversalDet.Foundations.Hull
