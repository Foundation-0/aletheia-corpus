import Foundations.TowerCompatible

/-! A failure of well-foundedness produces a descending path on a
bounded ground set of codes. Reflection gives a name for such a path. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
variable {l t : Rep M κ}

theorem Same.acc (u : Run M κ g) (e : Same g l t)
    (h : Acc (Belongs g) l) : Acc (Belongs g) t :=
  Acc.intro _ (fun _ k => h.inv (e.symm.right u k))

theorem Run.bad_start (u : Run M κ g) (h : ¬ WellFounded (Belongs g : Rep M κ → Rep M κ → Prop)) :
    ∃ B ∈ M, B.IsTransitive ∧ B.Nonempty ∧ ∃ f : Rep M κ, f.Into B ∧ ¬ Acc (Belongs g) f := by
  obtain ⟨f,z⟩ := not_forall.mp (show ¬ ∀ f : Rep M κ, Acc (Belongs g) f from
    fun k => h ⟨k⟩)
  obtain ⟨B,hb,v,hf,e⟩ := u.model.1.bound f.member u.model.1.empty
  have n : B.Nonempty := ⟨_,e⟩
  obtain ⟨t,r,k⟩ := f.bounded u.model.1 hb n
  have a : Same g t f := u.always (fun _ b =>
    k _ b (snd_in v (v _ hf (f.entry u.model.1 b))))
  exact ⟨_,hb,v,n,_,r,fun l => z (a.acc u l)⟩

theorem Run.bad_next (u : Run M κ g) (hb : B ∈ M) (v : B.IsTransitive) (n : B.Nonempty)
    (e : l.Into B) (z : ¬ Acc (Belongs g) l) :
    ∃ t : Rep M κ, (t.Into B ∧ ¬ Acc (Belongs g) t) ∧ Belongs g t l := by
  obtain ⟨f,h⟩ := not_forall.mp (show ¬ ∀ f, Belongs g f l → Acc (Belongs g) f from
    fun k => z (Acc.intro _ k))
  obtain ⟨k,b⟩ := not_imp.mp h
  obtain ⟨t,r,d⟩ := f.bounded u.model.1 hb n
  have a : Same g t f := Event.mono k (fun _ j w =>
    d _ j (v _ (e.get u.model.1 j) w))
  exact ⟨_,⟨r,fun w => b (a.acc u w)⟩,a.symm.left u k⟩

theorem Run.bad_path (u : Run M κ g) (h : ¬ WellFounded (Belongs g : Rep M κ → Rep M κ → Prop)) :
    ∃ B ∈ M, ∃ f : Play (Letter (roster M κ B)), playZ f ∈ extension M g ∧
      ∀ i, pair (f i).val (f (i+1)).val ∈ diagram M κ g B := by
  obtain ⟨B,hb,v,n,t,r,k⟩ := u.bad_start h
  let Bad := {f : Rep M κ // f.Into B ∧ ¬ Acc (Belongs g) f}
  have next (l : Bad) : ∃ w : Bad, Belongs g w.val l.val := by
    obtain ⟨f,j,p⟩ := u.bad_next hb v n l.property.1 l.property.2
    exact ⟨⟨_,j⟩,p⟩
  let d : ℕ → Bad := Nat.rec ⟨_,r,k⟩ (fun _ a => (next a).choose)
  let c : Play (Letter (roster M κ B)) := fun i =>
    ⟨_,(d i).property.1.mem u.model.1 u.card⟩
  have step (i) : pair (c i).val (c (i+1)).val ∈ diagram M κ g B :=
    (u.edge (d i).property.1 (d (i+1)).property.1).mpr (next (d i)).choose_spec
  have m := u.forcing.zfc u.gen u.model.2
  obtain ⟨f,hf,_,s⟩ := Foundation.chain_reflection m.1 m.2
    (u.forcing.ground u.gen (roster_mem u.model.1 u.card hb)) (u.diagram_mem hb) c step
  exact ⟨_,hb,_,hf,s⟩

end
end UniversalDet.Foundations.Tower
