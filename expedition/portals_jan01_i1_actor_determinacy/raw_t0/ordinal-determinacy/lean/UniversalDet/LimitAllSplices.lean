import UniversalDet.LimitSplice

/-!
# Splicing before and after taking the presentation

The bounded stages are first-order parameters of the higher ambient
hull. This permits transferring the arbitrary-cut splicing result even
when the full order is a proper class over the original ground.
-/
namespace UniversalDet.Limit.Family
noncomputable section
open ZFSet Forcing
variable {E P R : Z} {r : Recurrence.Rule}

theorem Universal.splices (l : Universal r) (b : Basis E)
    (c : Recurrence.Code r) (u : UnionOrder (presentation c) E P R) (o : Laws P R) :
    Successor.Splices (presentation c) E P R := by
  intro i A S t h
  obtain ⟨L,ct,k⟩ := b.tables
  let vals : Fin 7 → Z := ![E,P,R,i.toZFSet,A,S,t]
  obtain ⟨M,N,π,m,_,names,_⟩ :=
    high_separating (ct.union (Set.countable_range vals)) (fun _ _ => False)
  have n (j : Fin 7) : Named M π (vals j) := names _ (Or.inr (Set.mem_range_self j))
  obtain ⟨D,hd,ed⟩ := n 0
  obtain ⟨X,hx,ex⟩ := n 1
  obtain ⟨Y,hy,ey⟩ := n 2
  obtain ⟨I,hi,ei⟩ := n 3
  obtain ⟨F,hf,ef⟩ := n 4
  obtain ⟨G,hg,eg⟩ := n 5
  obtain ⟨z,hz,ez⟩ := n 6
  change π D = E at ed
  change π X = P at ex
  change π Y = R at ey
  change π I = i.toZFSet at ei
  change π F = A at ef
  change π G = S at eg
  change π z = t at ez
  obtain ⟨a,rfl,ea⟩ := Seed.pull_ordinal m hi ei
  have d := k m hd ed (fun x h => names _ (Or.inl h))
  obtain ⟨T,w⟩ := l _ d (m.count.mono (m.left _ hd))
  have q : ModelsZF (π D) := ed.symm ▸ b.model
  have j : Laws (π X) (π Y) := by rwa [ex,ey]
  have v : UnionOrder (presentation c) (π D) (π X) (π Y) := by rwa [ed,ex,ey]
  have h' : CutOrder (presentation c) (π D) (π X) (π Y) (up π a) (π F) (π G) (π z) := by
    rwa [ed,ex,ey,ea,ef,eg,ez]
  have p := w.splices (m.union hd hx hy j v) (m.laws_down hx hy j) a F G z
    (m.cut hd hx hy hi hf hg hz q h')
  have t' := (Successor.paste_transfer m hx hy hf hg).mp p
  rwa [ex,ey,ef,eg] at t'

end
end UniversalDet.Limit.Family
