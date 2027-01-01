import Foundations.AuxiliaryDepth

/-! Every sufficiently high request is legal after the last
proposal it contains. The bound covers all the earlier records. -/
namespace UniversalDet.Foundations.Auxiliary
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion
variable {M I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {d : Game M K X U F} {x : Play (Letter X)}
  {r : Play (Letter (Positions M K))} {v w : Play (Letter K)}

theorem Valid.cover (h : Valid d x r v w) {n : ℕ} (i : (v n).val ∈ I) (t : Level omegaZ I) :
    X ∈ I ∧ (r (n+1)).val ⊆ I := by
  obtain ⟨a,b,J,B,_,_,e,_,y,_,s,_⟩ := shape d.cut (h.admitted n)
  have g := snd_in t.trans (show proposal a b J B ∈ I from e ▸ i)
  have j := fst_in t.trans g
  have z := t.trans _ j y
  have u := t.trans _ (snd_in t.trans g) (h.answer n a b J B e)
  refine ⟨z,?_⟩
  intro q r'
  rw [h.history,posZ_mem_iff] at r'
  obtain ⟨k,l,rfl⟩ := r'
  have l' : k ≤ n := by simpa [History,Search.prefix_length] using l
  have eq : (History d x v w (n+1))[k].val = record (v k).val (w k).val (x k).val := by
    simp only [History,prefixAt,List.getElem_ofFn,note]
  rw [eq]
  rcases l'.eq_or_lt with rfl | lt
  · exact t.2.2 _ (t.trans _ t.1 (natZ_in_omega _)) _
      (t.2.2 _ i _ (t.2.2 _ u _ (t.trans _ z (x _).property)))
  exact t.trans _ j (s ((entry_iff d.cut (v k).property (w k).property (d.sub (x k).property)).mp
    (h.entry lt)))

theorem Valid.follows (h : Valid d x r v w) {i k n : ℕ} (j : Challenge K i (v k).val)
    (l : k ≤ n) (u : I ∈ K) (a : A ∈ K)
    (p : Stretch.Presents K omegaZ (w k).val (pair (x i).val (pair I A))) :
    FollowsEdge K omegaZ (moves K) (r (n+1)).val (natZ (i+1)) (natZ (k+1)) (pair I A) := by
  have b := h.depth_le j
  obtain ⟨m,_,_,y,z,e⟩ := j
  have c := d.cut.ordered (d.sub (x i).property) (d.cut.ordered u a)
  exact ⟨_,natZ_in_omega i,_,natZ_in_omega k,(succ_iff _ _).mpr rfl,(succ_iff _ _).mpr rfl,
    b.lt_or_eq.imp natZ_lt.mpr natZ_inj.mpr,_,(v k).property,_,(w k).property,_,d.sub (x k).property,
    h.entry (Nat.lt_succ_of_le l),⟨_,natZ_in_omega m,_,d.cut.ordered y z,(tag_iff d.cut).mpr e⟩,
    _,(v i).property,_,(w i).property,_,d.sub (x i).property,h.entry (Nat.lt_succ_of_le (b.trans l)),
    _,c,rfl,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨(w k).property,c⟩,p⟩⟩

theorem Valid.run {d : Game M K X (upper M K T E t) F} (h : Valid d x r v w) :
    Run M K T E (legal M K X (upper M K T E t)) t
      (fun i => (x i).val) (fun i => (r i).val) (fun i => (v i).val) (fun i => (w i).val) := by
  refine ⟨?_,h.progress,h.answer,?_⟩
  · have g := h.admitted 0
    rw [h.history,show History d x v w 0 = [] by simp [History,prefixAt]] at g
    exact root_legal d.cut g
  intro i k j n l I u A a b y s p
  obtain ⟨z,c⟩ := h.cover b y
  have g := proposal_mem d.cut (i+1) (k+1) u a
  exact legal_iff.mpr ⟨(r (n+1)).property,g,_,natZ_in_omega (i+1),_,natZ_in_omega (k+1),
    _,u,_,a,_,d.cut.ordered u a,rfl,(tag_iff d.cut).mpr rfl,y,z,fun _ e => s e,fun _ e => c e,
    .inr (h.follows j l u a p)⟩

end
end UniversalDet.Foundations.Auxiliary
