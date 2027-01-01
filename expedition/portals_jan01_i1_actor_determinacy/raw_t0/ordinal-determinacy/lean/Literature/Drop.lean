import Literature.Tall
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
open Stronger.Category
variable {M T W B₀ : Z}
namespace RankBound

theorem arrange (m : ModelsZF D) (hx : X ∈ D) (hw : W ∈ D) (watch : Watches D X M T)
    (low : ∀ p ∈ X, ∀ i ∈ omegaZ, ∀ b ∈ K, Mark W p i b →
      ∀ a ∈ b, ∃ j ∈ omegaZ, Mark W p j a) :
    ∃ G H, System D X K W G H ∧ ∀ f ∈ M, ∃ i ∈ omegaZ, ev G i = f := by
  obtain ⟨mm,t,v⟩ := watch
  obtain ⟨G,hg,w,q⟩ := mm.list m
  have st : small D (insert ∅ T) := adjoin_countable m (m.adjoin m.empty t.old)
    (small_mono t fun _ a => mem_insert_iff.mpr (.inr a)) (mem_insert _ _)
  obtain ⟨H,hh,r,_⟩ := st.list m
  refine ⟨_,_,⟨hx,hw,hg,hh,?_,low⟩,w⟩
  intro i a p b
  have l : ev (ev G i) p ∈ insert (∅ : Z) T := by
    rcases q i a with e|e
    · exact mem_insert_iff.mpr (.inr (v _ e _ b))
    · rw [e]; simp [ev]
  obtain ⟨j,c,d⟩ := r _ l
  exact ⟨_,c,d.symm⟩

def pool (X K A : Z) := X.sep fun p => ∃ a ∈ K, pair p a ∈ A

theorem decreasing (m : ModelsZF D) (ad : AD D) (k : OmegaOne D K)
    (h : System D X K W G H) (ha : A ∈ D) (tall : Tall X K A)
    (start : ∀ x ∈ X, ∀ t ∈ K, pair x t ∈ below X K A → ∃ j ∈ omegaZ, Mark W x j t)
    (sees : ∀ f ∈ M, ∃ i ∈ omegaZ, ev G i = f) :
    ∃ (p : ℕ → Z) (q : ℕ → Z), Shrink D X p ∧ Stabilized p M ∧
      (∀ n, q n ∈ omegaZ) ∧ ∀ n, Later p fun x =>
       ∃ a ∈ K, ∃ b ∈ K, a ∈ b ∧ Mark W x (q (n+1)) a ∧ Mark W x (q n) b := by
  obtain ⟨r,⟨f,hf,fr⟩,base,step⟩ := recurse (g := advance D X K W G H) m ha (next_fn m k h)
  let j := fun n => best D X K W G H (natZ n) (r n)
  let q := fun n => hd D (j n)
  let p := fun n => pool X K (r n)
  have law (n : ℕ) (x a : Z) : pair x a ∈ r (n+1) ↔
      Desc X K (r n) x a ∧ Mark W x (q n) a ∧
        ev (ev G (natZ n)) x = ev H (tl D (j n)) := by
    rw [step]
    exact part_iff
  have ok (n : ℕ) : Tall X K (r n) ∧
      ∀ x ∈ X, ∀ t ∈ K, pair x t ∈ below X K (r n) → ∃ z ∈ omegaZ, Mark W x z t := by
    induction n with
    | zero => rw [base]; exact ⟨tall,start⟩
    | succ n ih =>
      have old : r n ∈ D := fr n ▸ hf.val (natZ_mem m _)
      have v := step_ok m ad k h (natZ_in_omega n) old ih.1 ih.2
      refine ⟨by rw [step]; exact v.1,?_⟩
      intro x a b _ e
      obtain ⟨_,_,c,r0,l,t⟩ := below_iff.mp e
      exact h.initial _ a _ (hd_mem m v.2) _ r0 ((law _ _ _).mp l).2.1 _ t
  have reads (n : ℕ) : q n ∈ omegaZ :=
    hd_mem m (step_ok m ad k h (natZ_in_omega n) (fr n ▸ hf.val (natZ_mem m n))
      (ok n).1 (ok n).2).2
  have hx := h.hx
  have hk := k.old
  refine ⟨p,q,⟨⟨fun i => pool X K (f i),by unfold pool; model,fun n => congrArg (pool X K) (fr n)⟩,
    ?_,fun _ => sep_subset,?_⟩,?_,reads,?_⟩
  · intro n
    obtain ⟨x,b,t,c,l,_⟩ := (ok n).1 _ (zero_in m k)
    exact ⟨_,mem_sep.mpr ⟨b,_,c,l⟩⟩
  · intro n x a
    obtain ⟨e,b,_,l⟩ := mem_sep.mp a
    exact mem_sep.mpr ⟨e,((law n _ _).mp l).1.2.2.imp fun _ r => ⟨r.1,r.2.1⟩⟩
  · intro g b
    obtain ⟨i,a,rfl⟩ := sees _ b
    obtain ⟨n,rfl⟩ := omegaZ_cases a
    refine ⟨ev H (tl D (j n)),n+1,fun x u => ?_⟩
    obtain ⟨_,_,_,l⟩ := mem_sep.mp u
    exact ((law n _ _).mp l).2.2
  · intro n
    refine ⟨n+2,fun x u => ?_⟩
    obtain ⟨_,a,e,l⟩ := mem_sep.mp u
    obtain ⟨⟨_,_,b,r0,y,t⟩,z,_⟩ := (law (n+1) _ _).mp l
    exact ⟨_,e,_,r0,t,z,((law n _ _).mp y).2.1⟩

end RankBound

end
end UniversalDet.Literature
