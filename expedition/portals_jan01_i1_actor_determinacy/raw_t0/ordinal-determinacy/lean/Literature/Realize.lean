import Literature.Closure
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000
open Boundary.ChoiceGame Stronger.Cone Companion Classical
variable {M N T W : Z} {p : ℕ → Z}
namespace Game

variable {r t : Seat}

theorem finite_bound (o : A.IsOrdinal) (l : Limit A) (e : All D A t x) (n : ℕ) :
    ∃ b ∈ A, Before D b t (natZ n) x := by
  induction n with
  | zero =>
    obtain ⟨i,h,_⟩ := l.1
    exact ⟨_,h,fun j t => by simp [natZ] at t⟩
  | succ n ih =>
    obtain ⟨b,hb,f⟩ := ih
    obtain ⟨a,ha,g⟩ := e _ (natZ_in_omega n)
    have u := l.2 a ha
    have w : b ∪ insert a a ∈ A := by
      rcases either_union (o.mem hb) (o.mem u) with y|y <;> rwa [y]
    refine ⟨_,w,?_⟩
    rw [natZ_step]
    intro i h
    rcases mem_insert_iff.mp h with rfl|p
    · exact ⟨_,mem_union.mpr (.inr (mem_insert _ _)),g⟩
    obtain ⟨_,v,k⟩ := f i p
    exact ⟨_,mem_union.mpr (.inl v),k⟩

theorem total_sub (m : ModelsZF D) (k : OmegaOne D K) (a : A ∈ K) (h : All D A r x) :
    total D K r x ⊆ A := by
  intro j e
  obtain ⟨b,d,u⟩ := mem_sUnion.mp e
  obtain ⟨i,l,rfl⟩ := im_iff.mp d
  obtain ⟨b,hb,p⟩ := h i l
  rw [read_eq m k (k.ord.mem_trans hb a) p] at u
  exact (k.ord.mem a).mem_trans u hb

theorem plays_all (m : ModelsZF D) (ad : AD D) (k : OmegaOne D K)
    (a : A ∈ K) (l : Limit A) :
    ∃ y ∈ Cantor D, ∀ (r : Seat) (x : Z), side r x = y → All D A r x ∧ total D K r x = A := by
  obtain ⟨i,g,_⟩ := l.1
  obtain ⟨F,hf,u,c⟩ := lists_of_count (k.small _ a) m
  let H := pad omegaZ A F i
  have oh : H ∈ D := pad_mem m m.omega_mem (m.trans _ k.old a) hf g
  have fn : IsFunc omegaZ A H := pad_func u g
  have fn' : IsFunc omegaZ K H := by
    refine ⟨?_,fn.2⟩
    intro z hz
    obtain ⟨x,b,y,d,rfl⟩ := mem_prod.mp (fn.1 hz)
    exact pair_mem_prod.mpr ⟨b,k.ord.mem_trans d a⟩
  obtain ⟨G,hg,q,w⟩ := code_sequence m ad k oh fn'
  refine ⟨_,join_real m hg,fun r x t => ?_⟩
  have valid (j : Z) (hj : j ∈ omegaZ) : Codes D (out D r j x) (ev H j) := by
    rw [out,t,unjoin m hj (value q hj)]
    exact w j hj
  have all : All D A r x := fun _ e => ⟨_,value fn e,valid _ e⟩
  refine ⟨all,ZFSet.ext fun z => ⟨fun b => total_sub m k a all b,fun hz => ?_⟩⟩
  obtain ⟨j,hj,v⟩ := c _ (l.2 z hz)
  have b := ev_eq (isFunc_iff.mp fn).2.1 (pad_keeps hj (l.2 z hz) v)
  have y := (read_eq m k (value fn' hj) (valid _ hj)).trans b
  exact mem_sUnion.mpr ⟨_,im_iff.mpr ⟨_,hj,y⟩,mem_insert _ _⟩

theorem realizes (m : ModelsZF D) (ad : AD D) (k : OmegaOne D K)
    (hx : X ∈ D) (c : Complete D X) (seq : X ⊆ sequences D omegaZ)
    (g : ∀ x ∈ X, Good D K r t x)
    (respond : ∀ y ∈ Cantor D, ∃ x ∈ X, side t x = y) :
    ∃ B ∈ D, Club K B ∧ ∀ A ∈ B, ∃ x ∈ X,
      All D K t x ∧ All D K r x ∧ total D K t x = A ∧ total D K r x ⊆ A := by
  have step := fun (a : Z) (ha : a ∈ K) => cutoff_spec m ad k ha hx c seq g
  obtain ⟨e,w⟩ := points_club m ad k (cutoff_fn m k hx r t) fun a ha => (step a ha).1
  refine ⟨_,e,w,?_⟩
  intro A b
  obtain ⟨a,l,q⟩ := mem_sep.mp b
  obtain ⟨y,h,tall⟩ := plays_all m ad k a l
  obtain ⟨x,z,v⟩ := respond _ h
  obtain ⟨p,u⟩ := tall _ _ v
  have at' : All D K t x := by
    intro i hi
    obtain ⟨_,d,o⟩ := p i hi
    exact ⟨_,k.ord.mem_trans d a,o⟩
  have ar := good_all (g x z) p (k.ord.subset_of_mem a)
  refine ⟨_,z,at',ar,u,total_sub m k a ?_⟩
  intro i hi
  obtain ⟨n,rfl⟩ := omegaZ_cases hi
  obtain ⟨b,d,f⟩ := finite_bound (k.ord.mem a) l p (n+1)
  rw [natZ_step] at f
  obtain ⟨j,l',e'⟩ := ar _ hi
  have b' := (step b (k.ord.mem_trans d a)).2 _ hi x z f j l' e'
  exact ⟨_,(k.ord.mem a).mem_trans b' (q b d),e'⟩

end Game

end
end UniversalDet.Literature
