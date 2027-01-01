import Literature.Boxes
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Propagation
variable {S T E H' U' V' L' : Z}



theorem naturals (m : ModelsZF D) : Emb D (prod omegaZ omegaZ) omegaZ := by
  have t := table_mem m
  refine ⟨_,t,?_,?_⟩
  · intro p a
    obtain ⟨i,b,j,c,rfl⟩ := mem_prod.mp a
    exact num_mem m b c
  intro p a q b h
  obtain ⟨i,u,j,v,rfl⟩ := mem_prod.mp a
  obtain ⟨k,r,l,s,rfl⟩ := mem_prod.mp b
  obtain ⟨rfl,rfl⟩ := (num_inj m u v r s).mp h
  rfl

theorem shrink (m : ModelsZF D) (ha : A ∈ D) (w : omegaZ ⊆ A) :
    Emb D (insert A A) A := by
  have d := m.omega_mem
  have z := natZ_mem m 0
  let f := fun x : Z => if x = A then natZ 0 else if x ∈ omegaZ then insert x x else x
  have g : Fn D f := by unfold f; uniform
  have map (x : Z) (a : x ∈ insert A A) : f x ∈ A := by
    rcases mem_insert_iff.mp a with e|e
    · simp only [f,e,ite_true]
      exact w (natZ_in_omega _)
    unfold f
    rw [ite_eq_right (show x ≠ A from fun r => mem_irrefl _ (r ▸ e))]
    split
    · obtain ⟨n,rfl⟩ := omegaZ_cases ‹x ∈ omegaZ›
      rw [← natZ_step]
      exact w (natZ_in_omega _)
    exact e
  have on (n : ℕ) : f (natZ n) = natZ (n+1) := by
    have h := w (natZ_in_omega n)
    have e : natZ n ≠ A := fun p => mem_irrefl _ (p ▸ h)
    simp only [f,e,ite_false,natZ_in_omega,ite_true,natZ_step]
  have nat {x : Z} (h : x ∈ omegaZ) : f x ∈ omegaZ := by
    obtain ⟨n,rfl⟩ := omegaZ_cases h
    rw [on]
    exact natZ_in_omega _
  have outside {x : Z} (a : x ∈ A) (b : x ∉ omegaZ) : f x = x := by
    have e : x ≠ A := fun p => mem_irrefl _ (p ▸ a)
    simp [f,e,b]
  have fresh {x : Z} (a : x ∈ A) : f x ≠ f A := by
    rw [show f A = natZ 0 by simp [f]]
    by_cases e : x ∈ omegaZ
    · obtain ⟨n,rfl⟩ := omegaZ_cases e
      rw [on]
      simp [natZ_inj]
    rw [outside a e]
    exact fun h => e (h.symm ▸ natZ_in_omega 0)
  apply emb_of_fn m (m.adjoin ha ha) g map
  intro x a y b e
  rcases mem_insert_iff.mp a with rfl|a <;> rcases mem_insert_iff.mp b with rfl|b
  · rfl
  · exact (fresh b e.symm).elim
  · exact (fresh a e).elim
  by_cases k : x ∈ omegaZ <;> by_cases t : y ∈ omegaZ
  · obtain ⟨i,rfl⟩ := omegaZ_cases k
    obtain ⟨j,rfl⟩ := omegaZ_cases t
    simpa only [on,natZ_inj,Nat.succ.injEq] using e
  · rw [outside b t] at e
    exact (t (e ▸ nat k)).elim
  · rw [outside a k] at e
    exact (k (e.symm ▸ nat t)).elim
  rwa [outside a k,outside b t] at e

theorem reduce_square (m : ModelsZF D) (hk : K ∈ D) (sub : A ⊆ K)
    (t : Emb D K A) (w : Emb D (prod A A) A) : Emb D (prod K K) K := by
  obtain ⟨F,hf,f,l⟩ := t
  obtain ⟨G,hg,u,p⟩ := w
  let g := fun x => pair (ev F (left x)) (ev F (right x))
  have k : Fn D g := by unfold g left right; model
  have e (x : Z) (b : x ∈ prod K K) : g x ∈ prod A A := by
    obtain ⟨i,a,j,c,rfl⟩ := mem_prod.mp b
    simp only [g,left_pair,right_pair]
    exact pair_mem_prod.mpr ⟨f _ a,f _ c⟩
  apply emb_of_fn m (m.product hk hk) (q := fun x => ev G (g x)) (by model)
    fun x b => sub (u _ (e x b))
  intro x a y b h
  have eq := p _ (e x a) _ (e y b) h
  obtain ⟨i,ai,j,c,rfl⟩ := mem_prod.mp a
  obtain ⟨r,d,s,t,rfl⟩ := mem_prod.mp b
  simp only [g,left_pair,right_pair,pair_inj] at eq
  rw [l _ ai _ d eq.1,l _ c _ t eq.2]


theorem boxes (m : ModelsZF D) (hk : K ∈ D) (o : K.IsOrdinal) (wo : omegaZ ∈ K)
    (sq : ∀ i ∈ K, omegaZ ⊆ i → Emb D (prod i i) i)
    (no : ∀ i ∈ K, omegaZ ⊆ i → ¬ Emb D K i) :
    ∀ i ∈ K, ∃ j ∈ K, i ∈ j ∧ ¬ Emb D K (prod j j) := by
  have omega : omegaZ.IsOrdinal := isOrdinal_toZFSet _
  intro i hi
  rcases (o.mem hi).mem_trichotomous omega with e|e|e
  · refine ⟨omegaZ,wo,e,?_⟩
    rintro ⟨F,hF,f,k⟩
    obtain ⟨G,hG,g,l⟩ := naturals m
    apply no _ wo (fun _ t => t)
    apply emb_of_fn m hk (q := fun x => ev G (ev F x)) (by model)
      (fun _ t => g _ (f _ t))
    exact fun _ a _ b z => k _ a _ b (l _ (f _ a) _ (f _ b) z)
  all_goals
    have t : omegaZ ⊆ i := by
      first
      | subst i; exact fun _ r => r
      | exact fun _ r => (o.mem hi).mem_trans r e
    have next : ∃ j ∈ K, i ∈ j := by
      by_contra! none
      apply no _ hi t
      apply (shrink m (m.trans _ hk hi) t).down
      intro x a
      rcases (o.mem a).mem_trichotomous (o.mem hi) with r|r|r
      · exact mem_insert_of_mem _ r
      · exact mem_insert_iff.mpr (.inl r)
      exact (none _ a r).elim
    obtain ⟨j,hj,d⟩ := next
    have v : omegaZ ⊆ j := fun _ a => (o.mem hj).mem_trans (t a) d
    refine ⟨_,hj,d,?_⟩
    rintro ⟨F,hF,f,k⟩
    obtain ⟨G,hG,g,l⟩ := sq _ hj v
    apply no _ hj v
    apply emb_of_fn m hk (q := fun x => ev G (ev F x)) (by model)
      (fun _ t => g _ (f _ t))
    exact fun _ a _ b z => k _ a _ b (l _ (f _ a) _ (f _ b) z)

theorem pairing (m : ModelsZF D) (hk : K ∈ D) (o : K.IsOrdinal) (w : omegaZ ⊆ K) :
    Emb D (prod K K) K := by
  induction K using ZFSet.mem_wf.induction with
  | h K ih =>
    have omega : omegaZ.IsOrdinal := isOrdinal_toZFSet _
    rcases (omega.subset_iff_eq_or_mem o).mp w with rfl|wo
    · exact naturals m
    by_contra bad
    have sq (i : Z) (e : i ∈ K) (u : omegaZ ⊆ i) :=
      ih i e (m.trans _ hk e) (o.mem e) u
    have no (i : Z) (e : i ∈ K) (u : omegaZ ⊆ i) : ¬ Emb D K i :=
      fun p => bad (reduce_square m hk (fun _ t => o.mem_trans t e) p (sq i e u))
    exact bad (local_square m hk o (boxes m hk o wo sq no))

def Initial (D K : Z) := omegaZ ∈ K ∧ ∀ i ∈ K, ¬ Emb D K i

theorem boxes_initial (m : ModelsZF D) (hk : K ∈ D) (o : K.IsOrdinal) (k : Initial D K) :
    ∀ i ∈ K, ∃ j ∈ K, i ∈ j ∧ ¬ Emb D K (prod j j) :=
  boxes m hk o k.1 (fun _ e => pairing m (m.trans _ hk e) (o.mem e)) (fun _ e _ => k.2 _ e)

theorem Window.infinite (h : Window D K L N B S) : omegaZ ⊆ K := by
  have m := h.zf
  have k := dom h.base
  obtain ⟨x,hx⟩ := h.base.domain
  intro i hi
  have l := m.trans _ m.omega_mem hi
  have e := value (h.typed i (h.omega hi) _
    (graph_mem m k (q := fun _ => i) (by model)) (h.numerals _ hi)) hx
  rwa [ev_graph hx] at e

theorem compare (h : Window D K L N B S) (ua : TA.Square.UAAt D K)
    (u : IsMeasure D L U) (v : IsMeasure D L V)
    (p : Presented D K L N B S U) (q : Presented D K L N B S V) :
    ProductTest D L L U V :=
  h.propagate (pairing h.zf (dom h.base) h.ord h.infinite) ua u v p q

end Propagation

end
end UniversalDet.Literature
