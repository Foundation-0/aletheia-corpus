import UniversalDet.ComparisonPreserve

/-!
# Stage-relative stationary preservation

A stage need not contain all the ambient choices used to build a hull.
Use a specified old selector. It chooses just one condition and its
single output per finite request below the starting condition. We give
the precise old club operation needed for each starting point. Only
membership of a code in the old operation family is required. Neither
the existence of a suitable trace nor the density of the monitor is
assumed.
-/

namespace UniversalDet.Comparison

open Set

/-- The intersection definition of the hull computes the union of an
explicit ω-recursion. This is useful for absoluteness on old inputs. -/
theorem Ops.hull_eq_iter {X : Type*} (o : Ops X) (s a : Set X) :
    o.hull s a = ⋃₀ Set.range (o.iter s a) := by
  have sub : a ⊆ ⋃₀ Set.range (o.iter s a) :=
    fun _ hx => Set.mem_sUnion.mpr ⟨_, Set.mem_range_self 0, hx⟩
  refine Set.Subset.antisymm (o.hull_le s sub (o.iter_closed s a)) ?_
  apply Set.sUnion_subset
  rintro _ ⟨n, rfl⟩
  induction n with
  | zero => exact o.subset_hull s a
  | succ n ih =>
    apply Set.union_subset ih
    intro x hx
    obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp hx.1
    exact o.hull_closed s a t ht.1 (ht.2.trans ih) ⟨hxt, hx.2⟩

namespace Preserve

noncomputable section
universe u

variable {P : Type u} [Preorder P]
variable {N : Name P} {s : Set Z} {T : Set Z → Prop} {p : P}
  {W : Set Z} {code : P ↪ Z} {before after : Set (Ops Z)}

abbrev Selector (P : Type u) := P → Request → P × Option Z

def Selects (code : P ↪ Z) (N : Name P) (s W : Set Z) (p : P)
    (f : Selector P) : Prop :=
  ∀ q ≤ p, ∀ i ∈ req W, (f q i).1 ≤ q ∧ hit code N s p i (f q i).1 (f q i).2

/-- Existence in the universe doing the selections. Transfer to a smaller
stage uses the stage's own f, not necessarily this ambient choice. -/
theorem selector_exists (code : P ↪ Z) (W : Set Z) (h : Decides p s N) :
    ∃ f : Selector P, Selects code N s W p f :=
  ⟨pick code N s p, fun _ hq _ hi => pick_spec code N s p h hq hi⟩

/-- The entire finite data needed to follow the selector. -/
def packed (code : P ↪ Z) (f : Selector P) (p₀ : P) : Ops Z where
  val a := insert (code p₀)
    (⋃ q ∈ (code ⁻¹' a), ⋃ i ∈ req a, dataSet code (f q i))
  cnt _ ha := Set.Countable.insert _
    ((ha.countable.preimage code.injective).biUnion fun _ _ =>
      (req_countable ha.countable).biUnion fun _ _ => data_countable code _)

theorem req_mono : Monotone req := by
  intro a b sub i hi
  rcases hi with ⟨d, hd, rfl⟩ | ⟨⟨t,n⟩, ⟨⟨ht, ht'⟩, _⟩, rfl⟩
  · exact req_dense (sub hd)
  · exact req_output ht (ht'.trans sub) n

theorem selected_local {f : Selector P} (hf : Selects code N s W p f)
    (hw : ∀ q, code q ∈ W) (hs : s ⊆ W) {a : Set Z} (ha : a ⊆ W)
    {p₀ : P} (hcl : (packed code f p₀).Closed W a) :
    ∀ i ∈ req a, ∀ q ∈ code ⁻¹' a, q ≤ p →
      ∃ r ∈ code ⁻¹' a, r ≤ q ∧ r ∈ localHits code N s p a i := by
  intro i hi q hq hle
  obtain ⟨t, ht, hta, hqt, hit'⟩ := req_piece (show code q ∈ a from hq) hi
  have spec := hf q hle i (req_mono ha hi)
  have inside {x : Z} (hx : x ∈ dataSet code (f q i)) (hxw : x ∈ W) : x ∈ a :=
    hcl t ht hta ⟨Set.mem_insert_of_mem _ (Set.mem_biUnion
      (show q ∈ code ⁻¹' t from hqt) (Set.mem_biUnion hit' hx)), hxw⟩
  refine ⟨(f q i).1, inside (Set.mem_insert _ _) (hw _), spec.1, (f q i).2, spec.2, ?_⟩
  intro x hx
  exact inside (Set.mem_insert_of_mem _ hx) (hs (hit_mem code N s p spec.2 hx))

/-- A code for an old operation only stores outputs for finite subsets
of the support. It says nothing about new subsets of the ambient universe. -/
def projectedCode (code : P ↪ Z) (s W : Set Z) (f : Selector P) (p₀ : P) :
    Ops Z := by
  classical
  refine ⟨fun t => if t.Finite ∧ t ⊆ s then
    (packed code f p₀).hull W t ∩ s else ∅, ?_⟩
  intro t ht
  split
  · exact ((packed code f p₀).hull_countable W ht.countable).mono Set.inter_subset_left
  · exact Set.countable_empty

omit [Preorder P] in
theorem projected_closed {f : Selector P} {p₀ : P} {a : Set Z} (ha : a ⊆ s)
    (hcl : (projectedCode code s W f p₀).Closed s a) :
    ((packed code f p₀).consequences W).Closed s a := by
  intro t ht hta x hx
  apply hcl t ht hta
  exact ⟨by simpa only [projectedCode, ite_eq_left (show t.Finite ∧ t ⊆ s from ⟨ht, hta.trans ha⟩)] using
    (show x ∈ (packed code f p₀).hull W t ∩ s from hx), hx.2⟩

/-- The stage-specific coding requirement. Each finite-input operation is
given by a guard, two bounded unions and the ω-hull calculated above. -/
def Coded (before : Set (Ops Z)) (code : P ↪ Z) (N : Name P)
    (s W : Set Z) (p : P) : Prop :=
  ∃ f : Selector P, Selects code N s W p f ∧
    ∀ p₀ ≤ p, projectedCode code s W f p₀ ∈ before

theorem coded_univ (code : P ↪ Z) (W : Set Z) (h : Decides p s N) :
    Coded Set.univ code N s W p := by
  obtain ⟨f, hf⟩ := selector_exists code W h
  exact ⟨f, hf, fun _ _ => Set.mem_univ _⟩

theorem safe_dense_relative (closed : CountablyClosed P) (hw : ∀ q, code q ∈ W)
    (hs : s ⊆ W) (stat : StationaryUsing before s T)
    (hc : Coded before code N s W p) : DenseBelow p (Safe N s T) := by
  intro p₀ h₀
  obtain ⟨f, hf, oldCode⟩ := hc
  obtain ⟨a, ha, hcnt, hcl, hst⟩ := stat _ (oldCode p₀ h₀)
  obtain ⟨b, hb, hb', hclosed, htrace⟩ := (packed code f p₀).extend_trace W hs ha hcnt (projected_closed ha hcl)
  have hp : code p₀ ∈ b :=
    hclosed ∅ Set.finite_empty (Set.empty_subset _) ⟨Set.mem_insert _ _, hw p₀⟩
  have hlocal := selected_local hf hw hs hb hclosed
  obtain ⟨q, hq, hmeet⟩ := master closed (localHits code N s p b)
    (req_countable hb') (K := code ⁻¹' b) (p := p₀) hp
    (fun i hi r hr hr' => hlocal i hi r hr (hr'.trans h₀))
  refine ⟨q, hq, b ∩ s, Set.inter_subset_right, hb'.mono Set.inter_subset_left,
    htrace.symm ▸ hst, ?_⟩
  intro t ht htb n
  obtain ⟨r, _, hqr, y, hy, hc'⟩ := hmeet _
    (req_output ht (htb.trans Set.inter_subset_left) n)
  exact ⟨r, hqr, y, hy.1 (htb.trans Set.inter_subset_right),
    fun x hx => ⟨hc' x hx, hy.2 x hx⟩⟩

/-- Transfer between two restricted collections of witnesses. This has the
stationarity-preservation conclusion used in ClubChain.preserve. -/
theorem stationary_relative {old : Set (Set P)} {G : Set P}
    (closed : CountablyClosed P) (hw : ∀ q, code q ∈ W)
    (hs : s ⊆ W) (stat : StationaryUsing before s T) (gen : MeetsGround old G)
    (names : ∀ o ∈ after, ∃ p ∈ G, ∃ N : Name P, Decides p s N ∧
      Coded before code N s W p ∧ monitor N s T p ∈ old ∧ ReadBy G s N o) :
    StationaryUsing after s T := by
  intro o ho
  obtain ⟨p, hp, N, hn, hcode, hknown, hr⟩ := names o ho
  have dense : ∀ q, ∃ r ≤ q, r ∈ monitor N s T p := by
    intro q
    by_cases hc : ∃ u : P, u ≤ p ∧ u ≤ q
    · obtain ⟨u, hu, hu'⟩ := hc
      obtain ⟨r, hru, hsafe⟩ := safe_dense_relative closed hw hs stat hcode u hu
      exact ⟨r, hru.trans hu', Or.inr ⟨hru.trans hu, hsafe⟩⟩
    · exact ⟨q, le_rfl, Or.inl hc⟩
  obtain ⟨q, hq, hm⟩ := gen.generic _ hknown dense
  rcases hm with hno | ⟨hqp, a, ha, hc, ht, hctrl⟩
  · obtain ⟨v, _, hvp, hvq⟩ := gen.meet hp hq
    exact False.elim (hno ⟨v, hvp, hvq⟩)
  · exact ⟨a, ha, hc, closed_of_controls gen.meet hn hr hq hqp ha hctrl, ht⟩

end
end Preserve
end UniversalDet.Comparison
