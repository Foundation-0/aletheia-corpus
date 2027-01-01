import UniversalDet.ComparisonPreserveName

/-!
# Preservation of stationarity for countably closed forcing

The dense set is defined purely from the operation name, the cone,
the support and the stationary test. In particular its definition does
not quantify over filters, new operations, or choices of inverse images.
We construct its members by elementary hulls and a master condition.

The final theorem separates this proof from the usual forcing interface:
an operation in an extension is read from a name below a condition in
the generic, and the generic meets dense sets of the ground. The condition
that the displayed ground set belongs to the given collection of old
subsets is separate from its density, which is proved here.
-/

namespace UniversalDet.Comparison.Preserve

open Set
noncomputable section

universe u

variable {P : Type u} [Preorder P]

/-- q is a master below p for the dense sets coded in H. -/
def MasterFor (code : P ↪ Z) (H : Z) (p q : P) : Prop :=
  q ≤ p ∧ ∀ d ∈ H, DenseBelow p (denseCode code d) →
    ∃ r : P, code r ∈ H ∧ q ≤ r ∧ code r ∈ d

/-- A single q extends a decision for every coordinate on the trace.
No chosen list of decisions is part of the certificate. -/
def Controls (N : Name P) (a : Set Z) (q : P) : Prop :=
  ∀ t : Set Z, t.Finite → t ⊆ a → ∀ n : ℕ,
    ∃ r : P, q ≤ r ∧ ∃ y : Option Z, (r,t,n,y) ∈ N ∧ ∀ x, y = some x → x ∈ a

def Safe (N : Name P) (s : Set Z) (T : Set Z → Prop) : Set P :=
  {q | ∃ a : Set Z, a ⊆ s ∧ a.Countable ∧ T a ∧ Controls N a q}

variable {N : Name P} {s : Set Z} {T : Set Z → Prop} {p : P}
  {W : Z} {code : P ↪ Z}

/-- The precise hull argument, allowing an arbitrary countable initial
parameter set and any unary predicate on the background structure. -/
theorem master_for_name (closed : CountablyClosed P) (S : Z → Prop)
    (hw : ∀ q, code q ∈ W) (hs : s ⊆ (W : Set Z)) (stat : StationaryUsing Set.univ s T)
    (h : Decides p s N) {a : Set Z} (ha : a ⊆ (W : Set Z)) (hc : a.Countable)
    {p₀ : P} (h₀ : p₀ ≤ p) :
    ∃ H : Z, ∃ q : P, H ⊆ W ∧ a ⊆ (H : Set Z) ∧ (H : Set Z).Countable ∧
      Elementary S H W id ∧ code p₀ ∈ H ∧ q ≤ p₀ ∧ MasterFor code H p q ∧
      T ((H : Set Z) ∩ s) ∧ Controls N ((H : Set Z) ∩ s) q := by
  have initial : insert (code p₀) a ⊆ (W : Set Z) := Set.insert_subset_iff.mpr ⟨hw _, ha⟩
  obtain ⟨H, hsub, hmem, hcnt, he, hcl, hst⟩ :=
    stationary_hull W S initial (hc.insert _) hs stat (decisionOps code N s p)
  have hlocal := local_density code N s p h hw hs hcl
  have hp : code p₀ ∈ H := hmem (Set.mem_insert _ _)
  obtain ⟨q, hq, hmeet⟩ := master closed (localHits code N s p (H : Set Z))
    (req_countable hcnt) (K := code ⁻¹' (H : Set Z)) (p := p₀) hp
    (fun i hi r hr hr' => hlocal i hi r hr (hr'.trans h₀))
  refine ⟨H, q, hsub, (Set.subset_insert _ _).trans hmem, hcnt, he, hp, hq,
    ⟨hq.trans h₀, ?_⟩, hst, ?_⟩
  · intro d hd hden
    obtain ⟨r, hr, hqr, _, hv, _⟩ := hmeet _ (req_dense hd)
    exact ⟨r, hr, hqr, hv.2 hden⟩
  · intro t ht hta n
    obtain ⟨r, _, hqr, y, hy, hc'⟩ := hmeet _
      (req_output ht (hta.trans Set.inter_subset_left) n)
    exact ⟨r, hqr, y, hy.1 (hta.trans Set.inter_subset_right),
      fun x hx => ⟨hc' x hx, hy.2 x hx⟩⟩

theorem safe_dense (closed : CountablyClosed P) (hw : ∀ q, code q ∈ W)
    (hs : s ⊆ (W : Set Z)) (stat : StationaryUsing Set.univ s T)
    (h : Decides p s N) : DenseBelow p (Safe N s T) := by
  intro p₀ h₀
  obtain ⟨H, q, _, _, hc, _, _, hq, _, ht, hctrl⟩ :=
    master_for_name closed (fun _ => False) hw hs stat h (Set.empty_subset _)
      Set.countable_empty h₀
  exact ⟨q, hq, (H : Set Z) ∩ s, Set.inter_subset_right,
    hc.mono Set.inter_subset_left, ht, hctrl⟩

def monitor (N : Name P) (s : Set Z) (T : Set Z → Prop) (p : P) : Set P :=
  {q | (¬ ∃ r : P, r ≤ p ∧ r ≤ q) ∨ (q ≤ p ∧ q ∈ Safe N s T)}

theorem monitor_dense (closed : CountablyClosed P) (hw : ∀ q, code q ∈ W)
    (hs : s ⊆ (W : Set Z)) (stat : StationaryUsing Set.univ s T)
    (h : Decides p s N) : ∀ q : P, ∃ r ≤ q, r ∈ monitor N s T p := by
  intro q
  by_cases hc : ∃ u : P, u ≤ p ∧ u ≤ q
  · obtain ⟨u, hp, hu⟩ := hc
    obtain ⟨r, hr, hr'⟩ := safe_dense closed hw hs stat h u hp
    exact ⟨r, hr.trans hu, Or.inr ⟨hr.trans hp, hr'⟩⟩
  · exact ⟨q, le_rfl, Or.inl hc⟩

/-- This concerns just directedness and meeting old dense sets. -/
structure MeetsGround (old : Set (Set P)) (G : Set P) : Prop where
  meet : ∀ {q r}, q ∈ G → r ∈ G → ∃ v ∈ G, v ≤ q ∧ v ≤ r
  generic : ∀ D ∈ old, (∀ q : P, ∃ r ≤ q, r ∈ D) → ∃ q ∈ G, q ∈ D

/-- Every output of the actual operation is read from a positive entry
of this table. Equality of graph evaluations is stronger than needed. -/
def ReadBy (G : Set P) (s : Set Z) (N : Name P) (o : Ops Z) : Prop :=
  ∀ t : Set Z, t.Finite → t ⊆ s → o.val t ∩ s ⊆ outputs N G t

variable {old : Set (Set P)} {G : Set P} {o : Ops Z}

/-- No genericity assumption beyond the displayed common-lower-bound
property is needed once a certificate has been met. -/
theorem closed_of_controls
    (meet : ∀ {r u}, r ∈ G → u ∈ G → ∃ v ∈ G, v ≤ r ∧ v ≤ u)
    (h : Decides p s N) (hr : ReadBy G s N o)
    {q : P} (hq : q ∈ G) (hqp : q ≤ p) {a : Set Z}
    (ha : a ⊆ s) (ctrl : Controls N a q) : o.Closed s a := by
  intro t ht hta x hx
  obtain ⟨n, u, hu, hv⟩ := hr t ht (hta.trans ha) hx
  obtain ⟨r, hqr, y, hy, hout⟩ := ctrl t ht hta n
  obtain ⟨v, _, hvq, hvu⟩ := meet hq hu
  exact hout x (h.compatible (hvq.trans hqp) (hvq.trans hqr) hvu hy hv)

/-- The trace meeting a single operation in the extension lies in T. -/
theorem meets_operation (closed : CountablyClosed P) (hw : ∀ q, code q ∈ W)
    (hs : s ⊆ (W : Set Z)) (stat : StationaryUsing Set.univ s T)
    (h : Decides p s N) (generic : MeetsGround old G) (hp : p ∈ G)
    (known : monitor N s T p ∈ old) (hr : ReadBy G s N o) :
    ∃ a : Set Z, a ⊆ s ∧ a.Countable ∧ o.Closed s a ∧ T a := by
  obtain ⟨q, hq, hm⟩ := generic.generic _ known (monitor_dense closed hw hs stat h)
  rcases hm with hno | ⟨hqp, a, ha, hc, ht, hctrl⟩
  · obtain ⟨v, _, hvp, hvq⟩ := generic.meet hp hq
    exact False.elim (hno ⟨v, hvp, hvq⟩)
  · exact ⟨a, ha, hc, closed_of_controls generic.meet h hr hq hqp ha hctrl, ht⟩

/-- Scoped preservation. The input is stationarity against all operations
of the ground under consideration. The output ranges over every admitted
extension operation. The name and the old power-set membership hypotheses
must be instantiated using set forcing over that ground. -/
theorem stationary (closed : CountablyClosed P) (hw : ∀ q, code q ∈ W)
    (hs : s ⊆ (W : Set Z)) (stat : StationaryUsing Set.univ s T)
    (generic : MeetsGround old G) (new : Set (Ops Z))
    (names : ∀ o ∈ new, ∃ p ∈ G, ∃ N : Name P,
      Decides p s N ∧ monitor N s T p ∈ old ∧ ReadBy G s N o) :
    StationaryUsing new s T := by
  intro o ho
  obtain ⟨p, hp, N, h, hknown, hr⟩ := names o ho
  exact meets_operation closed hw hs stat h generic hp hknown hr

end
end UniversalDet.Comparison.Preserve
