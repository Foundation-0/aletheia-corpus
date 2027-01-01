import UniversalDet.ComparisonPreserveHull

/-!
# Dense decisions for a name for countable-output operations

The table is a name in decision form. An entry (r,t,n,z) certifies that
condition r forces z as output number n at the checked finite input t.
The dummy value none allows an empty output set. A point of the generic
witnesses a positive value. The abstract table requires only the dense
decision property and compatibility of decisions on the given cone.
-/

namespace UniversalDet.Comparison.Preserve

open Set
noncomputable section

universe u

abbrev Name (P : Type u) := Set (P × Set Z × ℕ × Option Z)

variable {P : Type u} [Preorder P]

def DenseBelow (p : P) (D : Set P) : Prop := ∀ q ≤ p, ∃ r ≤ q, r ∈ D

def denseCode (code : P ↪ Z) (d : Z) : Set P := {r | code r ∈ d}

structure Decides (p : P) (s : Set Z) (N : Name P) : Prop where
  dense : ∀ q ≤ p, ∀ t : Set Z, t.Finite → t ⊆ s → ∀ n : ℕ,
    ∃ r ≤ q, ∃ y : Option Z, (r,t,n,y) ∈ N ∧ ∀ x, y = some x → x ∈ s
  compatible : ∀ {t : Set Z} {n : ℕ} {r u v : P} {y z : Option Z},
    v ≤ p → v ≤ r → v ≤ u → (r,t,n,y) ∈ N → (u,t,n,z) ∈ N → y = z

/-- The evaluation of a table entry uses a condition of the filter. -/
def outputs (N : Name P) (G : Set P) (t : Set Z) : Set Z :=
  {x | ∃ n : ℕ, ∃ u ∈ G, (u,t,n,some x) ∈ N}

/-- A dense-set code or a request for one operation value. -/
abbrev Request := Z ⊕ (Set Z × ℕ)

def req (h : Set Z) : Set Request :=
  Sum.inl '' h ∪ Sum.inr '' ({t : Set Z | t.Finite ∧ t ⊆ h} ×ˢ (Set.univ : Set ℕ))

theorem req_countable {h : Set Z} (hc : h.Countable) : (req h).Countable :=
  (hc.image _).union (((Set.countable_ofPred_finite_subset hc).prod
    Set.countable_univ).image _)

theorem req_dense {h : Set Z} {d : Z} (hd : d ∈ h) : Sum.inl d ∈ req h :=
  Or.inl ⟨d, hd, rfl⟩

theorem req_output {h t : Set Z} (ht : t.Finite) (hs : t ⊆ h) (n : ℕ) :
    Sum.inr (t,n) ∈ req h :=
  Or.inr ⟨(t,n), ⟨⟨ht, hs⟩, Set.mem_univ _⟩, rfl⟩

theorem req_piece {h : Set Z} {x : Z} {i : Request} (hx : x ∈ h) (hi : i ∈ req h) :
    ∃ t : Set Z, t.Finite ∧ t ⊆ h ∧ x ∈ t ∧ i ∈ req t := by
  rcases hi with ⟨d, hd, rfl⟩ | ⟨⟨a,n⟩, ⟨⟨ha, ha'⟩, _⟩, rfl⟩
  · exact ⟨{x,d}, (Set.finite_singleton _).insert _,
      Set.insert_subset_iff.mpr ⟨hx, Set.singleton_subset_iff.mpr hd⟩,
      Set.mem_insert _ _, req_dense (by simp)⟩
  · exact ⟨insert x a, ha.insert _, Set.insert_subset_iff.mpr ⟨hx, ha'⟩,
      Set.mem_insert _ _, req_output ha (Set.subset_insert _ _) n⟩

variable (code : P ↪ Z) (N : Name P) (s : Set Z) (p : P)

/-- A successful individual request. A dense-set code only matters when
its set is dense below p. Outputs are only required on the support. -/
def hit : Request → P → Option Z → Prop
  | .inl d, r, y => y = none ∧ (DenseBelow p (denseCode code d) → code r ∈ d)
  | .inr (t,n), r, y => (t ⊆ s → (r,t,n,y) ∈ N) ∧ ∀ x, y = some x → x ∈ s

theorem hit_mem {i : Request} {q : P} {y : Option Z} (h : hit code N s p i q y)
    {x : Z} (e : y = some x) : x ∈ s := by
  cases i with
  | inl => exact False.elim (by rw [h.1] at e; cases e)
  | inr z => exact h.2 x e

theorem hit_exists (h : Decides p s N) {q : P} (hq : q ≤ p)
    {a : Set Z} {i : Request} (hi : i ∈ req a) :
    ∃ z : P × Option Z, z.1 ≤ q ∧ hit code N s p i z.1 z.2 := by
  classical
  rcases hi with ⟨d, _, rfl⟩ | ⟨⟨t,n⟩, ⟨⟨ht, _⟩, _⟩, rfl⟩
  · by_cases hd : DenseBelow p (denseCode code d)
    · obtain ⟨r, hr, hr'⟩ := hd q hq
      exact ⟨(r,none), hr, rfl, fun _ => hr'⟩
    · exact ⟨(q,none), le_rfl, rfl, fun e => False.elim (hd e)⟩
  · by_cases hs : t ⊆ s
    · obtain ⟨r, hr, y, hy, hy'⟩ := h.dense q hq t ht hs n
      exact ⟨(r,y), hr, fun _ => hy, hy'⟩
    · exact ⟨(q,none), le_rfl, fun e => False.elim (hs e), fun _ e => by cases e⟩

def pick (q : P) (i : Request) : P × Option Z := by
  classical
  exact if h : ∃ z : P × Option Z, z.1 ≤ q ∧ hit code N s p i z.1 z.2
    then h.choose else (q,none)

theorem pick_spec (h : Decides p s N) {q : P} (hq : q ≤ p)
    {a : Set Z} {i : Request} (hi : i ∈ req a) :
    (pick code N s p q i).1 ≤ q ∧
      hit code N s p i (pick code N s p q i).1 (pick code N s p q i).2 := by
  have he := hit_exists code N s p h hq hi
  unfold pick
  rw [dite_eq_left he]
  exact he.choose_spec

def dataSet (z : P × Option Z) : Set Z :=
  insert (code z.1) {x | z.2 = some x}

omit [Preorder P] in
theorem data_countable (z : P × Option Z) : (dataSet code z).Countable := by
  apply Set.Countable.insert
  have hs : {x : Z | z.2 = some x}.Subsingleton := by
    intro x hx y hy
    exact Option.some.inj ((show z.2 = some x from hx).symm.trans hy)
  exact hs.countable

/-- Close the hull under a choice of extensions and under the outputs
certified by those extensions. -/
def decisionOps : Ops Z where
  val a := ⋃ q ∈ (code ⁻¹' a), ⋃ i ∈ req a, dataSet code (pick code N s p q i)
  cnt _ ha := (ha.countable.preimage code.injective).biUnion fun _ _ =>
    (req_countable ha.countable).biUnion fun _ _ => data_countable code _

def localHits (a : Set Z) (i : Request) : Set P :=
  {r | ∃ y : Option Z, hit code N s p i r y ∧ ∀ x, y = some x → x ∈ a}

theorem local_density (h : Decides p s N) {W a : Set Z} (hw : ∀ q, code q ∈ W)
    (hs : s ⊆ W) (hcl : (decisionOps code N s p).Closed W a) :
    ∀ i ∈ req a, ∀ q ∈ code ⁻¹' a, q ≤ p →
      ∃ r ∈ code ⁻¹' a, r ≤ q ∧ r ∈ localHits code N s p a i := by
  intro i hi q hq hle
  obtain ⟨t, ht, hta, hqt, hit'⟩ := req_piece (show code q ∈ a from hq) hi
  let z := pick code N s p q i
  have spec := pick_spec code N s p h hle hi
  have inside {x : Z} (hx : x ∈ dataSet code z) (hxw : x ∈ W) : x ∈ a :=
    hcl t ht hta ⟨Set.mem_biUnion (show q ∈ code ⁻¹' t from hqt)
      (Set.mem_biUnion hit' hx), hxw⟩
  refine ⟨z.1, inside (Set.mem_insert _ _) (hw z.1), spec.1, z.2, spec.2, ?_⟩
  intro x hx
  exact inside (Set.mem_insert_of_mem _ hx) (hs (hit_mem code N s p spec.2 hx))

end
end UniversalDet.Comparison.Preserve
