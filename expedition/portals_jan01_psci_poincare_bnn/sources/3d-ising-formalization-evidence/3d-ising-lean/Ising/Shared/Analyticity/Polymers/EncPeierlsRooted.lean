import Ising.Shared.Analyticity.Polymers.PolymerAnimal

/-!
# Rooted families of lattice animals (combinatorics behind the Peierls estimates)

Graph-theoretic helpers for `OttEncPeierls`, for an arbitrary graph `G` on a type `V`:

* `ottEnc_comp G bad ρ`: the component of `ρ` in a finite vertex set `bad` (the vertices of `bad`
  joined to `ρ` by a path inside `bad`); it is connected (`ottEnc_comp_connected`).
* `ottEnc_exists_connected_card`: a connected set with at least `n + 1` vertices contains a
  connected subset with exactly `n + 1` vertices through any prescribed vertex.
* `ottEnc_rooted G Λ R U`: the set `U` is a disjoint union, indexed by the list `R` of roots, of
  sets `γ_ρ`, each of which is empty or a connected subset of `Λ` containing its root `ρ`.
* `ottEnc_rooted_of_closed`: a union of components of `bad`, each containing a root, is rooted.
* `ottEnc_sum_rooted_le`: if every vertex of `Λ` has at most `Δ` neighbours in `Λ` and
  `Δ² b ≤ 1/2`, then `Σ_U b ^ |U| ≤ (1 + 2 b) ^ |R|`, the sum running over any collection of sets
  rooted in `R` (one factor `1 + Σ_γ b ^ |γ| ≤ 1 + 2 b` per root, by the weighted lattice-animal
  bound `ottPolymer_sum_animals_le`).
-/

namespace Ising3D

variable {V : Type*}

open Classical in
/-- The component of `ρ` in `bad`: the vertices of `bad` joined to `ρ` by a path of `G` all of
whose vertices after `ρ` lie in `bad`. -/
noncomputable def ottEnc_comp (G : SimpleGraph V) (bad : Finset V) (ρ : V) : Finset V :=
  bad.filter fun c ↦ Relation.ReflTransGen (fun a a' ↦ G.Adj a a' ∧ a' ∈ bad) ρ c

/-- Membership in the component of `ρ` in `bad`. -/
theorem ottEnc_mem_comp {G : SimpleGraph V} {bad : Finset V} {ρ c : V} :
    c ∈ ottEnc_comp G bad ρ ↔
      c ∈ bad ∧ Relation.ReflTransGen (fun a a' ↦ G.Adj a a' ∧ a' ∈ bad) ρ c := by
  simp only [ottEnc_comp, Finset.mem_filter]

/-- The component in `bad` of a vertex `ρ ∈ bad` is connected. -/
theorem ottEnc_comp_connected (G : SimpleGraph V) {bad : Finset V} {ρ : V} (hρ : ρ ∈ bad) :
    (G.induce (ottEnc_comp G bad ρ : Set V)).Connected := by
  have hρc : ρ ∈ (ottEnc_comp G bad ρ : Set V) :=
    Finset.mem_coe.2 (ottEnc_mem_comp.2 ⟨hρ, Relation.ReflTransGen.refl⟩)
  have key : ∀ c, Relation.ReflTransGen (fun a a' ↦ G.Adj a a' ∧ a' ∈ bad) ρ c →
      ∃ hc : c ∈ (ottEnc_comp G bad ρ : Set V),
        (G.induce (ottEnc_comp G bad ρ : Set V)).Reachable ⟨ρ, hρc⟩ ⟨c, hc⟩ := by
    intro c hc
    induction hc with
    | refl => exact ⟨hρc, SimpleGraph.Reachable.refl _⟩
    | @tail c' c hr hst ih =>
      obtain ⟨hc', hreach⟩ := ih
      have hcc : c ∈ (ottEnc_comp G bad ρ : Set V) :=
        Finset.mem_coe.2 (ottEnc_mem_comp.2 ⟨hst.2, hr.tail hst⟩)
      have hadj : (G.induce (ottEnc_comp G bad ρ : Set V)).Adj ⟨c', hc'⟩ ⟨c, hcc⟩ :=
        SimpleGraph.induce_adj.2 hst.1
      exact ⟨hcc, hreach.trans hadj.reachable⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨ρ, hρc⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  obtain ⟨_, h⟩ := key c (ottEnc_mem_comp.1 (Finset.mem_coe.1 hc)).2
  exact h

/-- A single vertex is a connected set. -/
theorem ottEnc_induce_singleton_connected (G : SimpleGraph V) (x : V) :
    (G.induce ({x} : Set V)).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨x, Set.mem_singleton x⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  obtain rfl : y = x := hy
  exact SimpleGraph.Reachable.refl _

/-- A connected vertex set `γ ∋ x` with at least `n + 1` vertices contains a connected subset
with exactly `n + 1` vertices, one of which is `x`. -/
theorem ottEnc_exists_connected_card [DecidableEq V] (G : SimpleGraph V) {γ : Finset V}
    (hconn : (G.induce (γ : Set V)).Connected) {x : V} (hx : x ∈ γ) (n : ℕ) :
    n + 1 ≤ γ.card →
      ∃ Γ : Finset V, Γ ⊆ γ ∧ x ∈ Γ ∧ Γ.card = n + 1 ∧ (G.induce (Γ : Set V)).Connected := by
  induction n with
  | zero =>
    intro _
    refine ⟨{x}, Finset.singleton_subset_iff.2 hx, Finset.mem_singleton_self x,
      Finset.card_singleton x, ?_⟩
    rw [Finset.coe_singleton]
    exact ottEnc_induce_singleton_connected G x
  | succ n ih =>
    intro hn
    obtain ⟨Γ, hsub, hxΓ, hcard, hΓ⟩ := ih (by omega)
    have hne : Γ ≠ γ := fun h ↦ by
      rw [h] at hcard
      omega
    obtain ⟨u, hu, v, hvγ, hvΓ, huv⟩ :=
      ottPolymer_exists_adj_of_connected hconn hsub ⟨x, hxΓ⟩ hne
    refine ⟨insert v Γ, Finset.insert_subset hvγ hsub, Finset.mem_insert_of_mem hxΓ, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hvΓ, hcard]
    · rw [Finset.coe_insert, ← Set.union_singleton]
      exact SimpleGraph.connected_induce_union hΓ.preconnected
        (ottEnc_induce_singleton_connected G v).preconnected (Finset.mem_coe.2 hu)
        (Set.mem_singleton v) huv

/-- The set `U` is rooted in the list `R` of roots (inside `Λ`): it is a disjoint union, indexed
by the roots `ρ` of `R`, of sets `γ_ρ` each of which is either empty or a connected subset of `Λ`
containing `ρ`. -/
def ottEnc_rooted [DecidableEq V] (G : SimpleGraph V) (Λ : Finset V) :
    List V → Finset V → Prop
  | [], U => U = ∅
  | ρ :: R, U => ∃ γ U' : Finset V,
      (γ = ∅ ∨ (γ ⊆ Λ ∧ ρ ∈ γ ∧ (G.induce (γ : Set V)).Connected)) ∧
        ottEnc_rooted G Λ R U' ∧ Disjoint γ U' ∧ U = γ ∪ U'

/-- **Unions of rooted components are rooted.** Let `U ⊆ Λ ∩ bad` be closed under passing to a
neighbour in `bad`, and suppose that every vertex of `U` is joined by a path inside `bad` to a
vertex of `U` belonging to the list `R`. Then `U` is rooted in `R`. -/
theorem ottEnc_rooted_of_closed [DecidableEq V] (G : SimpleGraph V) {Λ bad : Finset V}
    (R : List V) : ∀ U : Finset V, U ⊆ Λ → U ⊆ bad →
      (∀ c ∈ U, ∀ c' ∈ bad, G.Adj c c' → c' ∈ U) →
      (∀ c ∈ U, ∃ ρ ∈ R, ρ ∈ U ∧
        Relation.ReflTransGen (fun a a' ↦ G.Adj a a' ∧ a' ∈ bad) ρ c) →
      ottEnc_rooted G Λ R U := by
  induction R with
  | nil =>
    intro U _ _ _ hroot
    refine Finset.eq_empty_of_forall_notMem fun c hc ↦ ?_
    obtain ⟨ρ, hρ, -⟩ := hroot c hc
    exact absurd hρ List.not_mem_nil
  | cons ρ R ih =>
    intro U hΛ hbad hcl hroot
    by_cases hρ : ρ ∈ U
    · have hreach : ∀ c, Relation.ReflTransGen (fun a a' ↦ G.Adj a a' ∧ a' ∈ bad) ρ c →
          c ∈ U := by
        intro c hc
        induction hc with
        | refl => exact hρ
        | tail _ hst ih' => exact hcl _ ih' _ hst.2 hst.1
      have hργ : ρ ∈ ottEnc_comp G bad ρ :=
        ottEnc_mem_comp.2 ⟨hbad hρ, Relation.ReflTransGen.refl⟩
      have hγU : ottEnc_comp G bad ρ ⊆ U := fun c hc ↦ hreach c (ottEnc_mem_comp.1 hc).2
      refine ⟨ottEnc_comp G bad ρ, U \ ottEnc_comp G bad ρ,
        Or.inr ⟨hγU.trans hΛ, hργ, ottEnc_comp_connected G (hbad hρ)⟩, ?_,
        Finset.disjoint_sdiff, (Finset.union_sdiff_of_subset hγU).symm⟩
      refine ih _ (Finset.sdiff_subset.trans hΛ) (Finset.sdiff_subset.trans hbad) ?_ ?_
      · intro c hc c' hc' hadj
        obtain ⟨hcU, hcγ⟩ := Finset.mem_sdiff.1 hc
        refine Finset.mem_sdiff.2 ⟨hcl c hcU c' hc' hadj, fun hc'γ ↦ hcγ ?_⟩
        exact ottEnc_mem_comp.2
          ⟨hbad hcU, (ottEnc_mem_comp.1 hc'γ).2.tail ⟨hadj.symm, hbad hcU⟩⟩
      · intro c hc
        obtain ⟨hcU, hcγ⟩ := Finset.mem_sdiff.1 hc
        obtain ⟨ρ', hρ', hρ'U, hr⟩ := hroot c hcU
        have hρ'γ : ρ' ∉ ottEnc_comp G bad ρ := fun h ↦
          hcγ (ottEnc_mem_comp.2 ⟨hbad hcU, (ottEnc_mem_comp.1 h).2.trans hr⟩)
        have hne : ρ' ≠ ρ := fun h ↦ hρ'γ (h ▸ hργ)
        refine ⟨ρ', ?_, Finset.mem_sdiff.2 ⟨hρ'U, hρ'γ⟩, hr⟩
        rcases List.mem_cons.1 hρ' with h | h
        · exact absurd h hne
        · exact h
    · refine ⟨∅, U, Or.inl rfl, ih U hΛ hbad hcl ?_, Finset.disjoint_empty_left U,
        (Finset.empty_union U).symm⟩
      intro c hc
      obtain ⟨ρ', hρ', hρ'U, hr⟩ := hroot c hc
      refine ⟨ρ', ?_, hρ'U, hr⟩
      rcases List.mem_cons.1 hρ' with h | h
      · exact absurd (h ▸ hρ'U) hρ
      · exact h

/-- **Weighted count of rooted sets.** If every vertex of `Λ` has at most `Δ` neighbours in `Λ`
and `Δ² b ≤ 1/2`, then `Σ_U b ^ |U| ≤ (1 + 2 b) ^ |R|`, the sum running over any collection `F`
of sets rooted in the list `R`. -/
theorem ottEnc_sum_rooted_le [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Λ : Finset V} {Δ : ℕ} (hΔ : ∀ v ∈ Λ, (Λ.filter (G.Adj v)).card ≤ Δ) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : (Δ : ℝ) ^ 2 * b ≤ 1 / 2) (R : List V) :
    ∀ F : Finset (Finset V), (∀ U ∈ F, ottEnc_rooted G Λ R U) →
      ∑ U ∈ F, b ^ U.card ≤ (1 + 2 * b) ^ R.length := by
  induction R with
  | nil =>
    intro F hF
    have hsub : F ⊆ {∅} := fun U hU ↦ Finset.mem_singleton.2 (hF U hU)
    calc ∑ U ∈ F, b ^ U.card ≤ ∑ U ∈ ({∅} : Finset (Finset V)), b ^ U.card :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hb0 _
      _ = (1 + 2 * b) ^ ([] : List V).length := by simp
  | cons ρ R ih =>
    intro F hF
    have hF' : ∀ U ∈ F, ∃ γ U' : Finset V,
        (γ = ∅ ∨ (γ ⊆ Λ ∧ ρ ∈ γ ∧ (G.induce (γ : Set V)).Connected)) ∧
          ottEnc_rooted G Λ R U' ∧ Disjoint γ U' ∧ U = γ ∪ U' := hF
    choose! fγ fU hf using hF'
    have hinj : Set.InjOn (fun U ↦ (fγ U, fU U)) (F : Set (Finset V)) := by
      intro U hU U' hU' h
      have h1 : fγ U = fγ U' := congrArg Prod.fst h
      have h2 : fU U = fU U' := congrArg Prod.snd h
      rw [(hf U hU).2.2.2, (hf U' hU').2.2.2, h1, h2]
    have hG : ∑ γ ∈ F.image fγ, b ^ γ.card ≤ 1 + 2 * b := by
      have hsub : F.image fγ ⊆ insert ∅ ((F.image fγ).filter (· ≠ ∅)) := by
        intro γ hγ
        by_cases h : γ = ∅
        · exact Finset.mem_insert.2 (Or.inl h)
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hγ, h⟩)
      have hP := ottPolymer_sum_animals_le G hΔ ρ ((F.image fγ).filter (· ≠ ∅))
        (fun γ hγ ↦ by
          obtain ⟨hγ, hne⟩ := Finset.mem_filter.1 hγ
          obtain ⟨U, hU, rfl⟩ := Finset.mem_image.1 hγ
          rcases (hf U hU).1 with h | h
          · exact absurd h hne
          · exact h) hb0 hb
      calc ∑ γ ∈ F.image fγ, b ^ γ.card
          ≤ ∑ γ ∈ insert ∅ ((F.image fγ).filter (· ≠ ∅)), b ^ γ.card :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hb0 _
        _ = 1 + ∑ γ ∈ (F.image fγ).filter (· ≠ ∅), b ^ γ.card := by
            rw [Finset.sum_insert (by simp), Finset.card_empty, pow_zero]
        _ ≤ 1 + 2 * b := by linarith
    have hU := ih (F.image fU) fun U' hU' ↦ by
      obtain ⟨U, hU, rfl⟩ := Finset.mem_image.1 hU'
      exact (hf U hU).2.1
    calc ∑ U ∈ F, b ^ U.card
        = ∑ U ∈ F, b ^ (fγ U).card * b ^ (fU U).card := Finset.sum_congr rfl fun U hU ↦ by
          have hcard : U.card = (fγ U).card + (fU U).card := by
            rw [← Finset.card_union_of_disjoint (hf U hU).2.2.1, ← (hf U hU).2.2.2]
          rw [hcard, pow_add]
      _ = ∑ q ∈ F.image (fun U ↦ (fγ U, fU U)), b ^ q.1.card * b ^ q.2.card :=
          (Finset.sum_image (f := fun q : Finset V × Finset V ↦ b ^ q.1.card * b ^ q.2.card)
            hinj).symm
      _ ≤ ∑ q ∈ F.image fγ ×ˢ F.image fU, b ^ q.1.card * b ^ q.2.card :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun q hq ↦ by
            obtain ⟨U, hU, rfl⟩ := Finset.mem_image.1 hq
            exact Finset.mem_product.2
              ⟨Finset.mem_image_of_mem _ hU, Finset.mem_image_of_mem _ hU⟩)
            fun _ _ _ ↦ mul_nonneg (pow_nonneg hb0 _) (pow_nonneg hb0 _)
      _ = (∑ γ ∈ F.image fγ, b ^ γ.card) * ∑ U ∈ F.image fU, b ^ U.card := by
          rw [Finset.sum_product, Finset.sum_mul_sum]
      _ ≤ (1 + 2 * b) * (1 + 2 * b) ^ R.length :=
          mul_le_mul hG hU (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hb0 _) (by positivity)
      _ = (1 + 2 * b) ^ (ρ :: R).length := by rw [List.length_cons, pow_succ']

end Ising3D
