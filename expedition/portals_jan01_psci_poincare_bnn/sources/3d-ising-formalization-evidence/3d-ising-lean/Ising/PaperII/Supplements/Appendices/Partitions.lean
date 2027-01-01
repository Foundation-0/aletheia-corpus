import Ising.PaperII.Pressure.TreeExpansion.Mayer

set_option autoImplicit false

/-!
# Paper II, appendix B: graphs on labels and the sum over set partitions

Short assertions of the running text and steps of proofs. Statements and proofs by the independent
auditor of 2026-12-16, who compared every sentence of the appendices with the library. Each
docstring names the passage.
-/

namespace Ising3D

/-- The set partitions of `s`, as families of nonempty disjoint blocks with union `s`. -/
def p2X_aux_parts {α : Type*} [DecidableEq α] (s : Finset α) : Finset (Finset (Finset α)) := by
  classical
  exact s.powerset.powerset.filter fun P ↦
    ∅ ∉ P ∧ (∀ B ∈ P, ∀ D ∈ P, B ≠ D → Disjoint B D) ∧ P.biUnion id = s

/-- Membership in the finset of set partitions of `s`. -/
theorem p2X_aux_mem_parts {α : Type*} [DecidableEq α] (s : Finset α) (P : Finset (Finset α)) :
    P ∈ p2X_aux_parts s ↔
      ∅ ∉ P ∧ (∀ B ∈ P, ∀ D ∈ P, B ≠ D → Disjoint B D) ∧ P.biUnion id = s := by
  classical
  rw [p2X_aux_parts, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  rintro ⟨-, -, h⟩ B hB
  rw [Finset.mem_powerset, ← h]
  exact Finset.subset_biUnion_of_mem id hB

/-- Splitting off the block that contains a fixed element. -/
theorem p2X_aux_parts_insert {α R : Type*} [DecidableEq α] [CommRing R] (c : ℕ → R) (a : α)
    (t : Finset α) (ha : a ∉ t) :
    ∑ P ∈ p2X_aux_parts (insert a t), ∏ D ∈ P, c D.card =
      ∑ u ∈ t.powerset, c (u.card + 1) * ∑ P ∈ p2X_aux_parts (t \ u), ∏ D ∈ P, c D.card := by
  classical
  simp only [Finset.mul_sum]
  rw [Finset.sum_sigma']
  refine (Finset.sum_bij'
    (i := fun (x : Σ _ : Finset α, Finset (Finset α)) _ ↦ insert (insert a x.1) x.2)
    (j := fun P _ ↦ (⟨((P.filter fun B ↦ a ∈ B).biUnion id).erase a, P.filter fun B ↦ a ∉ B⟩ :
      Σ _ : Finset α, Finset (Finset α))) ?_ ?_ ?_ ?_ ?_).symm
  · rintro ⟨u, P⟩ hx
    rw [Finset.mem_sigma, Finset.mem_powerset, p2X_aux_mem_parts] at hx
    obtain ⟨hu, h0, hd, hs⟩ := hx
    dsimp only at hu h0 hd hs ⊢
    have hB : ∀ D ∈ P, D ⊆ t \ u := fun D hD ↦ hs ▸ Finset.subset_biUnion_of_mem id hD
    have hdis : ∀ D ∈ P, Disjoint (insert a u) D := by
      intro D hD
      rw [Finset.disjoint_left]
      intro x hx hxD
      have h1 := Finset.mem_sdiff.1 (hB D hD hxD)
      rcases Finset.mem_insert.1 hx with rfl | h2
      · exact ha h1.1
      · exact h1.2 h2
    rw [p2X_aux_mem_parts]
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.mem_insert]
      rintro (h | h)
      · exact (Finset.insert_nonempty a u).ne_empty h.symm
      · exact h0 h
    · intro B hB' D hD' hne
      rw [Finset.mem_insert] at hB' hD'
      rcases hB' with rfl | hB' <;> rcases hD' with rfl | hD'
      · exact absurd rfl hne
      · exact hdis D hD'
      · exact (hdis B hB').symm
      · exact hd B hB' D hD' hne
    · rw [Finset.biUnion_insert, hs, id, Finset.insert_union, Finset.union_sdiff_of_subset hu]
  · intro P hP
    rw [p2X_aux_mem_parts] at hP
    obtain ⟨h0, hd, hs⟩ := hP
    obtain ⟨B, hB, haB⟩ : ∃ B ∈ P, a ∈ B := by
      have : a ∈ P.biUnion id := hs ▸ Finset.mem_insert_self a t
      simpa using this
    have hf : P.filter (fun B ↦ a ∈ B) = {B} := by
      ext D
      rw [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun h ↦ ?_, fun h ↦ h ▸ ⟨hB, haB⟩⟩
      by_contra hne
      exact Finset.disjoint_left.1 (hd D h.1 B hB hne) h.2 haB
    have hBs : B ⊆ insert a t := hs ▸ Finset.subset_biUnion_of_mem id hB
    rw [Finset.mem_sigma, Finset.mem_powerset, p2X_aux_mem_parts]
    dsimp only
    rw [hf, Finset.singleton_biUnion, id]
    refine ⟨fun x hx ↦ ?_, fun h ↦ h0 (Finset.mem_filter.1 h).1,
      fun D hD E hE ↦ hd D (Finset.mem_filter.1 hD).1 E (Finset.mem_filter.1 hE).1, ?_⟩
    · rw [Finset.mem_erase] at hx
      exact (Finset.mem_insert.1 (hBs hx.2)).resolve_left hx.1
    · ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, id, Finset.mem_sdiff, Finset.mem_erase,
        not_and]
      constructor
      · rintro ⟨D, ⟨hD, haD⟩, hxD⟩
        have hxa : x ≠ a := fun h ↦ haD (h ▸ hxD)
        have hxs : x ∈ insert a t := hs ▸ Finset.mem_biUnion.2 ⟨D, hD, hxD⟩
        refine ⟨(Finset.mem_insert.1 hxs).resolve_left hxa, fun _ hxB ↦ ?_⟩
        have hne : D ≠ B := fun h ↦ haD (h ▸ haB)
        exact Finset.disjoint_left.1 (hd D hD B hB hne) hxD hxB
      · rintro ⟨hxt, hxB⟩
        have hxa : x ≠ a := fun h ↦ ha (h ▸ hxt)
        have hxs : x ∈ P.biUnion id := hs ▸ Finset.mem_insert_of_mem hxt
        obtain ⟨D, hD, hxD⟩ := Finset.mem_biUnion.1 hxs
        refine ⟨D, ⟨hD, fun haD ↦ ?_⟩, hxD⟩
        have hDB : D = B := by
          by_contra hne
          exact Finset.disjoint_left.1 (hd D hD B hB hne) haD haB
        exact hxB hxa (hDB ▸ hxD)
  · rintro ⟨u, P⟩ hx
    rw [Finset.mem_sigma, Finset.mem_powerset, p2X_aux_mem_parts] at hx
    obtain ⟨hu, h0, hd, hs⟩ := hx
    dsimp only at hu h0 hd hs ⊢
    have hB : ∀ D ∈ P, a ∉ D := fun D hD h ↦ ha
      (Finset.mem_sdiff.1 ((hs ▸ Finset.subset_biUnion_of_mem id hD : D ⊆ t \ u) h)).1
    have h1 : (insert (insert a u) P).filter (fun B ↦ a ∈ B) = {insert a u} := by
      rw [Finset.filter_insert, ite_eq_left (Finset.mem_insert_self a u),
        Finset.filter_eq_empty_iff.2 fun {D} hD h ↦ hB D hD h]
      rfl
    have h2 : (insert (insert a u) P).filter (fun B ↦ a ∉ B) = P := by
      rw [Finset.filter_insert, ite_eq_right (by simp), Finset.filter_eq_self.2 hB]
    rw [h1, h2, Finset.singleton_biUnion, id, Finset.erase_insert fun h ↦ ha (hu h)]
  · intro P hP
    rw [p2X_aux_mem_parts] at hP
    obtain ⟨h0, hd, hs⟩ := hP
    obtain ⟨B, hB, haB⟩ : ∃ B ∈ P, a ∈ B := by
      have : a ∈ P.biUnion id := hs ▸ Finset.mem_insert_self a t
      simpa using this
    have hf : P.filter (fun B ↦ a ∈ B) = {B} := by
      ext D
      rw [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun h ↦ ?_, fun h ↦ h ▸ ⟨hB, haB⟩⟩
      by_contra hne
      exact Finset.disjoint_left.1 (hd D h.1 B hB hne) h.2 haB
    dsimp only
    rw [hf, Finset.singleton_biUnion, id, Finset.insert_erase haB, Finset.insert_eq, ← hf,
      Finset.filter_union_filter_not_eq]
  · rintro ⟨u, P⟩ hx
    rw [Finset.mem_sigma, Finset.mem_powerset, p2X_aux_mem_parts] at hx
    obtain ⟨hu, h0, hd, hs⟩ := hx
    dsimp only at hu h0 hd hs ⊢
    have hB : ∀ D ∈ P, a ∉ D := fun D hD h ↦ ha
      (Finset.mem_sdiff.1 ((hs ▸ Finset.subset_biUnion_of_mem id hD : D ⊆ t \ u) h)).1
    rw [Finset.prod_insert fun h ↦ hB _ h (Finset.mem_insert_self a u),
      Finset.card_insert_of_notMem fun h ↦ ha (hu h)]

/-- A sequence that satisfies the recursion over the block of one label is the sum over set
partitions. -/
theorem p2X_aux_parts_eq {R : Type*} [CommRing R] (c W : ℕ → R) (h0 : W 0 = 1)
    (hW : ∀ n, W (n + 1) = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : R) * (c (k + 1) * W (n - k))) {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (s : Finset α), s.card = n → ∑ P ∈ p2X_aux_parts s, ∏ D ∈ P, c D.card = W n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, has⟩
    · have hn : n = 0 := by simpa using hs.symm
      subst hn
      have h1 : p2X_aux_parts (∅ : Finset α) = {∅} := by
        ext P
        rw [p2X_aux_mem_parts, Finset.mem_singleton]
        constructor
        · rintro ⟨h0, -, h⟩
          refine Finset.eq_empty_of_forall_notMem fun B hB ↦ h0 ?_
          have : B ⊆ ∅ := h ▸ Finset.subset_biUnion_of_mem id hB
          rwa [← Finset.subset_empty.1 this]
        · rintro rfl
          simp
      rw [h1, Finset.sum_singleton, Finset.prod_empty, h0]
    · obtain ⟨t, hat, rfl⟩ : ∃ t, a ∉ t ∧ insert a t = s :=
        ⟨s.erase a, Finset.notMem_erase a s, Finset.insert_erase has⟩
      rw [Finset.card_insert_of_notMem hat] at hs
      subst hs
      have h2 : ∀ u ∈ t.powerset, c (u.card + 1) *
          ∑ P ∈ p2X_aux_parts (t \ u), ∏ D ∈ P, c D.card =
          (fun k ↦ c (k + 1) * W (t.card - k)) u.card := by
        intro u hu
        rw [ih (t.card - u.card) (by omega) (t \ u)
          (Finset.card_sdiff_of_subset (Finset.mem_powerset.1 hu))]
      rw [p2X_aux_parts_insert c a t hat, Finset.sum_congr rfl h2,
        Finset.sum_powerset_apply_card (fun k ↦ c (k + 1) * W (t.card - k)), hW]
      exact Finset.sum_congr rfl fun k _ ↦ nsmul_eq_mul _ _

/-- (Appendix B, l.181-190) "Expanding the product gives all simple graphs on the labels `[m]`. The
sum over lattice vertices factors over the connected components […] summation over the
partitions `π` of `[m]` gives `Q^occ(z, q) = Σ_m (z^m/m!) Σ_π ∏_{D ∈ π} c_{|D|}`", `c_j` the
total connected weight on `j` labels; for a general pair function `g` with `g(i, i) = -1`. -/
theorem p2X_set_partitions {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R] (g : Sym2 V → R) :
    (∀ (m : ℕ) (x : Fin m → V),
      ∏ e ∈ blockEq_expf_pairs (Finset.univ : Finset (Fin m)), (1 + g (e.map x)) =
        ∑ A : SimpleGraph (Fin m), ∏ e ∈ p2K_edges A, g (e.map x)) ∧
    (∀ (T : Finset V) (m : ℕ), p2K_gasSum g T m =
      ∑ π : Finpartition (Finset.univ : Finset (Fin m)),
        ∏ D ∈ π.parts, p2K_connSum g T D.card) ∧
    ∀ [Algebra ℚ R], (∀ i, g s(i, i) = -1) →
      ((p2K_Qpair g : Polynomial R) : PowerSeries R) = PowerSeries.mk fun m ↦
        (m.factorial : ℚ)⁻¹ • ∑ π : Finpartition (Finset.univ : Finset (Fin m)),
          ∏ D ∈ π.parts, p2K_connSum g Finset.univ D.card := by
  classical
  have h2 : ∀ (T : Finset V) (m : ℕ), p2K_gasSum g T m =
      ∑ π : Finpartition (Finset.univ : Finset (Fin m)),
        ∏ D ∈ π.parts, p2K_connSum g T D.card := by
    intro T m
    rw [← p2X_aux_parts_eq (fun j ↦ p2K_connSum g T j) (fun j ↦ p2K_gasSum g T j)
      (p2K_gasSum_zero g T) (p2K_gasSum_succ g T) m (Finset.univ : Finset (Fin m))
      (by simp)]
    symm
    refine Finset.sum_bij (fun π _ ↦ π.parts) (fun π _ ↦ ?_) (fun π _ ρ _ h ↦ Finpartition.ext h)
      (fun P hP ↦ ?_) fun _ _ ↦ rfl
    · rw [p2X_aux_mem_parts]
      exact ⟨π.bot_notMem, fun B hB D hD h ↦ π.disjoint hB hD h, π.biUnion_parts⟩
    · rw [p2X_aux_mem_parts] at hP
      refine ⟨⟨P, ?_, ?_, hP.1⟩, Finset.mem_univ _, rfl⟩
      · rw [Finset.supIndep_iff_pairwiseDisjoint]
        exact fun B hB D hD h ↦ hP.2.1 B hB D hD h
      · rw [Finset.sup_eq_biUnion]
        exact hP.2.2
  refine ⟨fun m x ↦ ?_, h2, fun hg ↦ ?_⟩
  · rw [Finset.prod_one_add]
    symm
    refine Finset.sum_bij (fun A _ ↦ p2K_edges A) (fun A _ ↦ ?_) (fun A _ B _ h ↦ ?_)
      (fun E hE ↦ ?_) fun _ _ ↦ rfl
    · exact Finset.mem_powerset.2 (Finset.filter_subset _ _)
    · ext a b
      rw [← blockEq_expf_mk_mem_edges, ← blockEq_expf_mk_mem_edges]
      have h1 : blockEq_expf_edges A = blockEq_expf_edges B := h
      rw [h1]
    · rw [Finset.mem_powerset] at hE
      refine ⟨SimpleGraph.fromEdgeSet E, Finset.mem_univ _, ?_⟩
      ext e
      induction e with
      | _ a b =>
        rw [blockEq_expf_mk_mem_edges, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (blockEq_expf_mk_mem_pairs.1 (hE h)).2.2⟩⟩
  · rw [p2K_occ g hg]
    congr 1
    funext m
    rw [h2]

end Ising3D
