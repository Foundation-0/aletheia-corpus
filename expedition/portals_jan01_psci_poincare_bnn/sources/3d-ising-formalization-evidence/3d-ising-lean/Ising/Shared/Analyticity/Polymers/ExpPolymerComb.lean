import Ising.Shared.Analyticity.Polymers.PolymerSmall

/-!
# Stage G of the Ott route: the combinatorial identity behind the polymer form (G1)

Let `G` be a graph, `R` a finite region and `C : Finset V → Finset V` a *cluster map*: `C A` is
the union of the `C {y}`, `y ∈ A`, and for `y ∈ R` the set `C {y}` is connected and contains
`y`. For a function `φ` on the vertices define the pointwise activity
`ottExp_ptAct C φ γ = Σ_{A ⊆ γ} (∏_{v ∈ A} φ v) · 1{C A = γ}`. Then, for every `R' ⊆ R`,

`Σ_{A ⊆ R', C A ⊆ R'} ∏_{v ∈ A} φ v = Ξ(R')`,

the polymer partition function of the connected subsets of `R'` with the activities
`ottExp_ptAct C φ` (`ottExp_sum_prod_eq_Xi`). This is the decomposition of the cluster `C A`
into its connected components, organised along the polymer recursion
`ottPolymer_Xi_eq_erase_add_sum`: the component of a fixed site `x` in `C A`
(`ottExp_comp G (C A) x`) is split off (`ottExp_sum_fiber`).
-/

namespace Ising3D

variable {V : Type*}

/-- A connected vertex set contained in the union of two separated sets and meeting the first
one lies in the first one. -/
theorem ottExp_subset_of_connected_of_sep [DecidableEq V] {G : SimpleGraph V}
    {γ P Q : Finset V} (hγ : (G.induce (γ : Set V)).Connected) (hsub : γ ⊆ P ∪ Q)
    (hsep : ottPolymer_sep G P Q) {x : V} (hxγ : x ∈ γ) (hxP : x ∈ P) : γ ⊆ P := by
  by_contra hne
  have hT : γ ∩ P ≠ γ := fun h ↦ hne (by rw [← h]; exact Finset.inter_subset_right)
  obtain ⟨u, hu, v, hv, hvT, huv⟩ := ottPolymer_exists_adj_of_connected hγ
    Finset.inter_subset_left ⟨x, Finset.mem_inter.2 ⟨hxγ, hxP⟩⟩ hT
  have hvQ : v ∈ Q := by
    rcases Finset.mem_union.1 (hsub hv) with h | h
    · exact absurd (Finset.mem_inter.2 ⟨hv, h⟩) hvT
    · exact h
  exact (hsep u (Finset.mem_inter.1 hu).2 v hvQ).2 huv

open Classical in
/-- The connected component of `x` in the vertex set `D`: the sites of `D` joined to `x` by a
path of `G` inside `D`. -/
noncomputable def ottExp_comp (G : SimpleGraph V) (D : Finset V) (x : V) : Finset V :=
  D.filter fun y ↦ Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ b ∈ D) x y

/-- Membership in the component `ottExp_comp G D x`. -/
theorem ottExp_mem_comp {G : SimpleGraph V} {D : Finset V} {x y : V} :
    y ∈ ottExp_comp G D x ↔
      y ∈ D ∧ Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ b ∈ D) x y := by
  simp only [ottExp_comp, Finset.mem_filter]

/-- The component of `x` in `D` is a subset of `D`. -/
theorem ottExp_comp_subset (G : SimpleGraph V) (D : Finset V) (x : V) :
    ottExp_comp G D x ⊆ D :=
  fun _ hy ↦ (ottExp_mem_comp.1 hy).1

/-- A site of `D` belongs to its component. -/
theorem ottExp_self_mem_comp {G : SimpleGraph V} {D : Finset V} {x : V} (hx : x ∈ D) :
    x ∈ ottExp_comp G D x :=
  ottExp_mem_comp.2 ⟨hx, Relation.ReflTransGen.refl⟩

/-- The component of a site of `D` is connected. -/
theorem ottExp_comp_connected {G : SimpleGraph V} {D : Finset V} {x : V} (hx : x ∈ D) :
    (G.induce (ottExp_comp G D x : Set V)).Connected := by
  have hxc : x ∈ (ottExp_comp G D x : Set V) := ottExp_self_mem_comp hx
  have h : ∀ y, Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ b ∈ D) x y →
      ∃ hy : y ∈ (ottExp_comp G D x : Set V),
        (G.induce (ottExp_comp G D x : Set V)).Reachable ⟨x, hxc⟩ ⟨y, hy⟩ := by
    intro y hr
    induction hr with
    | refl => exact ⟨hxc, SimpleGraph.Reachable.refl _⟩
    | @tail b c hr' hst ih =>
      obtain ⟨hb, hreach⟩ := ih
      have hc : c ∈ (ottExp_comp G D x : Set V) :=
        Finset.mem_coe.2 (ottExp_mem_comp.2 ⟨hst.2, hr'.tail hst⟩)
      have hadj : (G.induce (ottExp_comp G D x : Set V)).Adj ⟨b, hb⟩ ⟨c, hc⟩ := hst.1
      exact ⟨hc, hreach.trans hadj.reachable⟩
  rw [SimpleGraph.connected_iff]
  refine ⟨fun u v ↦ ?_, ⟨⟨x, hxc⟩⟩⟩
  obtain ⟨_, hu⟩ := h u.1 (ottExp_mem_comp.1 (Finset.mem_coe.1 u.2)).2
  obtain ⟨_, hv⟩ := h v.1 (ottExp_mem_comp.1 (Finset.mem_coe.1 v.2)).2
  exact hu.symm.trans hv

/-- The component of `x` in `D` is separated from the rest of `D`. -/
theorem ottExp_comp_sep [DecidableEq V] (G : SimpleGraph V) (D : Finset V) (x : V) :
    ottPolymer_sep G (ottExp_comp G D x) (D \ ottExp_comp G D x) := by
  intro u hu v hv
  obtain ⟨hvD, hvc⟩ := Finset.mem_sdiff.1 hv
  refine ⟨fun h ↦ hvc (h ▸ hu), fun hadj ↦ hvc ?_⟩
  exact ottExp_mem_comp.2 ⟨hvD, (ottExp_mem_comp.1 hu).2.tail ⟨hadj, hvD⟩⟩

/-- A connected subset `γ ∋ x` of `D` that is separated from the rest of `D` is the component of
`x` in `D`. -/
theorem ottExp_comp_eq [DecidableEq V] {G : SimpleGraph V} {D γ : Finset V} {x : V}
    (hγ : (G.induce (γ : Set V)).Connected) (hx : x ∈ γ) (hγD : γ ⊆ D)
    (hsep : ottPolymer_sep G γ (D \ γ)) : ottExp_comp G D x = γ := by
  have hxc : x ∈ ottExp_comp G D x := ottExp_self_mem_comp (hγD hx)
  apply Finset.Subset.antisymm
  · refine ottExp_subset_of_connected_of_sep (ottExp_comp_connected (hγD hx)) ?_ hsep hxc hx
    intro y hy
    by_cases h : y ∈ γ
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨ottExp_comp_subset G D x hy, h⟩)
  · refine ottExp_subset_of_connected_of_sep hγ ?_ (ottExp_comp_sep G D x) hx hxc
    intro y hy
    by_cases h : y ∈ ottExp_comp G D x
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hγD hy, h⟩)

/-- The pointwise activity of a set `γ` for a cluster map `C` and local factors `φ`:
`Σ_{A ⊆ γ} (∏_{v ∈ A} φ v) · 1{C A = γ}`. -/
def ottExp_ptAct [DecidableEq V] (C : Finset V → Finset V) (φ : V → ℂ) (γ : Finset V) : ℂ :=
  ∑ A ∈ γ.powerset, (∏ v ∈ A, φ v) * if C A = γ then 1 else 0

/-- **Splitting off the component of `x`.** For a cluster map `C` and a set `γ ∋ x` of `R'`:
the sets `A ⊆ R'` with `C A ⊆ R'` whose cluster has `γ` as the component of `x` are the unions
`A₁ ∪ A₂` with `A₁ ⊆ γ`, `C A₁ = γ` and `A₂`, `C A₂` far from `γ`. -/
theorem ottExp_sum_fiber [DecidableEq V] (G : SimpleGraph V) {R : Finset V}
    {C : Finset V → Finset V} (hU : ∀ A, C A = A.biUnion fun y ↦ C {y})
    (hself : ∀ y ∈ R, y ∈ C {y}) (hconn : ∀ y ∈ R, (G.induce (C {y} : Set V)).Connected)
    (φ : V → ℂ) {R' : Finset V} (hR' : R' ⊆ R) {x : V} {γ : Finset V} (hγ : γ ⊆ R')
    (hxγ : x ∈ γ) :
    ∑ A ∈ R'.powerset.filter (fun A ↦ C A ⊆ R' ∧ x ∈ C A ∧ ottExp_comp G (C A) x = γ),
        ∏ v ∈ A, φ v =
      ottPolymer_trunc G (ottExp_ptAct C φ) γ *
        ∑ A ∈ (ottPolymer_far G R' γ).powerset.filter
          (fun A ↦ C A ⊆ ottPolymer_far G R' γ), ∏ v ∈ A, φ v := by
  have hunion : ∀ A B, C (A ∪ B) = C A ∪ C B := fun A B ↦ by
    rw [hU (A ∪ B), hU A, hU B, Finset.union_biUnion]
  have hsing : ∀ A, ∀ y ∈ A, C {y} ⊆ C A := fun A y hy ↦ by
    rw [hU A]
    exact Finset.subset_biUnion_of_mem (fun y ↦ C {y}) hy
  have hAC : ∀ A ⊆ R, A ⊆ C A := fun A hA y hy ↦ hsing A y hy (hself y (hA hy))
  by_cases hc : (G.induce (γ : Set V)).Connected
  · rw [ottPolymer_trunc_of_connected hc, ottExp_ptAct]
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_nbij' (fun A ↦ (A ∩ γ, A \ γ)) (fun p ↦ p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
    · intro A hA
      obtain ⟨hAR, hCR, hxA, hcomp⟩ := Finset.mem_filter.1 hA
      rw [Finset.mem_powerset] at hAR
      have hAD : A ⊆ C A := hAC A (hAR.trans hR')
      have hsep : ottPolymer_sep G γ (C A \ γ) := by
        have h := ottExp_comp_sep G (C A) x
        rwa [hcomp] at h
      have hγD : γ ⊆ C A := by
        have h := ottExp_comp_subset G (C A) x
        rwa [hcomp] at h
      have hin : ∀ y ∈ A, y ∈ γ → C {y} ⊆ γ := fun y hy hyγ ↦
        ottExp_subset_of_connected_of_sep (hconn y (hR' (hAR hy)))
          (fun w hw ↦ by
            by_cases h : w ∈ γ
            · exact Finset.mem_union_left _ h
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hsing A y hy hw, h⟩))
          hsep (hself y (hR' (hAR hy))) hyγ
      have hout : ∀ y ∈ A, y ∉ γ → C {y} ⊆ C A \ γ := fun y hy hyγ ↦
        ottExp_subset_of_connected_of_sep (hconn y (hR' (hAR hy)))
          (fun w hw ↦ by
            by_cases h : w ∈ γ
            · exact Finset.mem_union_right _ h
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hsing A y hy hw, h⟩))
          (ottPolymer_sep_symm hsep) (hself y (hR' (hAR hy)))
          (Finset.mem_sdiff.2 ⟨hAD hy, hyγ⟩)
      have h1 : C (A ∩ γ) ⊆ γ := by
        rw [hU (A ∩ γ)]
        exact Finset.biUnion_subset.2 fun y hy ↦
          hin y (Finset.mem_inter.1 hy).1 (Finset.mem_inter.1 hy).2
      have h2 : C (A \ γ) ⊆ C A \ γ := by
        rw [hU (A \ γ)]
        exact Finset.biUnion_subset.2 fun y hy ↦
          hout y (Finset.mem_sdiff.1 hy).1 (Finset.mem_sdiff.1 hy).2
      have h3 : C (A ∩ γ) ∪ C (A \ γ) = C A := by
        rw [← hunion]
        congr 1
        ext w
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      have h4 : C (A ∩ γ) = γ := by
        refine Finset.Subset.antisymm h1 fun w hw ↦ ?_
        have hwD := hγD hw
        rw [← h3] at hwD
        rcases Finset.mem_union.1 hwD with h | h
        · exact h
        · exact absurd hw (Finset.mem_sdiff.1 (h2 h)).2
      refine Finset.mem_product.2 ⟨Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 Finset.inter_subset_right, h4⟩, Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 fun y hy ↦ ?_, fun y hy ↦ ?_⟩⟩
      · obtain ⟨hyA, hyγ⟩ := Finset.mem_sdiff.1 hy
        exact ottPolymer_mem_far.2 ⟨hAR hyA, fun u hu ↦
          hsep u hu y (Finset.mem_sdiff.2 ⟨hAD hyA, hyγ⟩)⟩
      · exact ottPolymer_mem_far.2 ⟨hCR (Finset.mem_sdiff.1 (h2 hy)).1, fun u hu ↦
          hsep u hu y (h2 hy)⟩
    · rintro ⟨A₁, A₂⟩ hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      obtain ⟨hA₁, hC₁⟩ := Finset.mem_filter.1 h1
      obtain ⟨hA₂, hC₂⟩ := Finset.mem_filter.1 h2
      rw [Finset.mem_powerset] at hA₁ hA₂
      have hfar : ottPolymer_far G R' γ ⊆ R' := fun y hy ↦ (ottPolymer_mem_far.1 hy).1
      have hCu : C (A₁ ∪ A₂) = γ ∪ C A₂ := by rw [hunion, hC₁]
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2
        (Finset.union_subset (hA₁.trans hγ) (hA₂.trans hfar)), ?_, ?_, ?_⟩
      · rw [hCu]
        exact Finset.union_subset hγ (hC₂.trans hfar)
      · rw [hCu]
        exact Finset.mem_union_left _ hxγ
      · rw [hCu]
        refine ottExp_comp_eq hc hxγ Finset.subset_union_left fun u hu v hv ↦ ?_
        obtain ⟨hv1, hv2⟩ := Finset.mem_sdiff.1 hv
        exact (ottPolymer_mem_far.1 (hC₂ ((Finset.mem_union.1 hv1).resolve_left hv2))).2 u hu
    · intro A _
      ext w
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    · rintro ⟨A₁, A₂⟩ hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      have hA₁ := Finset.mem_powerset.1 (Finset.mem_filter.1 h1).1
      have hA₂ := Finset.mem_powerset.1 (Finset.mem_filter.1 h2).1
      have hdis : ∀ w ∈ A₂, w ∉ γ := fun w hw hwγ ↦
        ((ottPolymer_mem_far.1 (hA₂ hw)).2 w hwγ).1 rfl
      refine Prod.ext (Finset.ext fun w ↦ ?_) (Finset.ext fun w ↦ ?_)
      · simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨h | h, hw⟩
          · exact h
          · exact absurd hw (hdis w h)
        · exact fun h ↦ ⟨Or.inl h, hA₁ h⟩
      · simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨h | h, hw⟩
          · exact absurd (hA₁ h) hw
          · exact h
        · exact fun h ↦ ⟨Or.inr h, hdis w h⟩
    · exact fun A _ ↦ (Finset.prod_inter_mul_prod_sdiff A γ φ).symm
  · rw [ottPolymer_trunc_of_not_connected hc, zero_mul]
    refine Finset.sum_eq_zero fun A hA ↦ ?_
    obtain ⟨-, -, hxA, hcomp⟩ := Finset.mem_filter.1 hA
    have h := ottExp_comp_connected (G := G) hxA
    rw [hcomp] at h
    exact absurd h hc

/-- **The pointwise polymer identity.** Let `C` be a cluster map on `R`: `C A = ⋃_{y ∈ A} C {y}`
and, for `y ∈ R`, `C {y}` is connected and contains `y`. Then for every `R' ⊆ R`,
`Σ_{A ⊆ R', C A ⊆ R'} ∏_{v ∈ A} φ v` is the polymer partition function of `R'` with the
activities `ottExp_ptAct C φ` restricted to connected sets. -/
theorem ottExp_sum_prod_eq_Xi [DecidableEq V] (G : SimpleGraph V) {R : Finset V}
    {C : Finset V → Finset V} (hU : ∀ A, C A = A.biUnion fun y ↦ C {y})
    (hself : ∀ y ∈ R, y ∈ C {y}) (hconn : ∀ y ∈ R, (G.induce (C {y} : Set V)).Connected)
    (φ : V → ℂ) (R' : Finset V) (hR' : R' ⊆ R) :
    ∑ A ∈ R'.powerset.filter (fun A ↦ C A ⊆ R'), ∏ v ∈ A, φ v =
      ottPolymer_Xi G (ottPolymer_trunc G (ottExp_ptAct C φ)) R' := by
  have hsing : ∀ A, ∀ y ∈ A, C {y} ⊆ C A := fun A y hy ↦ by
    rw [hU A]
    exact Finset.subset_biUnion_of_mem (fun y ↦ C {y}) hy
  have hAC : ∀ A ⊆ R, A ⊆ C A := fun A hA y hy ↦ hsing A y hy (hself y (hA hy))
  induction R' using Finset.strongInduction with
  | H R' ih =>
    rcases R'.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · have h0 : C ∅ = ∅ := by rw [hU ∅, Finset.biUnion_empty]
      rw [ottPolymer_Xi_empty, Finset.powerset_empty, Finset.sum_filter, Finset.sum_singleton,
        Finset.prod_empty, h0]
      simp
    · rw [ottPolymer_Xi_eq_erase_add_sum G _ R' x, ← ih (R'.erase x) (Finset.erase_ssubset hx)
        ((Finset.erase_subset _ _).trans hR')]
      have hfar : ∀ γ ∈ R'.powerset.filter (x ∈ ·),
          ottPolymer_trunc G (ottExp_ptAct C φ) γ *
            ottPolymer_Xi G (ottPolymer_trunc G (ottExp_ptAct C φ)) (ottPolymer_far G R' γ) =
          ∑ A ∈ R'.powerset.filter
            (fun A ↦ C A ⊆ R' ∧ x ∈ C A ∧ ottExp_comp G (C A) x = γ), ∏ v ∈ A, φ v := by
        intro γ hγ
        obtain ⟨hγR, hxγ⟩ := Finset.mem_filter.1 hγ
        rw [Finset.mem_powerset] at hγR
        have hsub : ottPolymer_far G R' γ ⊆ R' := fun y hy ↦ (ottPolymer_mem_far.1 hy).1
        have hss : ottPolymer_far G R' γ ⊂ R' :=
          Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun h ↦
            ((ottPolymer_mem_far.1 (h ▸ hx)).2 x hxγ).1 rfl⟩
        rw [← ih _ hss (hsub.trans hR'), ottExp_sum_fiber G hU hself hconn φ hR' hγR hxγ]
      rw [Finset.sum_congr rfl hfar, ← Finset.sum_filter_add_sum_filter_not
        (R'.powerset.filter (fun A ↦ C A ⊆ R')) (fun A ↦ x ∉ C A)]
      congr 1
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext A
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
        constructor
        · rintro ⟨⟨hA, hCA⟩, hxC⟩
          exact ⟨⟨hA, fun hxA ↦ hxC (hAC A (hA.trans hR') hxA)⟩, hCA, hxC⟩
        · rintro ⟨⟨hA, -⟩, hCA, hxC⟩
          exact ⟨⟨hA, hCA⟩, hxC⟩
      · have hmaps : ∀ A ∈ (R'.powerset.filter (fun A ↦ C A ⊆ R')).filter (fun A ↦ ¬x ∉ C A),
            ottExp_comp G (C A) x ∈ R'.powerset.filter (x ∈ ·) := by
          intro A hA
          obtain ⟨hA, hxC⟩ := Finset.mem_filter.1 hA
          obtain ⟨-, hCA⟩ := Finset.mem_filter.1 hA
          exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2
            ((ottExp_comp_subset G (C A) x).trans hCA), ottExp_self_mem_comp (not_not.1 hxC)⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext A
        simp only [Finset.mem_filter, Finset.mem_powerset, not_not]
        tauto

end Ising3D
