import Ising.PaperII.Cubic.BoundaryRecursion.Definitions

/-!
# Generic finite-graph lemmas for the boundary recursion and the real bounds (stage AD)

Lemmas on the per-edge polynomials `cubAA_P`, `cubAA_N` of stage AA used in Sections 3-4 of
`manuscript/cubic_ising_ams.tex` (tex 509-773):

* `cubAD_bdry_union_of_disjoint`, `cubAD_N_union_split`: incidence parity is additive on
  edge-disjoint unions, hence `N_{J ∪ E₀}(S) = Σ_{F ⊆ J} x^F N_{E₀}(S △ ∂F)`
  (tex 568-589, proof of Theorem 3.3);
* `cubAD_N_eq_zero_of_not_subset`, `cubAD_N_union_sep`, `cubAD_N_biUnion_sep`,
  `cubAD_P_biUnion_sep`: factorisation over pieces lying in pairwise disjoint vertex sets;
* `cubAD_N_image`: invariance under relabelling of the vertices (via the helpers
  `cubAD_gr_deg_image`, `cubAD_gr_bdry_image`: relabelling preserves degrees and boundaries);
* `cubAD_aeval_P_congr`, `cubAD_aeval_P_union_bounds`, `cubAD_prod_dir`: repeated edge addition,
  `P_E ≤ P_{E ∪ D} ≤ P_E ∏_{e ∈ D} (1 + x_e)` on `[0, 1]^{E ∪ D}` (Lemma 3.2 iterated).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

variable {V : Type*} [DecidableEq V]

/-- Incidence parity is additive on edge-disjoint unions: `∂(A ∪ B) = ∂A △ ∂B`. -/
theorem cubAD_bdry_union_of_disjoint {A B : Finset (Sym2 V)} (h : Disjoint A B) :
    cubAA_bdry (A ∪ B) = symmDiff (cubAA_bdry A) (cubAA_bdry B) := by
  ext v
  rw [Finset.mem_symmDiff, cubAA_mem_bdry, cubAA_mem_bdry, cubAA_mem_bdry, cubAA_deg_union h v,
    Nat.odd_add, ← Nat.not_odd_iff_even]
  tauto

/-- For `F ⊆ J` and `A₀ ⊆ E₀` with `J`, `E₀` disjoint: `∂(F ∪ A₀) = S` iff `∂A₀ = S △ ∂F`. -/
theorem cubAD_gr_bdry_split_iff {J E₀ F A₀ : Finset (Sym2 V)} (h : Disjoint J E₀) (hF : F ⊆ J)
    (hA : A₀ ⊆ E₀) (S : Finset V) :
    cubAA_bdry (F ∪ A₀) = S ↔ cubAA_bdry A₀ = symmDiff S (cubAA_bdry F) := by
  rw [cubAD_bdry_union_of_disjoint ((h.mono_left hF).mono_right hA)]
  constructor
  · rintro rfl
    rw [symmDiff_comm (cubAA_bdry F), symmDiff_symmDiff_cancel_right]
  · intro h'
    rw [h', symmDiff_comm S, symmDiff_symmDiff_cancel_left]

/-- Splitting the edge set along an edge set `J` disjoint from `E₀`:
`N_{J ∪ E₀}(S) = Σ_{F ⊆ J} x^F N_{E₀}(S △ ∂F)`. -/
theorem cubAD_N_union_split {J E₀ : Finset (Sym2 V)} (h : Disjoint J E₀) (S : Finset V) :
    cubAA_N (J ∪ E₀) S = ∑ F ∈ J.powerset,
      (∏ e ∈ F, MvPolynomial.X e) * cubAA_N E₀ (symmDiff S (cubAA_bdry F)) := by
  unfold cubAA_N
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_finset_product' ((J.powerset ×ˢ E₀.powerset).filter
    fun p ↦ cubAA_bdry p.2 = symmDiff S (cubAA_bdry p.1)) _ _
    (fun p ↦ by simp only [Finset.mem_filter, Finset.mem_product, and_assoc])
    (f := fun F A ↦ (∏ e ∈ F, MvPolynomial.X e) * ∏ e ∈ A, (MvPolynomial.X e :
      MvPolynomial (Sym2 V) ℤ))]
  symm
  refine Finset.sum_nbij' (fun p ↦ p.1 ∪ p.2) (fun A ↦ (A ∩ J, A ∩ E₀)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨F, A₀⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hp ⊢
    exact ⟨Finset.union_subset_union hp.1.1 hp.1.2,
      (cubAD_gr_bdry_split_iff h hp.1.1 hp.1.2 S).2 hp.2⟩
  · intro A hA
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hA ⊢
    have hA' : A ∩ J ∪ A ∩ E₀ = A := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hA.1]
    have hb := hA.2
    rw [← hA'] at hb
    exact ⟨⟨Finset.inter_subset_right, Finset.inter_subset_right⟩,
      (cubAD_gr_bdry_split_iff h Finset.inter_subset_right Finset.inter_subset_right S).1 hb⟩
  · rintro ⟨F, A₀⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hp
    have e₁ : (F ∪ A₀) ∩ J = F := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp.1.1,
        Finset.disjoint_iff_inter_eq_empty.mp (h.symm.mono_left hp.1.2), Finset.union_empty]
    have e₂ : (F ∪ A₀) ∩ E₀ = A₀ := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp.1.2,
        Finset.disjoint_iff_inter_eq_empty.mp (h.mono_left hp.1.1), Finset.empty_union]
    simp [e₁, e₂]
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_powerset] at hA
    simp only
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hA.1]
  · rintro ⟨F, A₀⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hp
    simp only
    rw [Finset.prod_union ((h.mono_left hp.1.1).mono_right hp.1.2)]

/-- `N_E(S) = 0` unless `S` consists of vertices incident with `E` (a boundary `∂A`, `A ⊆ E`,
consists of such vertices). -/
theorem cubAD_N_eq_zero_of_not_subset {E : Finset (Sym2 V)} {S : Finset V}
    (h : ¬ S ⊆ cubAA_verts E) : cubAA_N E S = 0 := by
  refine Finset.sum_eq_zero fun A hA ↦ ?_
  obtain ⟨hAE, hAS⟩ := Finset.mem_filter.1 hA
  exact absurd (hAS ▸ (cubAA_bdry_subset_verts A).trans
    (cubAA_verts_mono (Finset.mem_powerset.1 hAE))) h

/-- Factorisation over two pieces lying in disjoint vertex sets `W₁`, `W₂`: for `T ⊆ W₁ ∪ W₂`,
`N_{E₁ ∪ E₂}(T) = N_{E₁}(T ∩ W₁) N_{E₂}(T ∩ W₂)`. -/
theorem cubAD_N_union_sep {E₁ E₂ : Finset (Sym2 V)} {W₁ W₂ : Finset V} (hW : Disjoint W₁ W₂)
    (h₁ : cubAA_verts E₁ ⊆ W₁) (h₂ : cubAA_verts E₂ ⊆ W₂) {T : Finset V} (hT : T ⊆ W₁ ∪ W₂) :
    cubAA_N (E₁ ∪ E₂) T = cubAA_N E₁ (T ∩ W₁) * cubAA_N E₂ (T ∩ W₂) := by
  have hd : Disjoint (cubAA_verts E₁) (cubAA_verts E₂) := (hW.mono_left h₁).mono_right h₂
  by_cases hT₂ : T ∩ W₂ ⊆ cubAA_verts E₂
  · rw [cubAA_N_union hd]
    have e₂ : T.filter (fun v ↦ v ∈ cubAA_verts E₂) = T ∩ W₂ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_inter]
      exact ⟨fun hv ↦ ⟨hv.1, h₂ hv.2⟩, fun hv ↦ ⟨hv.1, hT₂ (Finset.mem_inter.2 hv)⟩⟩
    have e₁ : T.filter (fun v ↦ v ∉ cubAA_verts E₂) = T ∩ W₁ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨hv, hv'⟩
        refine ⟨hv, ?_⟩
        rcases Finset.mem_union.1 (hT hv) with hv1 | hv2
        · exact hv1
        · exact absurd (hT₂ (Finset.mem_inter.2 ⟨hv, hv2⟩)) hv'
      · rintro ⟨hv, hv1⟩
        exact ⟨hv, fun hv2 ↦ Finset.disjoint_left.1 hW hv1 (h₂ hv2)⟩
    rw [e₁, e₂]
  · rw [cubAD_N_eq_zero_of_not_subset hT₂, mul_zero]
    refine cubAD_N_eq_zero_of_not_subset fun hsub ↦ hT₂ fun v hv ↦ ?_
    obtain ⟨hvT, hvW⟩ := Finset.mem_inter.1 hv
    rcases Finset.mem_union.1 (cubAA_verts_union E₁ E₂ ▸ hsub hvT) with hv1 | hv2
    · exact absurd hvW (Finset.disjoint_left.1 hW (h₁ hv1))
    · exact hv2

/-- Factorisation over a family of pieces lying in pairwise disjoint vertex sets: for
`T ⊆ ⋃_i W_i`, `N_{⋃_i E_i}(T) = ∏_i N_{E_i}(T ∩ W_i)`. -/
theorem cubAD_N_biUnion_sep {ι : Type*} [DecidableEq ι] (s : Finset ι) (W : ι → Finset V)
    (E : ι → Finset (Sym2 V)) (hW : (s : Set ι).PairwiseDisjoint W)
    (hE : ∀ i ∈ s, cubAA_verts (E i) ⊆ W i) {T : Finset V} (hT : T ⊆ s.biUnion W) :
    cubAA_N (s.biUnion E) T = ∏ i ∈ s, cubAA_N (E i) (T ∩ W i) := by
  induction s using Finset.induction_on generalizing T with
  | empty =>
    rw [Finset.biUnion_empty] at hT
    rw [Finset.subset_empty.1 hT]
    simp [cubAA_N, Finset.filter_singleton, cubAA_bdry_empty]
  | insert a s ha ih =>
    have hWs : (s : Set ι).PairwiseDisjoint W :=
      hW.subset (Finset.coe_subset.2 (Finset.subset_insert a s))
    have hEs : ∀ i ∈ s, cubAA_verts (E i) ⊆ W i := fun i hi ↦ hE i (Finset.mem_insert_of_mem hi)
    have hdisj : Disjoint (W a) (s.biUnion W) := by
      rw [Finset.disjoint_biUnion_right]
      intro i hi
      exact hW (Finset.mem_coe.2 (Finset.mem_insert_self a s))
        (Finset.mem_coe.2 (Finset.mem_insert_of_mem hi)) fun hai ↦ ha (hai ▸ hi)
    have hverts : cubAA_verts (s.biUnion E) ⊆ s.biUnion W := by
      intro v hv
      obtain ⟨e, he, hve⟩ := cubAA_mem_verts.1 hv
      obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.1 he
      exact Finset.mem_biUnion.2 ⟨i, hi, hEs i hi (cubAA_mem_verts.2 ⟨e, hei, hve⟩)⟩
    rw [Finset.biUnion_insert] at hT ⊢
    rw [cubAD_N_union_sep hdisj (hE a (Finset.mem_insert_self a s)) hverts hT,
      ih hWs hEs Finset.inter_subset_right, Finset.prod_insert ha]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.inter_assoc, Finset.inter_eq_right.2 (Finset.subset_biUnion_of_mem W hi)]

/-- The even-subgraph polynomial of a union of pieces lying in pairwise disjoint vertex sets is
the product of the polynomials of the pieces. -/
theorem cubAD_P_biUnion_sep {ι : Type*} [DecidableEq ι] (s : Finset ι) (W : ι → Finset V)
    (E : ι → Finset (Sym2 V)) (hW : (s : Set ι).PairwiseDisjoint W)
    (hE : ∀ i ∈ s, cubAA_verts (E i) ⊆ W i) :
    cubAA_P (s.biUnion E) = ∏ i ∈ s, cubAA_P (E i) := by
  have h := cubAD_N_biUnion_sep s W E hW hE (Finset.empty_subset _)
  simp only [Finset.empty_inter, cubAA_N_empty] at h
  exact h

/-- `Sym2.map f` is injective on an edge set `E` when `f` is injective on the vertices of `E`. -/
theorem cubAD_gr_map_injOn {W : Type*} (f : V → W) {E : Finset (Sym2 V)}
    (hf : Set.InjOn f ↑(cubAA_verts E)) : Set.InjOn (Sym2.map f) ↑E := by
  intro e he e' he' hee
  induction e using Sym2.ind with
  | h a b =>
    induction e' using Sym2.ind with
    | h c d =>
      have hv : ∀ {x : V} {e : Sym2 V}, e ∈ (E : Set (Sym2 V)) → x ∈ e →
          x ∈ (cubAA_verts E : Set V) := fun he hx ↦ cubAA_mem_verts.2 ⟨_, he, hx⟩
      have ha := hv he (Sym2.mem_mk_left a b)
      have hb := hv he (Sym2.mem_mk_right a b)
      have hc := hv he' (Sym2.mem_mk_left c d)
      have hd := hv he' (Sym2.mem_mk_right c d)
      rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at hee
      rw [Sym2.eq_iff]
      rcases hee with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hf ha hc h1, hf hb hd h2⟩
      · exact Or.inr ⟨hf ha hd h1, hf hb hc h2⟩

/-- Relabelling preserves degrees: for `A ⊆ E`, `f` injective on the vertices of `E` and a
vertex `v` of `E`, `deg_{f(A)}(f v) = deg_A(v)`. -/
theorem cubAD_gr_deg_image {W : Type*} [DecidableEq W] (f : V → W) {E A : Finset (Sym2 V)}
    (hf : Set.InjOn f ↑(cubAA_verts E)) (hA : A ⊆ E) {v : V} (hv : v ∈ cubAA_verts E) :
    cubAA_deg (A.image (Sym2.map f)) (f v) = cubAA_deg A v := by
  rw [cubAA_deg, cubAA_deg, Finset.filter_image, Finset.card_image_of_injOn
    ((cubAD_gr_map_injOn f hf).mono (Finset.coe_subset.2 ((Finset.filter_subset _ _).trans hA)))]
  congr 1
  refine Finset.filter_congr fun e he ↦ ?_
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨a, ha, hfa⟩
    have haE : a ∈ cubAA_verts E := cubAA_mem_verts.2 ⟨e, hA he, ha⟩
    rwa [← hf haE hv hfa]
  · exact fun hve ↦ ⟨v, hve, rfl⟩

/-- Relabelling commutes with the boundary: for `A ⊆ E` and `f` injective on the vertices of
`E`, `∂ f(A) = f(∂A)`. -/
theorem cubAD_gr_bdry_image {W : Type*} [DecidableEq W] (f : V → W) {E A : Finset (Sym2 V)}
    (hf : Set.InjOn f ↑(cubAA_verts E)) (hA : A ⊆ E) :
    cubAA_bdry (A.image (Sym2.map f)) = (cubAA_bdry A).image f := by
  ext w
  rw [Finset.mem_image]
  constructor
  · intro hw
    obtain ⟨e', he', hwe'⟩ := cubAA_mem_verts.1 (cubAA_bdry_subset_verts _ hw)
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 he'
    obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.1 hwe'
    have haE : a ∈ cubAA_verts E := cubAA_mem_verts.2 ⟨e, hA he, ha⟩
    refine ⟨a, ?_, rfl⟩
    rw [cubAA_mem_bdry, ← cubAD_gr_deg_image f hf hA haE, ← cubAA_mem_bdry]
    exact hw
  · rintro ⟨a, ha, rfl⟩
    have haE : a ∈ cubAA_verts E := cubAA_verts_mono hA (cubAA_bdry_subset_verts A ha)
    rw [cubAA_mem_bdry, cubAD_gr_deg_image f hf hA haE, ← cubAA_mem_bdry]
    exact ha

/-- Relabelling of the vertices: for a map `f` injective on the vertices of `E` and on `S`,
`N_{f(E)}(f(S)) = N_E(S)` with the edge variables renamed along `f`. -/
theorem cubAD_N_image {W : Type*} [DecidableEq W] (f : V → W) {E : Finset (Sym2 V)}
    {S : Finset V} (hf : Set.InjOn f ↑(cubAA_verts E ∪ S)) :
    cubAA_N (E.image (Sym2.map f)) (S.image f) =
      MvPolynomial.rename (Sym2.map f) (cubAA_N E S) := by
  have hfE : Set.InjOn f ↑(cubAA_verts E) :=
    hf.mono (Finset.coe_subset.2 Finset.subset_union_left)
  have hg := cubAD_gr_map_injOn f hfE
  unfold cubAA_N
  rw [Finset.powerset_image, Finset.filter_image, Finset.sum_image, map_sum]
  · refine Finset.sum_congr (Finset.filter_congr fun A hA ↦ ?_) fun A hA ↦ ?_
    · have hAE := Finset.mem_powerset.1 hA
      have h1 : ((cubAA_bdry A : Finset V) : Set V) ⊆ ↑(cubAA_verts E ∪ S) :=
        Finset.coe_subset.2 (((cubAA_bdry_subset_verts A).trans (cubAA_verts_mono hAE)).trans
          Finset.subset_union_left)
      have h2 : ((S : Finset V) : Set V) ⊆ ↑(cubAA_verts E ∪ S) :=
        Finset.coe_subset.2 Finset.subset_union_right
      rw [cubAD_gr_bdry_image f hfE hAE, ← Finset.coe_inj, Finset.coe_image, Finset.coe_image,
        hf.image_eq_image_iff h1 h2, Finset.coe_inj]
    · have hAE := Finset.mem_powerset.1 (Finset.mem_filter.1 hA).1
      rw [map_prod, Finset.prod_image fun e he e' he' h ↦ hg (hAE he) (hAE he') h]
      exact Finset.prod_congr rfl fun e _ ↦ (MvPolynomial.rename_X _ _).symm
  · intro A hA A' hA' h
    have h1 : (A : Set (Sym2 V)) ⊆ ↑E :=
      Finset.coe_subset.2 (Finset.mem_powerset.1 (Finset.mem_filter.1 hA).1)
    have h2 : (A' : Set (Sym2 V)) ⊆ ↑E :=
      Finset.coe_subset.2 (Finset.mem_powerset.1 (Finset.mem_filter.1 hA').1)
    rw [← Finset.coe_inj, ← hg.image_eq_image_iff h1 h2, ← Finset.coe_image, ← Finset.coe_image]
    exact congrArg _ h

/-- The value `P_E(x)` depends only on the weights of the edges of `E`. -/
theorem cubAD_aeval_P_congr {E : Finset (Sym2 V)} {x y : Sym2 V → ℝ}
    (h : ∀ e ∈ E, x e = y e) :
    MvPolynomial.aeval x (cubAA_P E) = MvPolynomial.aeval y (cubAA_P E) := by
  rw [cubAA_P, map_sum, map_sum]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun e he ↦ ?_
  rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  exact h e (Finset.mem_powerset.1 (Finset.mem_filter.1 hA).1 he)

/-- One edge addition (Lemma 3.2, tex 487-505) in product form: for a loopless `E`, a new edge
`e` and weights in `[0, 1]` on `E + e`, `P_E(x) ≤ P_{E+e}(x) ≤ P_E(x) (1 + x_e)`. -/
theorem cubAD_gr_aeval_P_insert_bounds {E : Finset (Sym2 V)} {e : Sym2 V} (he : e ∉ E)
    (hl : ∀ f ∈ E, ¬ f.IsDiag) (x : Sym2 V → ℝ)
    (hx : ∀ f ∈ insert e E, 0 ≤ x f ∧ x f ≤ 1) :
    MvPolynomial.aeval x (cubAA_P E) ≤ MvPolynomial.aeval x (cubAA_P (insert e E)) ∧
      MvPolynomial.aeval x (cubAA_P (insert e E)) ≤
        MvPolynomial.aeval x (cubAA_P E) * (1 + x e) := by
  have hP := cubAA_one_le_aeval_P E x fun f hf ↦ (hx f (Finset.mem_insert_of_mem hf)).1
  have hPpos : 0 < MvPolynomial.aeval x (cubAA_P E) := one_pos.trans_le hP
  induction e using Sym2.ind with
  | h u v =>
    obtain ⟨h1, h2⟩ := cubAA_P_insert_div_mem_Icc E hl he x hx
    rw [le_div_iff₀ hPpos, one_mul] at h1
    rw [div_le_iff₀ hPpos, mul_comm] at h2
    exact ⟨h1, h2⟩

/-- Repeated edge addition (Lemma 3.2 iterated, tex 487-507): for disjoint loopless edge sets
`E`, `D` and weights in `[0, 1]`, `P_E(x) ≤ P_{E ∪ D}(x) ≤ P_E(x) ∏_{e ∈ D} (1 + x_e)`. -/
theorem cubAD_aeval_P_union_bounds {E D : Finset (Sym2 V)} (hED : Disjoint E D)
    (hl : ∀ e ∈ E ∪ D, ¬ e.IsDiag) (x : Sym2 V → ℝ)
    (hx : ∀ e ∈ E ∪ D, 0 ≤ x e ∧ x e ≤ 1) :
    MvPolynomial.aeval x (cubAA_P E) ≤ MvPolynomial.aeval x (cubAA_P (E ∪ D)) ∧
      MvPolynomial.aeval x (cubAA_P (E ∪ D)) ≤
        MvPolynomial.aeval x (cubAA_P E) * ∏ e ∈ D, (1 + x e) := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert e D he ih =>
    have hED' : Disjoint E D := hED.mono_right (Finset.subset_insert e D)
    have heE : e ∉ E := fun h ↦ Finset.disjoint_left.1 hED h (Finset.mem_insert_self e D)
    have hsub : E ∪ D ⊆ E ∪ insert e D :=
      Finset.union_subset_union subset_rfl (Finset.subset_insert e D)
    obtain ⟨ih1, ih2⟩ := ih hED' (fun f hf ↦ hl f (hsub hf)) fun f hf ↦ hx f (hsub hf)
    rw [Finset.union_insert] at hl hx ⊢
    have heED : e ∉ E ∪ D := by
      rw [Finset.mem_union]
      exact fun h ↦ h.elim heE he
    obtain ⟨h1, h2⟩ := cubAD_gr_aeval_P_insert_bounds heED
      (fun f hf ↦ hl f (Finset.mem_insert_of_mem hf)) x hx
    have hxe := hx e (Finset.mem_insert_self e _)
    have hE1 := cubAA_one_le_aeval_P E x
      fun f hf ↦ (hx f (Finset.mem_insert_of_mem (Finset.mem_union_left D hf))).1
    refine ⟨ih1.trans h1, h2.trans ?_⟩
    rw [Finset.prod_insert he, mul_comm (1 + x e), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ih2 (by linarith [hxe.1])

/-- Grouping a product of directional factors by direction:
`∏_{e ∈ D} (1 + t_{d(e)}) = ∏_i (1 + t_i)^{#{e ∈ D : d(e) = i}}`. -/
theorem cubAD_prod_dir {α : Type*} (D : Finset α) (d : α → Fin 3) (t : Fin 3 → ℝ) :
    ∏ e ∈ D, (1 + t (d e)) = ∏ i, (1 + t i) ^ (D.filter fun e ↦ d e = i).card := by
  rw [← Finset.prod_fiberwise' D d (fun i ↦ 1 + t i)]
  exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_const _

end

end Ising3D
