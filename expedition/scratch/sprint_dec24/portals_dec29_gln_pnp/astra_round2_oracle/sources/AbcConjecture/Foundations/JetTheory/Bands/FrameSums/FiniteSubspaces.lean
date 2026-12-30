module

public import AbcConjecture.Foundations.JetTheory.Bands.FinitaryGroup

@[expose] public section

open Filter Module Submodule
noncomputable section
namespace AbcFoundations.JetTheory.Top
variable {p : ℕ} [Fact p.Prime]

abbrev Sp (p : ℕ) [Fact p.Prime] := Submodule (ZMod p) (Vec p)
abbrev line (d : Vec p) : Sp p := span (ZMod p) {d}
abbrev coord (p : ℕ) [Fact p.Prime] (s : Finset ℕ) : Sp p := Finsupp.supported (ZMod p) (ZMod p) (s : Set ℕ)
abbrev A (p : ℕ) [Fact p.Prime] (n : ℕ) : Sp p := coord p (Finset.range n)

theorem mem_coord {s : Finset ℕ} {v : Vec p} : v ∈ coord p s ↔ ∀ i ∉ s, v i = 0 := by
  simp [Finsupp.mem_supported']
theorem mem_A {n : ℕ} {v : Vec p} : v ∈ A p n ↔ ∀ i ≥ n, v i = 0 := by simp [mem_coord]
theorem eStar_apply (i : ℕ) (v : Vec p) : eStar p i v = v i := rfl
instance (s : Finset ℕ) : FiniteDimensional (ZMod p) (coord p s) := by
  rw [coord, Finsupp.supported_eq_span_single]
  exact FiniteDimensional.span_of_finite _ (s.finite_toSet.image _)
theorem coord_empty : coord p ∅ = ⊥ := by simp [coord]
theorem coord_insert (i : ℕ) (s : Finset ℕ) : coord p (insert i s) = line (e p i) ⊔ coord p s := by
  rw [coord, coord, Finsupp.supported_eq_span_single, Finsupp.supported_eq_span_single, Finset.coe_insert,
    Set.image_insert_eq, span_insert]
  rfl
theorem e_mem_coord {i : ℕ} {s : Finset ℕ} : e p i ∈ coord p s ↔ i ∈ s := by
  refine ⟨fun h => by_contra fun hi => ?_, fun h => mem_coord.2 fun j hj => ?_⟩
  · simpa [e] using mem_coord.1 h i hi
  · exact Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem h hj).symm
theorem coord_inf_ker (s : Finset ℕ) (i : ℕ) : coord p s ⊓ LinearMap.ker (eStar p i) = coord p (s.erase i) := by
  ext v
  simp only [mem_inf, mem_coord, LinearMap.mem_ker, eStar_apply, Finset.mem_erase]
  grind

theorem eventually_mem_A (v : Vec p) : ∀ᶠ n in atTop, v ∈ A p n := by
  filter_upwards [eventually_gt_atTop (v.support.sup id)] with n hn
  refine mem_A.2 fun i hi => by_contra fun h => ?_
  exact (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h)).not_gt (hn.trans_le hi)
theorem eventually_le_A (B : Sp p) [FiniteDimensional (ZMod p) B] : ∀ᶠ n in atTop, B ≤ A p n := by
  obtain ⟨s, rfl⟩ := (Submodule.fg_iff_finiteDimensional B).2 inferInstance
  filter_upwards [(eventually_all_finset s).2 fun v _ => eventually_mem_A v] with n hn using span_le.2 hn

theorem finrank_step {B : Sp p} [FiniteDimensional (ZMod p) B] {d : Vec p} (hd : d ∉ B) :
    (finrank (ZMod p) ↥(line d ⊔ B) : ℝ) = finrank (ZMod p) B + 1 := by
  have sum := finrank_sup_add_finrank_inf_eq (line d) B
  rw [(disjoint_span_singleton_of_notMem hd).symm.eq_bot, finrank_bot,
    finrank_span_singleton fun h : d = 0 => hd (h ▸ B.zero_mem)] at sum
  exact_mod_cast sum.trans (add_comm _ _)
theorem line_sup_ker {B : Sp p} {d : Vec p} {φ : Form p} (hd : d ∈ B) (h : φ d ≠ 0) :
    line d ⊔ B ⊓ LinearMap.ker φ = B := by
  refine le_antisymm (sup_le ((span_singleton_le_iff_mem _ _).2 hd) inf_le_left) fun v hv => ?_
  refine mem_sup.2 ⟨(φ v / φ d) • d, smul_mem _ _ (mem_span_singleton_self d), v - (φ v / φ d) • d,
    ⟨sub_mem hv (smul_mem _ _ hd), ?_⟩, add_sub_cancel _ _⟩
  simp [h]
theorem finrank_ker {B : Sp p} [FiniteDimensional (ZMod p) B] {d : Vec p} {φ : Form p} (hd : d ∈ B) (h : φ d ≠ 0) :
    (finrank (ZMod p) B : ℝ) = finrank (ZMod p) ↥(B ⊓ LinearMap.ker φ) + 1 := by
  rw [← finrank_step (d := d) fun h' => h (mem_inf.1 h').2, line_sup_ker hd h]
theorem notMem_exchange {C : Sp p} {u v : Vec p} (hu : u ∉ C) (hv : v ∉ line u ⊔ C) : u ∉ line v ⊔ C := by
  intro h
  obtain ⟨_, hw, c, hc, e⟩ := mem_sup.1 h
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hw
  obtain rfl | hr := eq_or_ne r 0
  · exact hu (by simpa [← e] using hc)
  · refine hv (((line u ⊔ C).smul_mem_iff hr).1 ?_)
    rw [eq_sub_of_add_eq e]
    exact sub_mem (mem_sup_left (mem_span_singleton_self u)) (mem_sup_right hc)
theorem step_induction {P : Sp p → Prop} {C B : Sp p} [FiniteDimensional (ZMod p) B] (le : C ≤ B) (base : P C)
    (step : ∀ D d, D ≤ B → d ∈ B → d ∉ D → P D → P (line d ⊔ D)) : P B := by
  classical
  obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional B).2 inferInstance
  have all : ∀ t : Finset (Vec p), (t : Set (Vec p)) ⊆ B → P (span (ZMod p) t ⊔ C) := fun t => by
    induction t using Finset.induction_on with
    | empty => simpa using base
    | insert d t _ ih =>
      intro sub
      rw [Finset.coe_insert, Set.insert_subset_iff] at sub
      rw [Finset.coe_insert, span_insert, sup_assoc]
      by_cases hd : d ∈ span (ZMod p) (t : Set (Vec p)) ⊔ C
      · rw [sup_eq_right.2 ((span_singleton_le_iff_mem _ _).2 hd)]
        exact ih sub.2
      · exact step _ d (sup_le (span_le.2 sub.2) le) sub.1 hd (ih sub.2)
  simpa only [hs, sup_eq_left.2 le] using all s (hs ▸ subset_span)

theorem exists_form {B : Sp p} [FiniteDimensional (ZMod p) B] {d : Vec p} (hd : d ∉ B) :
    ∃ φ : Form p, FinForm p φ ∧ φ d = 1 ∧ ∀ v ∈ B, φ v = 0 := by
  obtain ⟨ψ, h₁, h₂⟩ := exists_dual_map_eq_bot_of_notMem hd inferInstance
  obtain ⟨n, hB, hn⟩ := ((eventually_le_A B).and (eventually_mem_A d)).exists
  let φ : Form p := (ψ d)⁻¹ • ψ ∘ₗ (A p n).subtype ∘ₗ Finsupp.restrictDom _ _ (Finset.range n : Set ℕ)
  have on : ∀ v ∈ A p n, φ v = (ψ d)⁻¹ * ψ v := fun v hv => by
    have : Finsupp.restrictDom (ZMod p) (ZMod p) (Finset.range n : Set ℕ) v = ⟨v, hv⟩ :=
      LinearMap.congr_fun (Finsupp.restrictDom_comp_subtype (R := ZMod p) (Finset.range n : Set ℕ)) ⟨v, hv⟩
    simp [φ, this]
  have one : φ d = 1 := by rw [on d hn, inv_mul_cancel₀ h₁]
  refine ⟨φ, ⟨fun h => by simp [h] at one, ?_⟩, one, fun v hv => ?_⟩
  · filter_upwards [eventually_ge_atTop n] with m hm
    simp [φ, e, Finsupp.restrictDom_apply, Finsupp.filter_single_of_neg, hm]
  · rw [on v (hB hv), show ψ v = 0 from (mem_bot _).1 (h₂ ▸ mem_map_of_mem hv), mul_zero]
theorem exists_far {B : Sp p} [FiniteDimensional (ZMod p) B] {d : Vec p} (hd : d ∉ B) : ∃ g : FinitaryGL p,
    g.1 (e p 0) = d ∧ ∀ᶠ n in atTop, ∀ v ∈ B.map (g⁻¹).1.toLinearMap, (finitarySwap p 0 n).1 v = v := by
  obtain ⟨φ, hφ, h₁, h₂⟩ := exists_form hd
  obtain ⟨g, hg⟩ := FinitaryGL.exists_frame ![d] ![φ] (by simpa using hφ) (by simpa using h₁)
  refine ⟨g, (hg 0).1, ?_⟩
  filter_upwards [eventually_le_A (B.map (g⁻¹).1.toLinearMap)] with n hn v hv
  have far : v n = 0 := mem_A.1 (hn hv) n le_rfl
  have near : v 0 = 0 := by
    obtain ⟨w, hw, rfl⟩ := hv
    exact (LinearMap.congr_fun (hg 0).2 w).trans (h₂ w hw)
  ext i
  change v ((Equiv.swap 0 n).symm i) = v i
  rw [Equiv.symm_swap, Equiv.swap_apply_def]
  split_ifs <;> simp_all
theorem exists_pair {u v : Vec p} (hv : v ≠ 0) (hu : u ∉ line v) :
    ∃ g : FinitaryGL p, g.1 (e p 0) = u ∧ g.1 (e p 1) = v := by
  have ind : LinearIndependent (ZMod p) ![u, v] :=
    LinearIndependent.pair_symm_iff.1 ((LinearIndependent.pair_iff' hv).2 fun r h => hu (mem_span_singleton.2 ⟨r, h⟩))
  obtain ⟨φ, hφ, h⟩ := exists_dual_forms _ ind
  obtain ⟨g, hg⟩ := FinitaryGL.exists_frame _ φ hφ h
  exact ⟨g, (hg 0).1, (hg 1).1⟩

def stab (B : Sp p) : Subgroup (FinitaryGL p) where
  carrier := {g | ∀ v, g.1 v ∈ B ↔ v ∈ B}
  mul_mem' hg hh v := (hg _).trans (hh v)
  one_mem' _ := Iff.rfl
  inv_mem' {g} hg v := by simpa using (hg ((g⁻¹).1 v)).symm
theorem eventually_mem_stab (g : FinitaryGL p) : ∀ᶠ n in atTop, g ∈ stab (A p n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (FinitaryGL.coact_eStar g)
  filter_upwards [eventually_ge_atTop N] with n hn v
  refine mem_A.trans (.trans (forall₂_congr fun i hi => ?_) mem_A.symm)
  have := LinearMap.congr_fun (hN i (hn.trans hi)) (g.1 v)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, eStar_apply] at this
  rw [this]
theorem map_inf_ker {B : Sp p} {g : FinitaryGL p} (hg : g ∈ stab B) (φ : Form p) :
    (B ⊓ LinearMap.ker φ).map g.1.toLinearMap = B ⊓ LinearMap.ker (coact g φ) := by
  ext v
  obtain ⟨v, rfl⟩ := g.1.surjective v
  simp [hg v]
theorem map_stab {B : Sp p} {g : FinitaryGL p} (hg : g ∈ stab B) : B.map g.1.toLinearMap = B := by
  simpa using map_inf_ker hg 0

end AbcFoundations.JetTheory.Top
