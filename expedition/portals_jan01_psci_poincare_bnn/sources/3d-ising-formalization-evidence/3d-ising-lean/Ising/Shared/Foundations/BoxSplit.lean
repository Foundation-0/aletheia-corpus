import Ising.Shared.Foundations.GibbsModel

/-!
# Splitting a box: approximate additivity of the log partition function

Cutting the box `[0, L)` perpendicular to direction `d` into two boxes changes `log Z` by at most
`|K_d|` times the number of cut bonds.
-/

open Filter Topology

namespace Ising3D

/-- A bond of a region is a pair `(x, d)` with both ends `x`, `x + e_d` in the region. -/
theorem mem_bonds_iff {Λ : Finset Site} {b : Site × Fin 3} :
    b ∈ bonds Λ ↔ b.1 ∈ Λ ∧ b.1 + unitVec b.2 ∈ Λ := by
  simp [bonds]

/-- The partition function of a finite region is positive. -/
theorem partitionFn_pos (Λ : Finset Site) (K : Fin 3 → ℝ) (h : ℝ) : 0 < partitionFn Λ K h :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨∅, Finset.empty_mem_powerset Λ⟩

/-- If two exponents differ termwise by at most `c`, then the logarithms of the sums of their
exponentials differ by at most `c`. -/
theorem abs_log_sum_exp_sub_log_sum_exp_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {u v : ι → ℝ} {c : ℝ} (huv : ∀ i ∈ s, |u i - v i| ≤ c) :
    |Real.log (∑ i ∈ s, Real.exp (u i)) - Real.log (∑ i ∈ s, Real.exp (v i))| ≤ c := by
  have hU : 0 < ∑ i ∈ s, Real.exp (u i) := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs
  have hV : 0 < ∑ i ∈ s, Real.exp (v i) := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs
  have h1 : ∑ i ∈ s, Real.exp (u i) ≤ Real.exp c * ∑ i ∈ s, Real.exp (v i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (huv i hi)).2])
  have h2 : ∑ i ∈ s, Real.exp (v i) ≤ Real.exp c * ∑ i ∈ s, Real.exp (u i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (huv i hi)).1])
  have l1 := Real.log_le_log hU h1
  have l2 := Real.log_le_log hV h2
  rw [Real.log_mul (Real.exp_pos c).ne' hV.ne', Real.log_exp] at l1
  rw [Real.log_mul (Real.exp_pos c).ne' hU.ne', Real.log_exp] at l2
  rw [abs_le]
  constructor <;> linarith

/-- Translating a region does not change its partition function. -/
theorem partitionFn_map_addRight (Λ : Finset Site) (a : Site) (K : Fin 3 → ℝ) (h : ℝ) :
    partitionFn (Λ.map (Equiv.addRight a).toEmbedding) K h = partitionFn Λ K h := by
  have hb : bonds (Λ.map (Equiv.addRight a).toEmbedding) =
      (bonds Λ).map ((Equiv.addRight a).prodCongr (Equiv.refl (Fin 3))).toEmbedding := by
    ext b
    simp only [Finset.mem_map_equiv, mem_bonds_iff, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, Equiv.addRight_symm, Equiv.coe_addRight, Equiv.refl_symm,
      Equiv.refl_apply, Prod.map_fst, Prod.map_snd]
    rw [add_right_comm]
  have hs : ∀ (S : Finset Site) (x : Site),
      spin (S.map (Equiv.addRight a).toEmbedding) (x + a) = spin S x := by
    intro S x
    simp [spin, Finset.mem_map_equiv]
  unfold partitionFn
  symm
  refine Finset.sum_nbij' (fun S ↦ S.map (Equiv.addRight a).toEmbedding)
    (fun T ↦ T.map (Equiv.addRight a).symm.toEmbedding) ?_ ?_ ?_ ?_ ?_
  · exact fun S hS ↦ Finset.mem_powerset.2 (Finset.map_subset_map.2 (Finset.mem_powerset.1 hS))
  · intro T hT
    refine Finset.mem_powerset.2 fun x hx ↦ ?_
    rw [Finset.mem_map_equiv, Equiv.symm_symm] at hx
    simpa [Finset.mem_map_equiv] using Finset.mem_powerset.1 hT hx
  · intro S _
    ext x
    simp [Finset.mem_map_equiv]
  · intro S _
    ext x
    simp [Finset.mem_map_equiv]
  · intro S _
    simp only [boltzmann, hb, Finset.sum_map, Equiv.coe_toEmbedding, Equiv.prodCongr_apply,
      Equiv.coe_addRight, Equiv.refl_apply, Prod.map_fst, Prod.map_snd, add_right_comm _ a, hs]

/-- Gluing two disjoint regions changes `log Z` by at most the total coupling of the bonds
joining them. -/
theorem abs_log_partitionFn_union_sub_le {A B : Finset Site} (hAB : Disjoint A B)
    (K : Fin 3 → ℝ) (h : ℝ) :
    |Real.log (partitionFn (A ∪ B) K h) - Real.log (partitionFn A K h) -
        Real.log (partitionFn B K h)| ≤
      ∑ b ∈ bonds (A ∪ B) \ (bonds A ∪ bonds B), |K b.2| := by
  set E : Finset Site → Finset Site → ℝ := fun Λ S ↦
    ∑ b ∈ bonds Λ, K b.2 * spin S b.1 * spin S (b.1 + unitVec b.2) +
      h * ∑ x ∈ Λ, spin S x with hE
  have hZ : ∀ Λ, partitionFn Λ K h = ∑ S ∈ Λ.powerset, Real.exp (E Λ S) := fun _ ↦ rfl
  have hsub : bonds A ∪ bonds B ⊆ bonds (A ∪ B) := by
    intro b hb
    simp only [Finset.mem_union, mem_bonds_iff] at hb ⊢
    tauto
  have hdisj : Disjoint (bonds A) (bonds B) :=
    Finset.disjoint_left.2 fun _ hA hB ↦
      Finset.disjoint_left.1 hAB (mem_bonds_iff.1 hA).1 (mem_bonds_iff.1 hB).1
  have hΛ : partitionFn (A ∪ B) K h =
      ∑ p ∈ A.powerset ×ˢ B.powerset, Real.exp (E (A ∪ B) (p.1 ∪ p.2)) := by
    rw [hZ]
    symm
    refine Finset.sum_nbij' (fun p ↦ p.1 ∪ p.2) (fun S ↦ (S ∩ A, S ∩ B)) ?_ ?_ ?_ ?_
      fun _ _ ↦ rfl
    · intro p hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      exact Finset.mem_powerset.2 (Finset.union_subset_union (Finset.mem_powerset.1 h1)
        (Finset.mem_powerset.1 h2))
    · intro S _
      exact Finset.mem_product.2 ⟨Finset.mem_powerset.2 Finset.inter_subset_right,
        Finset.mem_powerset.2 Finset.inter_subset_right⟩
    · intro p hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      rw [Finset.mem_powerset] at h1 h2
      refine Prod.ext (Finset.ext fun x ↦ ?_) (Finset.ext fun x ↦ ?_) <;>
        simp only [Finset.mem_inter, Finset.mem_union] <;>
        constructor
      · rintro ⟨hx | hx, hxA⟩
        exacts [hx, absurd (h2 hx) (Finset.disjoint_left.1 hAB hxA)]
      · exact fun hx ↦ ⟨Or.inl hx, h1 hx⟩
      · rintro ⟨hx | hx, hxB⟩
        exacts [absurd hxB (Finset.disjoint_left.1 hAB (h1 hx)), hx]
      · exact fun hx ↦ ⟨Or.inr hx, h2 hx⟩
    · intro S hS
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 (Finset.mem_powerset.1 hS)]
  have hAB': partitionFn A K h * partitionFn B K h =
      ∑ p ∈ A.powerset ×ˢ B.powerset, Real.exp (E A p.1 + E B p.2) := by
    rw [hZ, hZ, Finset.sum_mul_sum, Finset.sum_product]
    simp_rw [Real.exp_add]
  rw [sub_sub, ← Real.log_mul (partitionFn_pos A K h).ne' (partitionFn_pos B K h).ne', hΛ, hAB']
  refine abs_log_sum_exp_sub_log_sum_exp_le ⟨(∅, ∅), by simp⟩ fun p hp ↦ ?_
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
  rw [Finset.mem_powerset] at h1 h2
  have sA : ∀ x ∈ A, spin (p.1 ∪ p.2) x = spin p.1 x := by
    intro x hx
    have : x ∉ p.2 := fun hx' ↦ Finset.disjoint_left.1 hAB hx (h2 hx')
    simp [spin, this]
  have sB : ∀ x ∈ B, spin (p.1 ∪ p.2) x = spin p.2 x := by
    intro x hx
    have : x ∉ p.1 := fun hx' ↦ Finset.disjoint_left.1 hAB (h1 hx') hx
    simp [spin, this]
  have key : E (A ∪ B) (p.1 ∪ p.2) - (E A p.1 + E B p.2) =
      ∑ b ∈ bonds (A ∪ B) \ (bonds A ∪ bonds B),
        K b.2 * spin (p.1 ∪ p.2) b.1 * spin (p.1 ∪ p.2) (b.1 + unitVec b.2) := by
    simp only [hE]
    rw [← Finset.sum_sdiff hsub, Finset.sum_union hdisj, Finset.sum_union hAB]
    have bA : ∑ b ∈ bonds A,
          K b.2 * spin (p.1 ∪ p.2) b.1 * spin (p.1 ∪ p.2) (b.1 + unitVec b.2) =
        ∑ b ∈ bonds A, K b.2 * spin p.1 b.1 * spin p.1 (b.1 + unitVec b.2) :=
      Finset.sum_congr rfl fun b hb ↦ by
        rw [sA _ (mem_bonds_iff.1 hb).1, sA _ (mem_bonds_iff.1 hb).2]
    have bB : ∑ b ∈ bonds B,
          K b.2 * spin (p.1 ∪ p.2) b.1 * spin (p.1 ∪ p.2) (b.1 + unitVec b.2) =
        ∑ b ∈ bonds B, K b.2 * spin p.2 b.1 * spin p.2 (b.1 + unitVec b.2) :=
      Finset.sum_congr rfl fun b hb ↦ by
        rw [sB _ (mem_bonds_iff.1 hb).1, sB _ (mem_bonds_iff.1 hb).2]
    rw [bA, bB, Finset.sum_congr rfl sA, Finset.sum_congr rfl sB]
    ring
  have hspin : ∀ x, |spin (p.1 ∪ p.2) x| = 1 := fun x ↦ by
    unfold spin
    split_ifs <;> simp
  rw [key]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ ↦ ?_))
  rw [abs_mul, abs_mul, hspin, hspin, mul_one, mul_one]

/-- Membership in the box `update L d k`: the `d`-th coordinate lies in `[0, k)`, every other
coordinate `i` in `[0, L i)`. -/
theorem mem_box_update_iff {L : Fin 3 → ℕ} {d : Fin 3} {k : ℕ} {x : Site} :
    x ∈ box (Function.update L d k) ↔
      (0 ≤ x d ∧ x d < k) ∧ ∀ i ≠ d, 0 ≤ x i ∧ x i < L i := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Ico]
  constructor
  · intro hx
    exact ⟨by simpa using hx d, fun i hi ↦ by simpa [hi] using hx i⟩
  · rintro ⟨h1, h2⟩ i
    by_cases hi : i = d
    · subst hi
      simpa using h1
    · simpa [hi] using h2 i hi

/-- Approximate additivity of `log Z` under splitting a box in direction `d`. -/
theorem abs_log_partitionFn_box_update_add_le (K : Fin 3 → ℝ) (h : ℝ) (L : Fin 3 → ℕ)
    (d : Fin 3) (m n : ℕ) :
    |Real.log (partitionFn (box (Function.update L d (m + n))) K h) -
        Real.log (partitionFn (box (Function.update L d m)) K h) -
        Real.log (partitionFn (box (Function.update L d n)) K h)| ≤
      |K d| * ∏ i ∈ Finset.univ.erase d, (L i : ℝ) := by
  set a : Site := Pi.single d (m : ℤ)
  set Λ := box (Function.update L d (m + n)) with hΛdef
  set A := box (Function.update L d m) with hAdef
  set B := (box (Function.update L d n)).map (Equiv.addRight a).toEmbedding with hBdef
  have hA : ∀ x, x ∈ A ↔ x ∈ Λ ∧ x d < m := by
    intro x
    rw [hAdef, hΛdef, mem_box_update_iff, mem_box_update_iff]
    push_cast
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨⟨h1, by omega⟩, h3⟩, h2⟩
    · rintro ⟨⟨⟨h1, -⟩, h3⟩, h2⟩
      exact ⟨⟨h1, h2⟩, h3⟩
  have hB : ∀ x, x ∈ B ↔ x ∈ Λ ∧ (m : ℤ) ≤ x d := by
    intro x
    rw [hBdef, hΛdef, Finset.mem_map_equiv, mem_box_update_iff, mem_box_update_iff]
    have h0 : ∀ i ≠ d, a i = 0 := fun i hi ↦ Pi.single_eq_of_ne hi _
    have hd : a d = m := Pi.single_eq_same _ _
    simp only [Equiv.addRight_symm, Equiv.coe_addRight, Pi.add_apply, Pi.neg_apply, hd]
    push_cast
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨⟨by omega, by omega⟩, fun i hi ↦ ?_⟩, by omega⟩
      simpa [h0 i hi] using h3 i hi
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      refine ⟨⟨by omega, by omega⟩, fun i hi ↦ ?_⟩
      simpa [h0 i hi] using h3 i hi
  have hΛ : Λ = A ∪ B := by
    ext x
    rw [Finset.mem_union, hA, hB]
    constructor
    · intro hx
      by_cases hxd : x d < m
      exacts [Or.inl ⟨hx, hxd⟩, Or.inr ⟨hx, by omega⟩]
    · rintro (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx
  have hdisj : Disjoint A B := Finset.disjoint_left.2 fun x hxA hxB ↦ by
    have := ((hA x).1 hxA).2
    have := ((hB x).1 hxB).2
    omega
  have hcut : ∀ b ∈ bonds Λ \ (bonds A ∪ bonds B),
      b.1 ∈ Λ ∧ b.2 = d ∧ b.1 d + 1 = m := by
    rintro ⟨x, i⟩ hb
    simp only [Finset.mem_sdiff, Finset.mem_union, mem_bonds_iff, hA, hB] at hb
    obtain ⟨⟨h1, h2⟩, h3⟩ := hb
    simp only [h1, h2, true_and] at h3
    refine ⟨h1, ?_⟩
    by_cases hi : i = d
    · subst hi
      have hu : (x + unitVec i) i = x i + 1 := by simp [unitVec]
      rw [hu] at h3
      exact ⟨rfl, show x i + 1 = (m : ℤ) by omega⟩
    · have hu : (x + unitVec i) d = x d := by simp [unitVec, Ne.symm hi]
      rw [hu] at h3
      omega
  have hcard : (bonds Λ \ (bonds A ∪ bonds B)).card ≤ ∏ i ∈ Finset.univ.erase d, L i := by
    calc (bonds Λ \ (bonds A ∪ bonds B)).card ≤ (box (Function.update L d 1)).card := by
          refine Finset.card_le_card_of_injOn (fun b ↦ Function.update b.1 d 0) ?_ ?_
          · intro b hb
            obtain ⟨hx, -, -⟩ := hcut b hb
            rw [hΛdef, mem_box_update_iff] at hx
            refine Finset.mem_coe.2 (mem_box_update_iff.2 ⟨by simp, fun i hi ↦ ?_⟩)
            simpa only [Function.update_of_ne hi] using hx.2 i hi
          · intro b hb b' hb' hbb
            obtain ⟨-, hb2, hb1⟩ := hcut b hb
            obtain ⟨-, hb2', hb1'⟩ := hcut b' hb'
            refine Prod.ext (funext fun i ↦ ?_) (hb2.trans hb2'.symm)
            by_cases hi : i = d
            · subst hi
              omega
            · simpa [Function.update_of_ne hi] using congr_fun hbb i
      _ = ∏ i ∈ Finset.univ.erase d, L i := by
          simp [box, Fintype.card_piFinset, Finset.prod_update_of_mem,
            Finset.sdiff_singleton_eq_erase]
  have hsum : ∑ b ∈ bonds Λ \ (bonds A ∪ bonds B), |K b.2| =
      ∑ b ∈ bonds Λ \ (bonds A ∪ bonds B), |K d| :=
    Finset.sum_congr rfl fun b hb ↦ by rw [(hcut b hb).2.1]
  rw [hΛ, ← partitionFn_map_addRight (box (Function.update L d n)) a K h]
  refine (abs_log_partitionFn_union_sub_le hdisj K h).trans ?_
  rw [← hΛ, hsum, Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (abs_nonneg _)

end Ising3D
