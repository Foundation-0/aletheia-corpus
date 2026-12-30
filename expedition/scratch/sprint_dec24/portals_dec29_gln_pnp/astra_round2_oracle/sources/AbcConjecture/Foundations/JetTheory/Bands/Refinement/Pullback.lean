module

public import AbcConjecture.Foundations.JetTheory.Bands.Refinement.LevelSetCuts

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Refine
open HCone HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {I : Type} [Fintype I]

theorem mem_dsum_iff_forall_mem_el {J : Type} [Fintype J] {A : J → M.Sub Unit} {s : J → M.W} :
    s ∈ (directSumSub A).1 ↔ ∀ j, s j ∈ el (A j) := mem_directSumSub A s
theorem mem_elements_map_coord {n : ℕ} (j : Fin n) {S : M.Sub (Fin n)} {y : M.W} :
    y ∈ el (S.map (coord K n j)) ↔ ∃ s ∈ S.1, s j = y := by
  have e : ∀ s : Fin n → M.W, act M.W (coord K n j) s = fun _ => s j := fun s =>
    AbcFoundations.act_pick (fun _ => j) (coord K n j) (fun _ => ite_eq_left rfl)
      (fun _ _ h => ite_eq_right fun e => h (Fin.ext e)) s
  simp only [mem_elements₂, PP.Sub.mem_map, e]
  exact exists_congr fun s => and_congr_right fun _ => ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩

theorem stable_jet (X : Subbundle₂ M) {u : M.toPP.defEnd} (hu : u * u = u) (hX : ∀ e, (X.b e).Stable u.1)
    (γ : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : (X.jet γ q).Stable u.1 := by
  refine (PP.Sub.split_iff_stable hu _).1 (le_antisymm (iSup_le fun e => ?_) (sup_le inf_le_left inf_le_left))
  have st : (((X.b e).comap (formMat γ e)).map (trunc K q e)).Stable u.1 := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, PP.Sub.mem_comap.2 (PP.act_end u.1 _ s ▸ hX e _ hs), PP.act_end u.1 _ s⟩
  have le : ((X.b e).comap (formMat γ e)).map (trunc K q e) ≤ X.jet γ q :=
    le_iSup (fun e => ((X.b e).comap (formMat γ e)).map (trunc K q e)) e
  exact ((PP.Sub.split_iff_stable hu _).2 st).le.trans (sup_le_sup (inf_le_inf_right _ le) (inf_le_inf_right _ le))

theorem pull_coef (X : Subbundle₂ M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) {r ρ n m : ℕ} (hρ : ρ < r)
    (hm : r * m + ρ < n + r) {s : Fin n → M.W} (hs : s ∈ (Fam.pull r (X.jet γ) n).1) (ix : Fin m → Fin n)
    (hix : ∀ b, (ix b : ℕ) = r * b + ρ) : (fun b => s (ix b)) ∈ (X.jet γ m).1 := by
  have hr : 0 < r := by omega
  have hL : m ≤ (n + r - 1 - ρ) / r := (Nat.le_div_iff_mul_le hr).2 (by rw [mul_comm]; omega)
  have lt : ∀ b : Fin ((n + r - 1 - ρ) / r), r * b + ρ < n := fun b => by
    have := (Nat.le_div_iff_mul_le hr).1 (Nat.succ_le_of_lt b.2)
    rw [Nat.succ_mul, mul_comm] at this
    omega
  have h₁ := PP.Sub.mem_comap.1 ((iInf_le (fun ρ : Fin r => (X.jet γ _).comap (pick K r ρ n)) ⟨ρ, hρ⟩ :) hs)
  rw [AbcFoundations.act_pick (fun b => (⟨_, lt b⟩ : Fin n)) (pick K r ρ n) (fun _ => ite_eq_left rfl)
    fun _ _ h => ite_eq_right fun e => h (Fin.ext e)] at h₁
  rw [← X.jet_trunc hγ hL]
  refine ⟨_, h₁, ?_⟩
  rw [AbcFoundations.act_pick (Fin.castLE hL) (trunc K _ _) (fun _ => ite_eq_left rfl)
    fun _ _ h => ite_eq_right fun e => h (Fin.ext e.symm)]
  exact funext fun b => congrArg s (Fin.ext (hix b).symm)

theorem lex_le {r a u x w : ℤ} (hu : 0 ≤ u) (hu' : u ≤ r) (hw : 0 ≤ w) (hw' : w < r) :
    r * a + u ≤ r * x + w ↔ a < x ∨ a = x ∧ u ≤ w := by
  rcases lt_trichotomy a x with h | rfl | h
  · exact iff_of_true (by nlinarith) (.inl h)
  · simp
  · exact iff_of_false (by nlinarith) (by omega)

namespace Tiles
variable {F : Tiles M I} {x : I → ℤ}
theorem Rep.mem_cell {c : HarderNarasimhan.Cells M} {f : I → ℤ} (hc : F.Rep c f) (X : Subbundle₂ M) (γ : Matrix (Fin 2) (Fin 2) K)
    (j : Fin (2 * c.R + 1)) {y : M.W} : y ∈ el (X.cell γ c.z c.R j ⊓ c.z'.step (j - c.R)) ↔
      ∃ s ∈ (X.jet γ (2 * c.R + 1)).1, (∀ i : Fin (2 * c.R + 1),
        s i ∈ el (F.E {k | (c.R : ℤ) - (i : ℕ) + (if (i : ℕ) < j then 1 else 0) ≤ f k})) ∧
        F.p {k | f k = c.R - (j : ℕ)} (s j) = y := by
  have e₁ : ∀ i : Fin (2 * c.R + 1), c.z.step (c.R - i + if (i : ℕ) < j then 1 else 0) =
      F.E {k | (c.R : ℤ) - (i : ℕ) + (if (i : ℕ) < j then 1 else 0) ≤ f k} := fun i => by
    rw [← hc.step]; congr 1; split_ifs <;> simp
  have e₂ : c.z.step (c.R - j + 1) = F.E {k | (c.R : ℤ) - (j : ℕ) + 1 ≤ f k} := by rw [← hc.step]; simp
  have e₃ : c.z'.step (j - c.R) = F.E {k | f k ≤ (c.R : ℤ) - (j : ℕ)} := by rw [← hc.step']; simp
  simp only [Subbundle₂.cell, e₁, e₂, e₃, mem_elements_inf, mem_elements_sup, mem_elements_map_coord]
  constructor
  · rintro ⟨⟨_, ⟨s, ⟨hs, hs'⟩, rfl⟩, v, hv, e⟩, hy⟩
    have hj := mem_dsum_iff_forall_mem_el.1 hs' j
    rw [ite_eq_right (lt_irrefl _)] at hj
    refine ⟨s, hs, mem_dsum_iff_forall_mem_el.1 hs', ?_⟩
    rw [← F.mem_E.1 hy, ← e, map_add, p_eq_zero hv (B := {k | f k ≤ c.R - (j : ℕ)}) (by tiles), add_zero]
    exact p_congr hj (by tiles)
  · rintro ⟨s, hs, hs', rfl⟩
    have hj := hs' j
    rw [ite_eq_right (lt_irrefl _)] at hj
    refine ⟨⟨s j, ⟨s, ⟨hs, mem_dsum_iff_forall_mem_el.2 hs'⟩, rfl⟩, -F.p (Set.univ ∩ {k | f k = c.R - (j : ℕ)}ᶜ) (s j),
      Submodule.neg_mem _ (p_mem_of hj (by tiles)), ?_⟩, p_mem_of hj (by tiles)⟩
    have := F.p_add_compl Set.univ {k | f k = c.R - (j : ℕ)} (s j)
    rw [Set.univ_inter, p_univ] at this
    exact add_neg_eq_iff_eq_add.2 this.symm

variable (F x) in
def ungradedFiber (R : ℕ) (J : M.Sub (Fin (2 * R + 1))) : M.Sub Unit :=
  (((J ⊓ directSumSub fun i : Fin (2 * R + 1) => F.E {k | (R : ℤ) - (i : ℕ) ≤ x k}) ⊔
    directSumSub fun i : Fin (2 * R + 1) => F.E {k | (R : ℤ) - (i : ℕ) < x k}) ⊓
    directSumSub fun i : Fin (2 * R + 1) => F.E {k | x k ≤ (R : ℤ) - (i : ℕ)}).map fun _ _ => 1
theorem mem_el_ufib_iff {R : ℕ} {J : M.Sub (Fin (2 * R + 1))} {y : M.W} : y ∈ el (F.ungradedFiber x R J) ↔
    ∃ s ∈ J.1, (∀ i : Fin (2 * R + 1), s i ∈ el (F.E {k | (R : ℤ) - (i : ℕ) ≤ x k})) ∧
      ∑ i : Fin (2 * R + 1), F.p {k | x k = R - (i : ℕ)} (s i) = y := by
  constructor
  · rintro ⟨t, ⟨ht, ht'⟩, e⟩
    obtain ⟨s, ⟨hs, hs'⟩, v, hv, rfl⟩ := PP.Sub.mem_sup.1 ht
    refine ⟨s, hs, mem_dsum_iff_forall_mem_el.1 hs', Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (congrFun e ())⟩
    rw [one_smul, ← F.mem_E.1 (mem_dsum_iff_forall_mem_el.1 ht' i), Pi.add_apply, map_add,
      p_eq_zero (mem_dsum_iff_forall_mem_el.1 hv i) (B := {k | x k ≤ R - (i : ℕ)}) (by tiles), add_zero]
    exact p_congr (mem_dsum_iff_forall_mem_el.1 hs' i) (by tiles)
  · rintro ⟨s, hs, hs', rfl⟩
    refine ⟨fun i => F.p {k | x k = R - (i : ℕ)} (s i), ⟨PP.Sub.mem_sup.2 ⟨s, ⟨hs, mem_dsum_iff_forall_mem_el.2 hs'⟩,
      fun i => -F.p (Set.univ ∩ {k | x k = R - (i : ℕ)}ᶜ) (s i), mem_dsum_iff_forall_mem_el.2 fun i =>
        Submodule.neg_mem _ (p_mem_of (hs' i) (by tiles)), funext fun i => ?_⟩,
      mem_dsum_iff_forall_mem_el.2 fun i => p_mem_of (hs' i) (by tiles)⟩, funext fun _ => ?_⟩
    swap
    · exact (act_apply _ _ _).trans (Finset.sum_congr rfl fun _ _ => one_smul _ _)
    have := F.p_add_compl Set.univ {k | x k = R - (i : ℕ)} (s i)
    rw [Set.univ_inter, p_univ] at this
    exact add_neg_eq_iff_eq_add.2 this.symm
theorem kept_ufib_of_stable {R : ℕ} {J : M.Sub (Fin (2 * R + 1))} {h : I → ℤ} (hJ : ∀ m, J.Stable (F.p {k | h k = m})) :
    F.Kept h (F.ungradedFiber x R J) := by
  intro m _ hw
  obtain ⟨s, hs, hs', rfl⟩ := mem_el_ufib_iff.1 hw
  refine mem_el_ufib_iff.2 ⟨_, hJ m s hs, fun i => p_mem_of (hs' i) fun _ hk _ => hk, ?_⟩
  simp only [map_sum, p_p, Set.inter_comm]

theorem val_ufib_le_rank {R : ℕ} (hx : ∀ k, |x k| ≤ R) (X : Subbundle₂ M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) :
    val (F.ungradedFiber x R (X.jet γ _)) ≤ X.rk := by
  obtain ⟨c, rfl, hc⟩ := F.exists_rep hx
  rw [← Subbundle₂.length_subbundleGradedFiber hγ X c, ← F.val_gr (-x)]
  refine ValLat.val_mono (gr_le fun n _ hz hz' => ?_)
  obtain ⟨s, hs, hs', rfl⟩ := mem_el_ufib_iff.1 hz
  have comp : ∀ i : Fin (2 * c.R + 1), F.p {k | x k = c.R - (i : ℕ)}
      (∑ i : Fin (2 * c.R + 1), F.p {k | x k = c.R - (i : ℕ)} (s i)) = F.p {k | x k = c.R - (i : ℕ)} (s i) := by
    intro i
    rw [map_sum, Finset.sum_eq_single i (fun l _ hl => p_eq_zero (F.p_mem _ _) ?_) (by simp), p_p, Set.inter_self]
    have := Fin.val_ne_of_ne hl
    tiles
  by_cases hn : |n| ≤ c.R
  · have hn' := abs_le.1 hn
    let j : Fin (2 * c.R + 1) := ⟨(n + c.R).toNat, by omega⟩
    have hj : ((j : ℕ) : ℤ) = n + c.R := Int.toNat_of_nonneg (by omega)
    refine elements_mono₂ (le_iSup _ j) ((hc.mem_cell X γ j).2 ⟨s, hs, fun i => ?_, ?_⟩)
    · split_ifs with hi
      · exact mem_E_of_p_eq_zero (hs' i) ((comp i).symm.trans (p_eq_zero hz' (by tiles))) (by tiles)
      · simpa using hs' i
    · exact (comp j).symm.trans (p_congr hz' (by tiles))
  · rw [p_eq_zero hz' (B := {k | (-x) k = n}) fun k _ hk => hn (by rw [← show -x k = n from hk, abs_neg]; exact hx k)]
    exact Submodule.zero_mem _

theorem gradedFiber_pullback {R : ℕ} (hx : ∀ k, |x k| ≤ R) (X : Subbundle₂ M) (Λ : Lev K) (s₀ : OnePoint K) {w : I → ℤ}
    (hw : ∀ k, 0 ≤ w k ∧ w k < Λ.q) {c : HarderNarasimhan.Cells M} (hc : F.Rep c fun k => Λ.q * x k + w k) :
    (X.pull Λ).subbundleGradedFiber (nodeMat s₀) c = F.gr (-x) (F.gr w (F.ungradedFiber x R (X.jet (nodeMat (Λ.up 1 s₀)) _))) := by
  have det : ∀ s : OnePoint K, (nodeMat s).det ≠ 0 := fun s => by rw [det_nodeMat]; exact one_ne_zero
  obtain ⟨r, hr⟩ : ∃ r, Λ.q = r + 1 := Nat.exists_eq_succ_of_ne_zero Λ.q_pos.ne'
  obtain ⟨d, hR, hd⟩ := F.exists_rep (f := fun k => Λ.q * x k + w k) (R := Λ.q * R + r) fun k => by
    have h₁ := abs_le.1 (hx k)
    have h₂ := hw k
    rw [hr] at h₂ ⊢
    push_cast at h₂ ⊢
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  rw [Subbundle₂.subbundleGradedFiber_congr (det s₀) _ d (det s₀) (one_smul K _).symm c 0 (by simpa using (hd.eq hc).1)
    (by simpa using (hd.eq hc).2)]
  refine ValLat.eq_of_le_of_val_le (iSup_le fun j => le_of_elements fun y hy => ?_) ?_
  swap
  · rw [val_gr, val_gr, FiniteLengthSystem.val_eq_length ((X.pull Λ).subbundleGradedFiber _ _), Subbundle₂.length_subbundleGradedFiber (det s₀), (X.pull_rank_degree Λ).1]
    exact val_ufib_le_rank hx X (det _)
  obtain ⟨s, hs, hs', rfl⟩ := (hd.mem_cell _ _ j).1 hy
  obtain ⟨b₀, ρ, hρ, hj⟩ : ∃ b₀ ρ : ℕ, ρ < Λ.q ∧ (j : ℕ) = Λ.q * b₀ + ρ :=
    ⟨j / Λ.q, j % Λ.q, Nat.mod_lt _ Λ.q_pos, (Nat.div_add_mod _ _).symm⟩
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = r - ρ := ⟨_, rfl⟩
  have lev : ∀ b : ℕ, (d.R : ℤ) - (Λ.q * b + ρ : ℕ) = Λ.q * (R - b) + u := fun b => by rw [hR, hu]; push_cast; ring
  have lex : ∀ (a v : ℤ) k, u ≤ v → v ≤ u + 1 → (Λ.q * a + v ≤ Λ.q * x k + w k ↔ a < x k ∨ a = x k ∧ v ≤ w k) :=
    fun a v k h h' => lex_le (by omega) (by omega) (hw k).1 (hw k).2
  have top : {k | Λ.q * x k + w k = d.R - (j : ℕ)} = {k | x k = R - b₀ ∧ w k = u} := Set.ext fun k => by
    have h₁ := lex (R - b₀) u k le_rfl (by omega)
    have h₂ := lex (R - b₀) (u + 1) k (by omega) le_rfl
    simp only [Set.mem_ofPred_eq, hj, lev]
    omega
  rw [top]
  by_cases hb : b₀ < 2 * R + 1
  swap
  · rw [p_eq_zero (F.mem_E.2 (F.p_univ _)) (B := {k | x k = R - b₀ ∧ w k = u}) fun k _ hk => by
      have := abs_le.1 (hx k)
      have := hk.1
      omega]
    exact Submodule.zero_mem _
  have lt : ∀ b : Fin (2 * R + 1), Λ.q * b + ρ < 2 * d.R + 1 := fun b => by
    have := Nat.mul_le_mul_left Λ.q (Nat.le_of_lt_succ b.2)
    rw [hR]; nlinarith
  let ix : Fin (2 * R + 1) → Fin (2 * d.R + 1) := fun b => ⟨_, lt b⟩
  have hf : ∀ b : Fin (2 * R + 1), s (ix b) ∈ el (F.E {k | (R : ℤ) - (b : ℕ) < x k ∨
      (R : ℤ) - (b : ℕ) = x k ∧ u + (if (b : ℕ) < b₀ then 1 else 0) ≤ w k}) := fun b => by
    refine elements_mono₂ (E_mono fun k hk => (lex _ _ k (by split_ifs <;> omega) (by split_ifs <;> omega)).1 ?_) (hs' (ix b))
    have e : (ix b : ℕ) < j ↔ (b : ℕ) < b₀ := by
      rw [hj, add_lt_add_iff_right]; exact Nat.mul_lt_mul_left Λ.q_pos
    simpa only [Set.mem_ofPred_eq, e, ix, lev, add_assoc] using hk
  rw [Subbundle₂.pull_jet] at hs
  have hJ := pull_coef X (det _) hρ (m := 2 * R + 1) (by rw [hR]; nlinarith) hs ix fun _ => rfl
  have h₁ := mem_gr (f := w) (n := u)
    ((mem_el_ufib_iff (x := x)).2 ⟨_, hJ, fun b => elements_mono₂ (E_mono (by intro; tiles)) (hf b), rfl⟩)
    (Submodule.sum_mem _ fun b _ => p_mem_of (hf b) (by split_ifs <;> tiles))
  have h₂ := mem_gr (f := -x) (n := -(R - b₀)) h₁ (by
    rw [map_sum]
    exact Submodule.sum_mem _ fun b _ => by rw [p_p]; exact p_mem_of (hf b) (by split_ifs <;> tiles))
  rw [map_sum, map_sum, Finset.sum_eq_single ⟨b₀, hb⟩ (fun b _ hb' => ?_) (by simp), p_p, p_p] at h₂
  · rw [show j = ix ⟨b₀, hb⟩ from Fin.ext hj]
    rwa [p_congr (F.mem_E.2 (F.p_univ _)) (B := _ ∩ _ ∩ _) (B' := {k | x k = R - b₀ ∧ w k = u})] at h₂
    tiles
  · have : (b : ℕ) ≠ b₀ := fun e => hb' (Fin.ext e)
    rw [p_p, p_p]
    exact p_eq_zero (hf b) (by tiles)
end Tiles
end AbcFoundations.JetTheory.Refine
