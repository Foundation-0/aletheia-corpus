module
public import AbcConjecture.Foundations.WittJets.Definitions.ExactModules
public import AbcConjecture.Foundations.JetTheory.SubspacePoints.GeneralLinear

@[expose] public section
open Filter
open scoped BigOperators
noncomputable section
namespace AbcFoundations.WittJets.Smith
open JetTheory
variable {p m d : ℕ}

theorem reflTransGen_covBy {L : Type} [PartialOrder L] {a b : L} (fin : (Set.Icc a b).Finite) (le : a ≤ b) :
    Relation.ReflTransGen (· ⋖ ·) a b := by
  classical
  have := fin.fintype
  have := Fintype.toLocallyFiniteOrder (α := Set.Icc a b)
  have chain := le_iff_reflTransGen_covBy.1 (show (⟨a, le_rfl, le⟩ : Set.Icc a b) ≤ ⟨b, le, le_rfl⟩ from le)
  exact chain.lift Subtype.val fun _ _ h =>
    h.image (OrderEmbedding.subtype _) (Subtype.range_coe.symm ▸ Set.ordConnected_Icc)

def gen (g : FinitaryGLZModPow p m) (j : Fin d → ℕ) (l : Fin d) : AA p m := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j l) • fr g l

theorem gen_mem (g : FinitaryGLZModPow p m) (j : Fin d → ℕ) (l : Fin d) : gen g j l ∈ diag g j :=
  Submodule.mem_iSup_of_mem l (Submodule.mem_span_singleton_self _)

theorem diag_le {g : FinitaryGLZModPow p m} {j : Fin d → ℕ} {N : Sm p m} : diag g j ≤ N ↔ ∀ l, gen g j l ∈ N :=
  iSup_le_iff.trans (forall_congr' fun _ => Submodule.span_singleton_le_iff_mem _ _)

theorem pow_succ_eq_zero : (p : ZMod (p ^ (m + 1))) ^ (m + 1) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

theorem exists_shear (l₀ : Fin d) (c : Fin d → ZMod (p ^ (m + 1))) (h₀ : c l₀ = 0) :
    ∃ h : FinitaryGLZModPow p m, FinitaryGLRing.MemFiniteLevel h d ∧ ∀ l : Fin d, fr h l = eA l - c l • eA l₀ := by
  let ψ : Module.Dual (ZMod (p ^ (m + 1))) (AA p m) := -∑ l : Fin d, c l • Finsupp.lapply (l : ℕ)
  have near : ∀ l : Fin d, ψ (eA l) = -c l := fun l => by
    simp [ψ, Finsupp.single_apply, Fin.val_inj]
  have far : ∀ l, d ≤ l → ψ (eA l) = 0 := fun l hl => by
    have ne : ∀ k : Fin d, l ≠ k := fun k => (k.2.trans_le hl).ne'
    simp [ψ, ne]
  have unit : IsUnit (1 + ψ (eA l₀)) := by simp [near, h₀]
  refine ⟨SubspacePoints.dil ψ (eA l₀) unit (eventually_atTop.2 ⟨d, far⟩),
    SubspacePoints.in_dil _ _ far (SubspacePoints.single_mem_coordinateSpan (Finset.mem_range.2 l₀.2)), fun l => ?_⟩
  rw [fr, SubspacePoints.dil_apply, near, neg_smul, sub_eq_add_neg]

theorem exists_frame_gen (g : FinitaryGLZModPow p m) {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) (l₀ : Fin d)
    (χ : Fin d → ZMod (p ^ (m + 1))) (h₀ : χ l₀ = 0) (hχ : ∀ l, χ l = 0 ∨ j l₀ ≤ j l) :
    ∃ h : FinitaryGLZModPow p m, FinitaryGLRing.MemFiniteLevel h d ∧ ∀ l, gen (g * h) j l = gen g j l - χ l • gen g j l₀ := by
  obtain ⟨h, hin, hfr⟩ := exists_shear l₀ (fun l => χ l * (p : ZMod (p ^ (m + 1))) ^ (j l - j l₀)) (by simp [h₀])
  have moved : ∀ l : Fin d, fr (g * h) l = fr g l - (χ l * (p : ZMod (p ^ (m + 1))) ^ (j l - j l₀)) • fr g l₀ :=
    fun l => by rw [show fr (g * h) l = g.1 (fr h l) from rfl, hfr, map_sub, map_smul]
  refine ⟨h, hin, fun l => ?_⟩
  rw [gen, moved, smul_sub, gen, gen, smul_smul, smul_smul]
  rcases hχ l with zero | le
  · simp [zero]
  · have := hj l
    rw [mul_left_comm, ← pow_add, show m + 1 - j l + (j l - j l₀) = m + 1 - j l₀ by omega]

variable [Fact p.Prime]

theorem isUnit_or_dvd (c : ZMod (p ^ (m + 1))) : IsUnit c ∨ (p : ZMod (p ^ (m + 1))) ∣ c := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective c
  by_cases h : p ∣ n
  · exact .inr (Nat.cast_dvd_cast h)
  · exact .inl ((ZMod.isUnit_iff_coprime _ _).2
      (((Fact.out : p.Prime).coprime_iff_not_dvd.2 h).symm.pow_right _))

section Cover
variable {N₁ N : Sm p m} {v : AA p m}
omit [Fact p.Prime]

theorem exists_sub_mem (cov : N₁ ⋖ N) (hv : v ∈ N) (hv₁ : v ∉ N₁) {x : AA p m} (hx : x ∈ N) :
    ∃ c : ZMod (p ^ (m + 1)), x - c • v ∈ N₁ := by
  have lt : N₁ < N₁ ⊔ .span _ {v} := left_lt_sup.2 fun h => hv₁ (h (Submodule.mem_span_singleton_self v))
  have eq := (cov.eq_or_eq lt.le (sup_le cov.le ((Submodule.span_singleton_le_iff_mem _ _).2 hv))).resolve_left lt.ne'
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (eq.ge hx)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  exact ⟨c, by simpa using hy⟩

theorem p_smul_mem (cov : N₁ ⋖ N) (hv : v ∈ N) : (p : ZMod (p ^ (m + 1))) • v ∈ N₁ := by
  by_contra hp
  obtain ⟨c, hc⟩ := exists_sub_mem cov (N.smul_mem _ hv) hp hv
  have nil : IsNilpotent (c * (p : ZMod (p ^ (m + 1)))) :=
    ⟨m + 1, by rw [mul_pow, pow_succ_eq_zero, mul_zero]⟩
  rw [smul_smul, ← one_smul (ZMod (p ^ (m + 1))) v, smul_smul, mul_one, ← sub_smul,
    N₁.smul_mem_iff_of_isUnit nil.isUnit_one_sub] at hc
  exact hp (N₁.smul_mem _ hc)
end Cover

theorem eq_diag_update {g : FinitaryGLZModPow p m} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) {N₁ : Sm p m} (cov : N₁ ⋖ diag g j)
    {l₀ : Fin d} (h₀ : gen g j l₀ ∉ N₁) (h : ∀ l, l ≠ l₀ → gen g j l ∈ N₁) :
    0 < j l₀ ∧ N₁ = diag g (Function.update j l₀ (j l₀ - 1)) := by
  have pos : 0 < j l₀ := Nat.pos_of_ne_zero fun e => h₀ (by simp [gen, e, pow_succ_eq_zero])
  set j' := Function.update j l₀ (j l₀ - 1)
  have same : ∀ l, l ≠ l₀ → gen g j' l = gen g j l := fun l hl => by simp [gen, j', hl]
  have lower : gen g j' l₀ = (p : ZMod (p ^ (m + 1))) • gen g j l₀ := by
    have := hj l₀
    rw [gen, gen, smul_smul, ← pow_succ', show j' l₀ = j l₀ - 1 by simp [j'],
      show m + 1 - (j l₀ - 1) = m + 1 - j l₀ + 1 by omega]
  have le : diag g j' ≤ N₁ := diag_le.2 fun l => by
    rcases eq_or_ne l l₀ with rfl | hl
    · exact lower ▸ p_smul_mem cov (gen_mem g j l)
    · exact (same l hl).symm ▸ h l hl
  have span : diag g j ≤ diag g j' ⊔ .span _ {gen g j l₀} := diag_le.2 fun l => by
    rcases eq_or_ne l l₀ with rfl | hl
    · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    · exact Submodule.mem_sup_left (same l hl ▸ gen_mem g j' l)
  refine ⟨pos, le_antisymm (fun x hx => ?_) le⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (span (cov.le hx))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rcases isUnit_or_dvd c with unit | ⟨c, rfl⟩
  · exact absurd ((N₁.smul_mem_iff_of_isUnit unit).1 ((N₁.add_mem_iff_right (le hy)).1 hx)) h₀
  · rw [mul_comm, mul_smul, ← lower]
    exact add_mem hy (Submodule.smul_mem _ _ (gen_mem g j' l₀))

theorem cover_frame {g : FinitaryGLZModPow p m} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) {N₁ : Sm p m} (cov : N₁ ⋖ diag g j) :
    ∃ (h : FinitaryGLZModPow p m) (l₀ : Fin d), FinitaryGLRing.MemFiniteLevel h d ∧ 0 < j l₀ ∧ diag g j = diag (g * h) j ∧
      N₁ = diag (g * h) (Function.update j l₀ (j l₀ - 1)) := by
  classical
  have some : (Finset.univ.filter fun l => gen g j l ∉ N₁).Nonempty := by
    obtain ⟨l, hl⟩ := not_forall.1 (mt diag_le.2 cov.lt.not_ge)
    exact ⟨l, by simpa using hl⟩
  obtain ⟨l₀, h₀, least⟩ := Finset.exists_min_image _ j some
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₀ least
  have choice : ∀ l, ∃ c : ZMod (p ^ (m + 1)), (l = l₀ → c = 0) ∧ (c = 0 ∨ j l₀ ≤ j l) ∧
      (l ≠ l₀ → gen g j l - c • gen g j l₀ ∈ N₁) := fun l => by
    by_cases hl : l = l₀ ∨ gen g j l ∈ N₁
    · exact ⟨0, fun _ => rfl, .inl rfl, fun ne => by simpa using hl.resolve_left ne⟩
    · obtain ⟨c, hc⟩ := exists_sub_mem cov (gen_mem g j l₀) h₀ (gen_mem g j l)
      exact ⟨c, fun e => (hl (.inl e)).elim, .inr (least l fun e => hl (.inr e)), fun _ => hc⟩
  choose χ χ₀ χle χmem using choice
  obtain ⟨h, hin, hgen⟩ := exists_frame_gen g hj l₀ χ (χ₀ l₀ rfl) χle
  have fixed : gen (g * h) j l₀ = gen g j l₀ := by simp [hgen, χ₀ l₀ rfl]
  have same : diag g j = diag (g * h) j := le_antisymm
    (diag_le.2 fun l => by
      rw [← sub_add_cancel (gen g j l) (χ l • gen g j l₀), ← hgen, ← fixed]
      exact add_mem (gen_mem _ j l) (Submodule.smul_mem _ _ (gen_mem _ j l₀)))
    (diag_le.2 fun l => hgen l ▸ sub_mem (gen_mem g j l) (Submodule.smul_mem _ _ (gen_mem g j l₀)))
  obtain ⟨pos, eq⟩ := eq_diag_update hj (same ▸ cov) (fixed ▸ h₀) fun l hl => hgen l ▸ χmem l hl
  exact ⟨h, l₀, hin, pos, same, eq⟩

end AbcFoundations.WittJets.Smith
