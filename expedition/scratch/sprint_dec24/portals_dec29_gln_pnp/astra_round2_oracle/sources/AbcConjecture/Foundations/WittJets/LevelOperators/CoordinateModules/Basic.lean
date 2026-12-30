module

public import AbcConjecture.Foundations.WittJets.Definitions.ExactModules

@[expose] public section

open Filter
noncomputable section
namespace AbcFoundations.WittJets.CoordinateModules
open AbcFoundations.JetTheory
variable {p m : ℕ}

abbrev co (p m : ℕ) (s : Set ℕ) : Sm p m := Finsupp.supported _ _ s

theorem hyp_one (a : ℕ) : hyp (1 : FinitaryGLZModPow p m) a = co p m {a}ᶜ := (Finsupp.supported_eq_span_single _ _).symm

theorem span_basis_eq_coordinate (a : ℕ) : Submodule.span _ {(eA a : AA p m)} = co p m {a} := by
  rw [co, Finsupp.supported_eq_span_single, Set.image_singleton]

theorem mem_hyp_one {a : ℕ} {v : AA p m} : v ∈ hyp (1 : FinitaryGLZModPow p m) a ↔ v a = 0 := by
  simp [hyp_one, Finsupp.mem_supported']

theorem fg_co (s : Finset ℕ) : (co p m s).FG := by
  rw [co, Finsupp.supported_eq_span_single]
  exact Submodule.fg_span (s.finite_toSet.image _)

theorem cof_co {s : Set ℕ} (hs : sᶜ.Finite) : Cof (co p m s) := by
  rw [Cof, ← Nat.cofinite_eq_atTop]
  exact hs.subset fun l hl hs => hl (Finsupp.single_mem_supported (ZMod (p ^ (m + 1))) 1 hs)

theorem isCompl_co (s : Set ℕ) : IsCompl (co p m s) (co p m sᶜ) :=
  ⟨Finsupp.disjoint_supported_supported disjoint_compl_right, by
    rw [codisjoint_iff, ← Finsupp.supported_union, Set.union_compl_self, Finsupp.supported_univ]⟩

theorem isCompl_line {a : ℕ} {v : AA p m} (h : v a = 1) : IsCompl (Submodule.span _ {v}) (hyp (1 : FinitaryGLZModPow p m) a) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro w hw hw'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have hc : c = 0 := by simpa [h] using mem_hyp_one.1 hw'
    rw [hc, zero_smul]
  · rw [codisjoint_iff, eq_top_iff]
    intro w _
    rw [← add_sub_cancel (w a • v) w]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
      (mem_hyp_one.2 (by simp [h]))

theorem cof_hyp_one (a : ℕ) : Cof (hyp (1 : FinitaryGLZModPow p m) a) := hyp_one (p := p) (m := m) a ▸ cof_co (by simp)

def ind (k : ℕ →₀ ℤ) (c : ℤ) : ℕ →₀ ℤ := k.mapRange (fun z => if z = c ∧ z ≠ 0 then 1 else 0) (by simp)

theorem ind_zero (k : ℕ →₀ ℤ) : ind k 0 = 0 := by
  ext l
  simp [ind]

theorem ind_apply (k : ℕ →₀ ℤ) {c : ℤ} (hc : c ≠ 0) (l : ℕ) : ind k c l = if k l = c then 1 else 0 := by
  rw [ind, Finsupp.mapRange_apply]
  exact if_congr ⟨And.left, fun h => ⟨h, h ▸ hc⟩⟩ rfl rfl

theorem sum_ind (k : ℕ →₀ ℤ) {s : Finset ℤ} (hs : k.frange ⊆ s) : ∑ c ∈ s, c • ind k c = k := by
  ext l
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single (k l)]
  · by_cases h : k l = 0 <;> simp [ind, h]
  · intro c _ hc
    simp [ind, hc.symm]
  · intro hl
    have h : k l = 0 := by_contra fun h => hl (hs (Finsupp.mem_frange.2 ⟨h, l, rfl⟩))
    simp [h]

theorem co_ne (k : ℕ →₀ ℤ) (c : ℤ) : co p m {l | k l = c}ᶜ = ⨆ c' : {c' // c' ≠ c}, co p m {l | k l = c'} := by
  rw [← Finsupp.supported_iUnion]
  congr 1
  ext l
  simp

theorem split_of_homog {k : ℕ →₀ ℤ} {N : Sm p m} (e : N = ⨆ c, N ⊓ co p m {l | k l = c}) (c : ℤ) :
    N = N ⊓ co p m {l | k l = c} ⊔ N ⊓ co p m {l | k l = c}ᶜ := by
  refine le_antisymm (e.le.trans (iSup_le fun c' => ?_)) (sup_le inf_le_left inf_le_left)
  rcases eq_or_ne c' c with rfl | ne
  · exact le_sup_left
  · exact le_sup_of_le_right (inf_le_inf_left _ (Finsupp.supported_mono fun l (hl : k l = c') => hl.trans_ne ne))

end AbcFoundations.WittJets.CoordinateModules
