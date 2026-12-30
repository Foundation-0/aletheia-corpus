import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.StatementNamedBounds

namespace AbcNumberFields.E.MachineQ.RulesAtPrimeProofs
open AbcFoundations
open AbcFoundations.WittJets (LatticeWord)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂)

theorem letter_admissible_mono {ι V : Type} {k k' : ℕ} (h : k ≤ k') : ∀ (a : AbcNumberFields.Letter ι V), a.IsBoundedAdmissibleLetter k → a.IsBoundedAdmissibleLetter k'
  | .t _ T θ, ha => by
    have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
    have ha' : T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (k : ℝ) := ha
    exact (⟨ha'.1, ha'.2.1, ha'.2.2.trans hk⟩ : T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (k' : ℝ))
  | .c ω γ, ha => by
    have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
    have ha' : (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (k : ℝ) := ha
    exact (⟨ha'.1, ha'.2.1, ha'.2.2.1, ha'.2.2.2.trans hk⟩ :
      (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (k' : ℝ))

theorem natLeSum : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.sum
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (natLeSum l x hx).trans (Nat.le_add_left _ _)

theorem one_le_wordSize {α : Type} : ∀ (x : LatticeWord α), 1 ≤ wordSize₂ x
  | .atom _ => le_rfl
  | .sup x y => by
    show 1 ≤ wordSize₂ x + wordSize₂ y
    have := one_le_wordSize x
    omega
  | .inf x y => by
    show 1 ≤ wordSize₂ x + wordSize₂ y
    have := one_le_wordSize x
    omega

theorem wordSize_le_sups_of_mem {α : Type} (x₀ : LatticeWord α) : ∀ (l : List (LatticeWord α)), ∀ x ∈ l, wordSize₂ x ≤ wordSize₂ (LatticeWord.sups x₀ l)
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    show wordSize₂ x ≤ wordSize₂ y + wordSize₂ (LatticeWord.sups x₀ l)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (wordSize_le_sups_of_mem x₀ l x hx).trans (Nat.le_add_left _ _)

theorem length_le_wordSize_sups {α : Type} (x₀ : LatticeWord α) : ∀ (l : List (LatticeWord α)), l.length ≤ wordSize₂ (LatticeWord.sups x₀ l)
  | [] => Nat.zero_le _
  | y :: l => by
    show l.length + 1 ≤ wordSize₂ y + wordSize₂ (LatticeWord.sups x₀ l)
    have h1 := length_le_wordSize_sups x₀ l
    have h2 := one_le_wordSize y
    omega

theorem rule_word_bounds : RuleWordBounds := by
  intro T hT k' hk r hr
  have hkR : (T.k : ℝ) ≤ k' := by exact_mod_cast hk
  obtain ⟨hS, hK, hg⟩ := hT.rule r hr
  have hKok : (r.K T.o).All (AbcNumberFields.Letter.IsBoundedAdmissibleLetter T.k) := LatticeWord.All.mono (fun a ha => ha.1) hK
  have hθ : r.T.Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (T.k : ℝ) := hS
  have hKok' : (LatticeWord.sups (LatticeWord.atom (AbcNumberFields.Letter.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ LatticeWord.atom (AbcNumberFields.Letter.t T.o {f.ϖ} (f.g + r.θ)))).All (AbcNumberFields.Letter.IsBoundedAdmissibleLetter T.k) := hKok
  have hKs := (LatticeWord.all_sups _ _ _).1 hKok'
  have hγ : (∀ l, r.ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ r.ω l) ∧ 0 ≤ r.γ ∧ r.γ ≤ (T.k : ℝ) := hKs.1
  have hsz : wordSize₂ (r.K T.o) ≤ T.k :=
    (natLeSum _ _ (List.mem_map.2 ⟨r, hr, rfl⟩)).trans hT.size
  have hsz' : wordSize₂ (LatticeWord.sups (LatticeWord.atom (AbcNumberFields.Letter.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ LatticeWord.atom (AbcNumberFields.Letter.t T.o {f.ϖ} (f.g + r.θ)))) ≤ T.k := hsz
  refine ⟨LatticeWord.All.mono (letter_admissible_mono hk) hS, LatticeWord.All.mono (letter_admissible_mono hk) hKok, hsz, hγ.2.2.1, hγ.2.2.2, ?_, ?_⟩
  · have h := length_le_wordSize_sups (LatticeWord.atom (AbcNumberFields.Letter.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ LatticeWord.atom (AbcNumberFields.Letter.t T.o {f.ϖ} (f.g + r.θ)))
    rw [List.length_map] at h
    exact h.trans hsz'
  · intro f hf
    have hmem : (f.P ⊓ LatticeWord.atom (AbcNumberFields.Letter.t T.o {f.ϖ} (f.g + r.θ))) ∈
        r.pl.map (fun f => f.P ⊓ LatticeWord.atom (AbcNumberFields.Letter.t T.o {f.ϖ} (f.g + r.θ))) :=
      List.mem_map.2 ⟨f, hf, rfl⟩
    have hw := hKs.2 _ hmem
    have hw' : f.P.All (AbcNumberFields.Letter.IsBoundedAdmissibleLetter T.k) ∧
        (LatticeWord.atom (AbcNumberFields.Letter.t T.o {f.ϖ} (f.g + r.θ)) : LatticeWord (AbcNumberFields.Letter T.ι T.V)).All (AbcNumberFields.Letter.IsBoundedAdmissibleLetter T.k) := hw
    have ht : ({f.ϖ} : Finset T.ι).Nonempty ∧ 0 ≤ f.g + r.θ ∧ f.g + r.θ ≤ (T.k : ℝ) := hw'.2
    have hg0 : 0 ≤ f.g := (hg f hf).2
    refine ⟨hg0, by linarith [ht.2.2, hθ.2.1], LatticeWord.All.mono (letter_admissible_mono hk) hw'.1, ?_, ?_⟩
    · have h1 := wordSize_le_sups_of_mem (LatticeWord.atom (AbcNumberFields.Letter.c r.ω r.γ)) _ _ hmem
      have h2 : wordSize₂ f.P ≤ wordSize₂ (f.P ⊓ LatticeWord.atom (AbcNumberFields.Letter.t T.o {f.ϖ} (f.g + r.θ))) :=
        Nat.le_add_right (wordSize₂ f.P) (wordSize₂ (LatticeWord.atom (AbcNumberFields.Letter.t T.o {f.ϖ} (f.g + r.θ))))
      exact h2.trans (h1.trans hsz')
    · exact (⟨Finset.singleton_nonempty _, hθ.2.1, hθ.2.2.trans hkR⟩ :
        ({f.ϖ} : Finset T.ι).Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (k' : ℝ))

end AbcNumberFields.E.MachineQ.RulesAtPrimeProofs
