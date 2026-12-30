import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.LengthStatement

namespace AbcNumberFields.E.MachineQ.RulesAtPrimeProofs
open AbcFoundations
open AbcFoundations.WittJets (LatticeWord Scale)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂)

theorem le_sum_of_mem_nat : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.sum
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (le_sum_of_mem_nat l x hx).trans (Nat.le_add_left _ _)

theorem sum_map_le_sum_map {α : Type} (c b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, c a ≤ b a) → (l.map c).sum ≤ (l.map b).sum
  | [], _ => le_rfl
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (sum_map_le_sum_map c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

theorem sum_map_flatMap_le {α β : Type} (g : α → List β) (c : β → ℕ) (b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, ((g a).map c).sum ≤ b a) → ((l.flatMap g).map c).sum ≤ (l.map b).sum
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (sum_map_flatMap_le g c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

theorem wordsAdmissibleReduction_holds : WordsAdmissibleReduction := by
  intro hW hS hM hR hQ T s m h
  have hk : T.k ≤ m := h.k
  have okS : ∀ r ∈ T.rules, (up T s true r.S).All (At.IsOccurringAtom T m) := fun r hr =>
    (hM T s m h r.z r.T r.θ (h.wf.rule r hr).1).mono fun _ ha => ha.1
  have okK : ∀ r ∈ T.rules, (up T s false (r.K T.o)).All (At.IsOccurringAtom T m) := fun r hr =>
    (hS T s m h _ (h.wf.rule r hr).2.1).mono fun _ ha => ha.1
  have okP : ∀ r ∈ T.rules, ∀ f ∈ r.pl, (up T s false f.P).All (At.IsOccurringAtom T m) := fun r hr f hf =>
    (hS T s m h _ ((hR T h.wf r hr).2 f hf).1).mono fun _ ha => ha.1
  have okt : ∀ r ∈ T.rules, ∀ f ∈ r.pl,
      (up T s true (.atom (.t r.z {f.ϖ} r.θ))).All (At.IsOccurringAtom T m) := fun r hr f hf =>
    (hM T s m h r.z {f.ϖ} r.θ ((hQ T h.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2).mono fun _ ha => ha.1
  have hall : ∀ x ∈ words T s, x.All (At.IsOccurringAtom T m) := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact okS r hr
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨okS r hr, okK r hr⟩
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨okS r hr, okP r hr f hf⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨okS r hr, okt r hr f hf⟩
    · simp at hx
  set c := 7 * m ^ 2
  have hup : ∀ (b : Bool) x, wordSize₂ (up T s b x) ≤ c * wordSize₂ x := fun b x => hW T s m h b x
  have hrule : ∀ r ∈ T.rules,
      ((up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
        [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          wordSize₂).sum ≤ c * (3 * wordSize₂ (r.K T.o)) := by
    intro r hr
    have hS1 : wordSize₂ (up T s true r.S) ≤ c := by simpa [Rule.S, wordSize₂] using hup true r.S
    have hK := hup false (r.K T.o)
    have hpl : ((r.pl.flatMap fun f =>
        [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          wordSize₂).sum ≤ (r.pl.map fun f => c * (wordSize₂ f.P + 1 + 1 + 1)).sum := by
      refine sum_map_flatMap_le _ _ _ r.pl fun f _ => ?_
      have h1 := hup false f.P
      have h2 : wordSize₂ (up T s true (.atom (.t r.z {f.ϖ} r.θ))) ≤ c := by simpa [wordSize₂] using hup true (.atom (.t r.z {f.ϖ} r.θ))
      show wordSize₂ (up T s true r.S) + wordSize₂ (up T s false f.P) +
        (wordSize₂ (up T s true r.S) + wordSize₂ (up T s true (.atom (.t r.z {f.ϖ} r.θ))) + 0) ≤ _
      nlinarith
    have hsz := (hR T h.wf r hr).1
    have htwo : (r.pl.map fun f => wordSize₂ f.P + 1 + 1 + 1).sum ≤ (r.pl.map fun f => 2 * (wordSize₂ f.P + 1)).sum :=
      sum_map_le_sum_map _ _ r.pl fun f _ => by
        have := AbcFoundations.WittJets.AutomorphicFormDictionary.one_le_wordSize₂ f.P
        omega
    rw [List.sum_map_mul_left] at hpl htwo
    have e1 := Nat.mul_le_mul_left c htwo
    have e2 : c * wordSize₂ (r.K T.o) = c + c * (r.pl.map fun f => wordSize₂ f.P + 1).sum := by rw [hsz]; ring
    have e0 : wordSize₂ (up T s true r.S ⊓ up T s false (r.K T.o)) =
        wordSize₂ (up T s true r.S) + wordSize₂ (up T s false (r.K T.o)) := rfl
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, e0]
    linarith
  have htot : ((words T s).map wordSize₂).sum ≤ 35 * m ^ 3 := by
    have h1 := sum_map_flatMap_le _ wordSize₂ (fun r => c * (3 * wordSize₂ (r.K T.o))) T.rules hrule
    have h2 : (T.rules.map fun r => c * (3 * wordSize₂ (r.K T.o))).sum = c * 3 * (T.rules.map fun r => wordSize₂ (r.K T.o)).sum := by
      rw [← List.sum_map_mul_left]; simp [Nat.mul_assoc]
    have h3 := h.wf.size
    calc ((words T s).map wordSize₂).sum ≤ c * 3 * (T.rules.map fun r => wordSize₂ (r.K T.o)).sum := h2 ▸ h1
      _ ≤ 7 * m ^ 2 * 3 * m := Nat.mul_le_mul_left _ (h3.trans hk)
      _ ≤ 35 * m ^ 3 := by ring_nf; omega
  refine ⟨fun x hx => ⟨hall x hx, (le_sum_of_mem_nat _ _ (List.mem_map_of_mem hx)).trans htot⟩, htot, ?_⟩
  intro r hr
  have mem : ∀ x, x ∈ (up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
      [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]) →
      x ∈ words T s := fun x hx => List.mem_flatMap.2 ⟨r, hr, hx⟩
  refine ⟨mem _ (List.mem_cons_self ..), mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun f hf => ⟨?_, ?_⟩⟩
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))

end AbcNumberFields.E.MachineQ.RulesAtPrimeProofs
