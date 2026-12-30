import ForMathlib.Circuit.Basic

open Finset
open Fintype (card)

namespace Circuit

variable {α I Ω : Type} [HasCode α] [Fintype I] [HasCode Ω] [Fintype Ω] {ℓ n s : ℕ}
  {σ : GrowthScale}

theorem exists_forall_eq_of_pairs {V : Type} {G : Finset (α → Bits n)} {var : V → α → Bits n}
    (computed : ∀ ν i, Computes G fun y => var ν y i)
    (inputs : ∀ q, ∃ ν i, ∀ y, var ν y i = code y q)
    (gates : ∀ w ∈ G, (∀ i, Computes G fun y => w y i) → ∃ ν, var ν = w) {η : V → Bits n}
    (pairs : ∀ ν ν', ∃ z, η ν = var ν z ∧ η ν' = var ν' z) : ∃ y, ∀ ν, η ν = var ν y := by
  choose holder place holder_eq using inputs
  obtain ⟨y, code_y⟩ : ∃ y : α, code y = fun q => η (holder q) (place q) :=
    exists_code_eq _ fun q q' => (pairs (holder q) (holder q')).imp (by grind)
  have right {u} (hu : Computes G u) (ν i) (holds : ∀ z, var ν z i = u z) : η ν i = u y := by
    induction hu generalizing ν i with
    | const b =>
      obtain ⟨z, same, -⟩ := pairs ν ν
      rw [same, holds]
    | input q =>
      obtain ⟨z, same, same_bit⟩ := pairs ν (holder q)
      simp only [same, holds, code_y, same_bit, holder_eq]
    | gate mem reads F ih =>
      obtain ⟨gate, rfl⟩ := gates _ mem reads
      have string : η gate = var gate y := funext fun j => ih j gate j fun _ => rfl
      obtain ⟨z, same, same_string⟩ := pairs ν gate
      simp only [same, holds, ← same_string, string]
  exact ⟨y, fun ν => funext fun i => right (computed ν i) ν i fun _ => rfl⟩

theorem HasCircuitOfLevel.exists_solutionCount_eq {p : (I → Bool) × Ω → Prop}
    (h : HasCircuitOfLevel ℓ σ s p) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (r : I ⊕ A → _ → Bits (ℓ + 8) → _),
      card A ≤ size Ω + 1 + σ s ∧
      ∀ x, solutionCount r (fun i _ => x i) = ∑ ω, propIndicator (p (x, ω)) := by
  classical
  obtain ⟨G, few, decides⟩ := h
  let State := (I → Bool) × Ω
  let A := BitIndex (Ω × Prop) ⊕ {w ∈ G | ∀ i, Computes G fun y => w y i}
  let var : I ⊕ A → State → Bits (ℓ + 8)
    | .inl i => fun y _ => y.1 i
    | .inr (.inl q) => fun y _ => code (y.2, p y) q
    | .inr (.inr w) => w
  let r (ν ν' a b) := ∃ y, p y ∧ a = var ν y ∧ b = var ν' y
  have count : card A ≤ size Ω + 1 + σ s := by
    grw [Fintype.card_sum, Fintype.card_coe, card_filter_le, few]
    simp
  refine ⟨A, inferInstance, inferInstance, r, count, fun x => ?_⟩
  let val (z : A → Bits (ℓ + 8)) := Sum.elim (fun i _ => x i) z
  let Solves (z) := ∀ ν ν', r ν ν' (val z ν) (val z ν')
  let run (ω) (a : A) := var (.inr a) (x, ω)
  have is_run (z) (solves : Solves z) : z ∈ Set.range run := by
    obtain ⟨⟨x', ω⟩, values⟩ : ∃ y, ∀ ν, val z ν = var ν y := by
      refine exists_forall_eq_of_pairs (G := G) ?computed ?inputs ?gates
        fun ν ν' => (solves ν ν').imp fun _ => And.right
      case computed =>
        rintro (i | (q | q) | ⟨w, hw⟩) j
        · exact .input (α := State) (Sum.inl (i, ()))
        · exact .input (α := State) (Sum.inr q)
        · exact decides q
        · exact (mem_filter.1 hw).2 j
      case inputs =>
        rintro (q | q)
        · exact ⟨.inl q.1, 0, fun _ => rfl⟩
        · exact ⟨.inr (.inl (.inl q)), 0, fun _ => rfl⟩
      case gates => exact fun w mem reads => ⟨.inr (.inr ⟨w, mem_filter.2 ⟨mem, reads⟩⟩), rfl⟩
    obtain rfl : x = x' := funext fun i => congrFun (values (.inl i)) 0
    exact ⟨ω, funext fun a => (values (.inr a)).symm⟩
  have solves_iff (ω) : Solves (run ω) ↔ p (x, ω) := by
    constructor
    · let verdict : I ⊕ A := .inr (.inl (.inr ()))
      intro solves
      obtain ⟨y, accepted, same, -⟩ := solves verdict verdict
      have eq : p (x, ω) = p y := code_injective (funext fun _ => congrFun same 0)
      rwa [eq]
    · rintro accepted (_ | _) (_ | _) <;> exact ⟨_, accepted, rfl, rfl⟩
  have injective : run.Injective :=
    fun ω ω' eq => code_injective (funext fun q => congr($eq (.inl (.inl q)) 0))
  calc _ = ∑ z, propIndicator (Solves z) := rfl
    _ = ∑ ω, propIndicator (p (x, ω)) := .symm <| Fintype.sum_of_injective run injective _ _
        (fun z absent => propIndicator_of_neg (mt (is_run z) absent)) (by simp [solves_iff])

end Circuit
