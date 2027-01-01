import Continuum.Psi
namespace CanonicalContinuum.Referee
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f g h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}

variable {σ τ : Type} {π : Z → Prop}

structure FunctionDef (M : Z) (π : Z → Prop) (f : Env ι → Z) : Prop where
  value : ∀ v, InModel M v → f v ∈ M
  graph : Pred M π (fun w : Env (Option ι) => w none = f (w ∘ some))

theorem FunctionDef.coord (i : ι) : FunctionDef M π (fun v => v i) :=
  ⟨fun _ h => h i,Pred.pure (.eq none (some i))⟩

theorem FunctionDef.constant (d : Def M π x) : FunctionDef M π (fun _ : Env ι => x) :=
  ⟨fun _ _ => d.1,d.2.relabel (fun _ => none)⟩

theorem FunctionDef.reindex {f : Env σ → Z} (d : FunctionDef M π f) (r : σ → ι) :
    FunctionDef M π (fun v => f (v ∘ r)) :=
  ⟨fun _ h => d.value _ (fun _ => h _),d.graph.relabel (Option.map r)⟩

theorem substitute {f : Env ι → Z} {Q₀ : Env (Option ι) → Prop} (d : FunctionDef M π f)
    (h : Pred M π Q₀) : Pred M π (fun v => Q₀ (bindVar (f v) v)) := by
  apply (d.graph.conj h).bind.change
  intro v hv
  constructor
  · rintro ⟨x,_,(e : x = f v),a⟩
    exact e ▸ a
  exact fun a => ⟨_,d.value _ hv,rfl,a⟩

theorem substitute_many [Finite σ] {Q₀ : Env (ι ⊕ σ) → Prop}
    (h : Pred M π Q₀) {f : σ → Env ι → Z} (d : ∀ i, FunctionDef M π (f i)) :
    Pred M π (fun v => Q₀ (Sum.elim v (fun i => f i v))) := by
  induction σ using Finite.induction_empty_option with
  | of_equiv e ih =>
    have w := ih (h.relabel (Sum.map id e.symm)) (f := f ∘ e) (fun i => d (e i))
    apply w.change
    intro v _
    apply iff_of_eq
    apply congrArg Q₀
    funext i
    rcases i with _|i
    · rfl
    exact congrArg (fun j => f j v) (e.apply_symm_apply i)
  | h_empty =>
    apply (h.relabel (Sum.elim id PEmpty.elim)).change
    intro v _
    apply iff_of_eq
    apply congrArg Q₀
    funext i
    rcases i with _|i
    · rfl
    exact i.elim
  | @h_option σ _ ih =>
    let r : ι ⊕ Option σ → Option (ι ⊕ σ) := Sum.elim (some ∘ Sum.inl) (Option.map Sum.inr)
    have w := ih (substitute ((d none).reindex Sum.inl) (h.relabel r))
      (f := f ∘ some) (fun i => d (some i))
    apply w.change
    intro v _
    apply iff_of_eq
    apply congrArg Q₀
    funext i
    rcases i with _|(_|_) <;> rfl

theorem substitute_all [Finite σ] {Q₀ : Env σ → Prop}
    (h : Pred M π Q₀) {f : σ → Env ι → Z} (d : ∀ i, FunctionDef M π (f i)) :
    Pred M π (fun v => Q₀ (fun i => f i v)) :=
  substitute_many (h.relabel Sum.inr) d

theorem FunctionDef.check (m : ModelsZF M) {f g : Env ι → Z}
    (a : FunctionDef M π f) (b : FunctionDef M π g) :
    FunctionDef M π (fun v => Iteration.check (f v) (g v)) := by
  refine ⟨fun v h => check_mem m (a.value v h) (b.value v h),?_⟩
  have e := Pred.of_code (T := π) m (trace_code collects_code (0 : Fin 3) 1 2)
  let r : Fin 3 → Env (Option ι) → Z := ![(fun v => f (v ∘ some)),(fun v => g (v ∘ some)),(fun v => v none)]
  apply (substitute_all e (f := r) (by
    intro i; fin_cases i
    · exact a.reindex some
    · exact b.reindex some
    exact FunctionDef.coord none)).change
  intro v h
  exact check_iff m (a.value _ (fun i => h (some i))) (b.value _ (fun i => h (some i))) (h none)

end
end CanonicalContinuum.Referee
