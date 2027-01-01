import Foundations.ReindexControl
import Foundations.FirstLegal

/-! The strategy construction in the collapse extension. The ground
gives a total legal-move relation, a response policy and a state update.
A single ordinary strategy works for all visible plays. Its records
come with an eventual-selection property for ground requests. -/
namespace UniversalDet.Foundations.Machine
noncomputable section
open ZFSet Schedule
variable {M E X B U H L : Z} {δ : Ord}

def Executes (L : Z) (start : Letter B) (reply : Letter (prod B U) → Letter X)
    (next : Letter (prod B U) → Letter X → Letter B)
    (x : Play (Letter X)) (r : Play (Letter B)) (v : Play (Letter U)) :=
  r 0 = start ∧ ∀ n, pair (r n).val (v n).val ∈ L ∧
    (turn n = .first → x n = reply (pack (r n) (v n))) ∧
    r (n+1) = next (pack (r n) (v n)) (x n)

def Fair (M L : Z) (r : Play (Letter B)) (v : Play (Letter U)) :=
  ∀ k : ℕ, ∀ R ∈ M, Responds U R →
    (∀ n ≥ k, ∀ l : List (Letter U), ∀ a : Letter U,
      pair (posZ l) a.val ∈ R → v n ∈ l → pair (r (n+1)).val a.val ∈ L) →
    ∃ n > k, ∃ l : List (Letter U), pair (posZ l) (v n).val ∈ R

theorem fair_of_least {u : Play (Letter U)} {e : Letter B → ℕ}
    (real : Realizes M u) (h : Least L u e) (r : Play (Letter B))
    (inj : Function.Injective (u ∘ e ∘ r)) : Fair M L r (u ∘ e ∘ r) := by
  intro k R hr t w
  have hi : Function.Injective (e ∘ r) := fun _ _ q => inj (congrArg u q)
  exact selected (L := fun n a => pair (r n).val a.val ∈ L) real hi
    (fun n => (h (r n)).2) k hr t w

theorem collapse_play (m : ModelsZF M) (hd : δ.toZFSet ∈ M) (ne : δ.toZFSet.Nonempty)
    (col : Collapsed M δ E) (hx : X ∈ M) (hb : B ∈ M) (hu : U ∈ M)
    {f : Letter δ.toZFSet → Letter U} (hf : letterZ f ∈ M) (onto : Function.Surjective f)
    (hl : L ∈ M) (tot : ∀ b : Letter B, ∃ v : Letter U, pair b.val v.val ∈ L)
    (start : Letter B) {reply : Letter (prod B U) → Letter X}
    (hp : letterZ reply ∈ M) {next : Letter (prod B U) → Letter X → Letter B}
    (hh : H ∈ M) (t : Table H next) :
    ∃ s : Strategy (Letter X), strategyZ s ∈ E ∧
      ∀ x, Follows .first s x → ∃ r v, Executes L start reply next x r v ∧
        (playZ x ∈ E → playZ r ∈ E) ∧ (Function.Injective v → Fair M L r v) := by
  obtain ⟨u,he,surj,real⟩ := enumeration m hd hu ne hf onto col
  obtain ⟨e,h⟩ := least_exists u surj tot
  have em := col.1.1
  have sub := col.2.1
  have hc := chosen_mem em (sub hb) (sub hu) (sub hl) he h
  have pr := sub (m.product hb hu)
  obtain ⟨K,hk,t'⟩ := substitute em (sub hb) pr (sub hx) (sub hb) hc (sub hh) t
  have ho := composition em (sub hb) pr (sub hx) hc (sub hp)
  let step := next ∘ chosen u e
  let out := reply ∘ chosen u e
  refine ⟨strategy start step out,strategy_mem start step em (sub hx) (sub hb) hk t' ho,?_⟩
  intro x fl
  let r := path start step x
  refine ⟨r,u ∘ e ∘ r,⟨rfl,?_⟩,fun k => path_mem start step em (sub hx) (sub hb) hk t' k,
    fair_of_least real h r⟩
  intro n
  exact ⟨(h (r n)).1,(follows start step).mp fl n,rfl⟩

theorem Fair.descend {r : Play (Letter B)} {v : Play (Letter U)}
    (fair : Fair M L r v) (Q : ℕ → ℕ → Ord → Prop)
    {α : Ord} (start : Q 0 0 α)
    (next : ∀ i k β, Q i k β → ∃ γ < β, ∃ R ∈ M, Responds U R ∧
      (∀ n ≥ k, ∀ l : List (Letter U), ∀ a : Letter U,
        pair (posZ l) a.val ∈ R → v n ∈ l → pair (r (n+1)).val a.val ∈ L) ∧
      (∀ n > k, ∀ l : List (Letter U), pair (posZ l) (v n).val ∈ R → Q (i+1) n γ)) :
    False := by
  suffices ∀ β i k, Q i k β → False from this α 0 0 start
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro i k h
    obtain ⟨γ,lt,R,hr,t,legal,go⟩ := next i k β h
    obtain ⟨n,gt,l,hit⟩ := fair k R hr t legal
    exact ih γ lt (i+1) n (go n gt l hit)

end
end UniversalDet.Foundations.Machine
