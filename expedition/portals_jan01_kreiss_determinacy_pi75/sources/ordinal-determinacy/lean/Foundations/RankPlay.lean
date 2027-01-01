import Foundations.RankRequests

/-! Transfer to the visible game using cofinally many ground requests.
The witness alphabet and its tree are unrestricted. -/
namespace UniversalDet.Foundations.Machine
noncomputable section
open ZFSet Descriptive Schedule
variable {M E X Y B U H L : Z} {δ : Ord} {r : Play (Letter B)} {v : Play (Letter U)}

theorem Fair.cofinal (fair : Fair M L r v) (m : ModelsZF M)
    (hu : U ∈ M) (sub : U ⊆ rankIn M δ) (lim : Order.IsSuccLimit δ)
    (k : ℕ) {R : Z} (hr : R ∈ M) (cof : Cofinal M U R δ)
    (legal : ∀ n ≥ k, ∀ D ∈ M, ∀ a : Letter U, pair D a.val ∈ R →
      (v n).val ∈ D → pair (r (n+1)).val a.val ∈ L) :
    ∃ n > k, ∃ D ∈ M, pair D (v n).val ∈ R := by
  obtain ⟨n,gt,l,h⟩ := fair k _ (above_mem m hu hr) (responds m hu sub lim cof) (by
    intro n hn l a hit prior
    obtain ⟨D,hd,g,d⟩ := (above_iff m hu l a).mp hit
    exact legal n hn _ hd a g (d _ prior))
  obtain ⟨D,hd,g,_⟩ := (above_iff m hu l _).mp h
  exact ⟨n,gt,D,hd,g⟩

theorem play (m : ModelsZFC M) (sc : SupercompactIn M δ)
    (col : Collapsed M δ E) (hx : X ∈ M) (hb : B ∈ M) (hu : U ∈ M)
    (sub : U ⊆ rankIn M δ)
    (hl : L ∈ M) (tot : ∀ b : Letter B, ∃ v : Letter U, pair b.val v.val ∈ L)
    (start : Letter B) {reply : Letter (prod B U) → Letter X}
    (hp : letterZ reply ∈ M) {next : Letter (prod B U) → Letter X → Letter B}
    (hh : H ∈ M) (t : Table H next) :
    ∃ s : Strategy (Letter X), strategyZ s ∈ E ∧
      ∀ x, Follows .first s x → ∃ r v, Executes L start reply next x r v ∧
        (playZ x ∈ E → playZ r ∈ E) ∧ (Function.Injective v → Fair M L r v) := by
  obtain ⟨a,_⟩ := tot start
  obtain ⟨f,hf,k⟩ := Magidor.onto_subset m sc hu sub ⟨a.val,a.property⟩
  obtain ⟨g,rfl,surj⟩ := as_letters k
  exact collapse_play m.1 sc.2.1.1 ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr sc.1⟩
    col hx hb hu hf surj hl tot start hp hh t

/-- The realization step still has to be supplied for the particular
auxiliary game. Its conclusion refers only to the next request, with no
genericity or existence of winning visible strategies assumed. -/
theorem avoid (m : ModelsZFC M) (sc : SupercompactIn M δ)
    (col : Collapsed M δ E) (hx : X ∈ M) (hb : B ∈ M) (hu : U ∈ M)
    (sub : U ⊆ rankIn M δ)
    (hl : L ∈ M) (tot : ∀ b : Letter B, ∃ v : Letter U, pair b.val v.val ∈ L)
    (start : Letter B) {reply : Letter (prod B U) → Letter X}
    (hp : letterZ reply ∈ M) {next : Letter (prod B U) → Letter X → Letter B}
    (hh : H ∈ M) (t : Table H next)
    (T : tree (Letter X × Letter Y))
    (realize : ∀ x, playZ x ∈ E → ∀ r v, Executes L start reply next x r v →
      playZ r ∈ E → ∀ w, playZ w ∈ E → Branch T x w →
        Function.Injective v ∧ ∃ (Q : ℕ → ℕ → Ord → Prop) (α : Ord), Q 0 0 α ∧
          ∀ i k β, Q i k β → ∃ γ < β, ∃ R ∈ M, Cofinal M U R δ ∧
            (∀ n ≥ k, ∀ D ∈ M, ∀ a : Letter U, pair D a.val ∈ R →
              (v n).val ∈ D → pair (r (n+1)).val a.val ∈ L) ∧
            (∀ n > k, ∀ D ∈ M, pair D (v n).val ∈ R → Q (i+1) n γ)) :
    (worldGames E X).Can .first (fun x => ¬ Projects T (Tracks E _) x) := by
  obtain ⟨s,hs,works⟩ := play m sc col hx hb hu sub hl tot start hp hh t
  refine ⟨s,hs,?_⟩
  rintro x he fl ⟨w,hw,br⟩
  obtain ⟨r,v,exec,hr,f⟩ := works x fl
  obtain ⟨inj,Q,α,init,step⟩ := realize x he r v exec (hr he) w hw br
  have fair := f inj
  suffices ∀ β i k, Q i k β → False from this α 0 0 init
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro i k h
    obtain ⟨γ,lt,R,mem,cof,legal,go⟩ := step i k β h
    obtain ⟨n,gt,D,hd,hit⟩ := fair.cofinal m.1 hu sub (sc.2.1.limit m.1 sc.1.le)
      k mem cof legal
    exact ih γ lt (i+1) n (go n gt D hd hit)

end
end UniversalDet.Foundations.Machine
