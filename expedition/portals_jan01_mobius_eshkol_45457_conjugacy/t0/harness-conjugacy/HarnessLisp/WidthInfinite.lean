import HarnessLisp.WidthGeneration
import HarnessLisp.WidthUniversal
import HarnessLisp.TreeOrder

/-! A countable synchronous power with no finite feasible width.
    Every snapshot can be supplied as an argument and installed in one
    call. Any finite family of seeds is constant on a common tail.
    No call can break the resulting symmetry of tail coordinates. -/
namespace HarnessLisp.Width.Infinite
open Unmarked RichTree RichTree.X
noncomputable section
open Classical

private def V := {v : Nat → X // ∃ n, ∀ i, n ≤ i → v i = v n}

private def const (x : X) : V := ⟨fun _ => x, 0, fun _ _ => rfl⟩

private def map (f : X → X) (x : V) : V :=
  ⟨fun i => f (x.val i), by
    obtain ⟨n, h⟩ := x.property
    exact ⟨n, fun i hi => congrArg f (h i hi)⟩⟩

private def zip (f : X → X → X) (x y : V) : V :=
  ⟨fun i => f (x.val i) (y.val i), by
    obtain ⟨m, a⟩ := x.property
    obtain ⟨n, b⟩ := y.property
    refine ⟨max m n, fun i hi => ?_⟩
    dsimp only
    rw [a i (by omega), b i (by omega), a (max m n) (by omega), b (max m n) (by omega)]⟩

private def P : System where
  X := V
  S := V
  start := const nil
  run s p x y t := ∀ i, T.run (s.val i) (p.val i) (x.val i) (y.val i) (t.val i)
  det a b := ⟨Subtype.ext (funext fun i => (T.det (a i) (b i)).1),
    Subtype.ext (funext fun i => (T.det (a i) (b i)).2)⟩

private theorem serial (p q : V) : P.Serial p q (zip seq p q) := by
  intro s x z v
  constructor
  · intro h
    have raw (i : Nat) := (RichLive.serial _ _ _ _ _ _).mp (h i)
    let y := fun i => (raw i).choose
    let u := fun i => (raw i).choose_spec.choose
    have hit (i) : T.run (s.val i) (p.val i) (x.val i) (y i) (u i) :=
      (raw i).choose_spec.choose_spec.1
    obtain ⟨a, hs⟩ := s.property
    obtain ⟨b, hp⟩ := p.property
    obtain ⟨c, hx⟩ := x.property
    let n := max a (max b c)
    have stable (i) (hi : n ≤ i) : y i = y n ∧ u i = u n := by
      have l := hit i
      have r := hit n
      dsimp [n] at hi
      rw [hs i (by omega), hp i (by omega), hx i (by omega)] at l
      rw [hs n (by unfold n; omega), hp n (by unfold n; omega), hx n (by unfold n; omega)] at r
      exact T.det l r
    exact ⟨⟨y, n, fun i hi => (stable i hi).1⟩, ⟨u, n, fun i hi => (stable i hi).2⟩,
      hit, fun i => (raw i).choose_spec.choose_spec.2⟩
  · rintro ⟨_, _, a, b⟩
    exact fun i => Use.seq (a i) (b i)

private def hd : X → X | nil => nil | cell a _ => a
private def tl : X → X | nil => nil | cell _ b => b

/-- Keep precisely the common prefix of occupied slots. -/
private def scan (s : V) : Nat → List V
  | 0 => []
  | n+1 => if ∀ i, s.val i ≠ nil then map hd s :: scan (map tl s) n else []

private def log (s : V) := scan s (RichLive.log (s.val 0)).length

private theorem project {s p : V} {idx : Nat} (h : (log s)[idx]? = some p) (j : Nat) :
    (RichLive.log (s.val j))[idx]? = some (p.val j) := by
  unfold log at h
  generalize (RichLive.log (s.val 0)).length = n at h
  induction n generalizing s idx with
  | zero => simp [scan] at h
  | succ n ih =>
    rw [scan] at h
    split at h
    · rename_i full
      have eq : RichLive.log (s.val j) = (map hd s).val j :: RichLive.log ((map tl s).val j) := by
        change RichLive.log (s.val j) = hd (s.val j) :: RichLive.log (tl (s.val j))
        cases e : s.val j with
        | nil => exact False.elim (full j e)
        | cell => rfl
      rw [eq]
      cases idx with
      | zero =>
        simp at h
        subst p
        rfl
      | succ i => exact ih (s := map tl s) (idx := i) (by simpa using h)
    · simp at h

private theorem pushed (s p : V) : log (zip cell p s) = p :: log s := by
  change scan (zip cell p s) (RichLive.log (cell (p.val 0) (s.val 0))).length = _
  rw [RichLive.log, List.length_cons, scan, if_pos (by intro i; exact X.noConfusion)]
  rfl

private def image : P.Image where
  log := log
  empty := rfl
  inspect i := ⟨const (RichLive.reader i), fun _ _ h _ j => RichLive.reader_ok (project h j) _⟩
  invoke i := by
    obtain ⟨d, law⟩ := RichLive.image.invoke i
    refine ⟨const d, fun _ _ h _ _ _ => ?_⟩
    exact forall_congr' fun j => law _ _ (project h j) _ _ _
  grow s p := ⟨const RichLive.push, p, zip cell p s, fun _ => RichLive.push_ok .., pushed s p⟩

private def strong : P.Strong where
  image := image
  install := ⟨const RichLive.push, fun s p =>
    ⟨zip cell p s, fun _ => RichLive.push_ok .., pushed s p⟩⟩
  build := ⟨const RichLive.build, fun _ p h q =>
    ⟨zip seq p q, fun j => RichLive.build_ok (project h j) _, serial p q⟩⟩
  execute := by
    obtain ⟨d, law⟩ := RichLive.strong.execute
    refine ⟨const d, fun _ _ h _ _ _ => ?_⟩
    exact forall_congr' fun j => law _ _ (project h j) _ _ _

private def override (z : X) (v : V) : V :=
  ⟨fun i => if i = 0 then z else v.val i, by
    obtain ⟨n, h⟩ := v.property
    refine ⟨n+1, fun i hi => ?_⟩
    dsimp only
    rw [if_neg (by omega), if_neg (by omega), h i (by omega), h (n+1) (by omega)]⟩

private theorem candidate : Candidate P := by
  refine ⟨⟨fun x => x.val 0, fun z => ⟨const z, rfl⟩, ?_⟩,
    ⟨⟨const nil⟩, ⟨const RichLive.diag, fun _ _ _ _ =>
      forall_congr' fun _ => RichLive.diag_iff ..⟩, ⟨image⟩, fun p q => ⟨_, serial p q⟩⟩, ⟨strong⟩⟩
  intro b
  refine ⟨override (FlowCompile.compile b) (const keep), fun s x z => ?_⟩
  constructor
  · intro h
    refine ⟨override z x, s, ?_, rfl⟩
    intro i
    cases i with
    | zero => exact (FlowCompile.exact_run ..).mpr ⟨h, rfl⟩
    | succ => exact Use.keep
  · rintro ⟨_, _, call, rfl⟩
    exact ((FlowCompile.exact_run ..).mp (call 0)).1

private theorem bounded {k} (f : Fin k → Nat) : ∃ n, ∀ i, f i ≤ n := by
  induction k with
  | zero => exact ⟨0, fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨n, e⟩ := ih (fun i => f i.succ)
    refine ⟨max (f 0) n, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact Nat.le_max_left ..
    | succ i => exact Nat.le_trans (e i) (Nat.le_max_right ..)

private def coord (n : Nat) : Hom P T where
  code v := v.val n
  state s := s.val n
  start := rfl
  run h := h n

/-- A finite family cannot generate a value which distinguishes
    two coordinates beyond the largest of the family's cutoffs. -/
private theorem no_generators (k) (seed : Fin k → P.X) : ¬ Generates P seed := by
  intro all
  obtain ⟨n, bound⟩ := bounded (fun i => (seed i).property.choose)
  have initial (i) : (coord n).code (seed i) = (coord (n+1)).code (seed i) := by
    have e := (seed i).property.choose_spec
    exact (e n (bound i)).trans (e (n+1) (Nat.le.step (bound i))).symm
  let v : V := ⟨fun i => if i = n then nil else cell nil nil, n+1, by
    intro i hi
    dsimp only
    rw [if_neg (by omega), if_neg (by omega)]⟩
  have eq := congrArg (fun f : Hom P T => f.code v) (all.hom_ext initial)
  simp [coord, v] at eq

private def prepend (x : X) (v : V) : V :=
  ⟨fun i => match i with | 0 => x | k+1 => v.val k, by
    obtain ⟨n, h⟩ := v.property
    refine ⟨n+1, fun i hi => ?_⟩
    cases i with
    | zero => omega
    | succ k => exact h k (by omega)⟩

private def unpack : X → V
  | nil => const nil
  | cell x nil => const x
  | cell x (cell _ t) => prepend x (unpack t)

private theorem countable : ∃ f : Nat → V, ∀ x, ∃ n, f n = x := by
  refine ⟨fun n => unpack (TreeOrder.enum n), fun v => ?_⟩
  suffices ∃ t, unpack t = v by
    obtain ⟨t, rfl⟩ := this
    obtain ⟨n, rfl⟩ := TreeOrder.covers t
    exact ⟨n, rfl⟩
  obtain ⟨n, h⟩ := v.property
  induction n generalizing v with
  | zero =>
    exact ⟨cell (v.val 0) nil, Subtype.ext (funext fun i => (h i (Nat.zero_le _)).symm)⟩
  | succ n ih =>
    let tail : V := ⟨fun i => v.val (i+1), n, fun i hi => h (i+1) (by omega)⟩
    obtain ⟨t, eq⟩ := ih tail (fun i hi => h (i+1) (by omega))
    refine ⟨cell (v.val 0) (cell nil t), ?_⟩
    rw [unpack, eq]
    exact Subtype.ext (funext fun i => by cases i <;> rfl)

/-- Even countability and one-call access to every snapshot do not
    suffice for finite generation or a finite-width autonomous schedule. -/
theorem counterexample :
    ∃ M : System, Candidate M ∧ (∀ s, M.Reachable s) ∧
      (∃ f : Nat → M.X, ∀ x, ∃ n, f n = x) ∧
      (∃ f : Nat → M.S, ∀ x, ∃ n, f n = x) ∧
      (∀ k (seed : Fin k → M.X), ¬ Generates M seed) ∧ ∀ k, ¬ Feasible M k := by
  refine ⟨P, candidate, ?_, countable, countable, no_generators, ?_⟩
  · intro s _ start step
    exact step (p := const save) (x := s) (y := s) start (fun _ => Use.save)
  · rintro _ ⟨c⟩
    exact no_generators 1 _ c.generates

end
end HarnessLisp.Width.Infinite
