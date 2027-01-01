import HarnessLisp.Product
import HarnessLisp.WidthClass

/-! Membership in the comparison class for the reference and its
    synchronous product. Transport through arbitrary isomorphisms. -/
namespace HarnessLisp.Width
open Unmarked Recovery RichTree RichTree.X

variable {M N : System}

theorem reference : Candidate T := by
  refine ⟨⟨id, fun z => ⟨z, rfl⟩, ?_⟩, RichLive.capable, ⟨RichLive.strong⟩⟩
  intro b
  refine ⟨FlowCompile.compile b, fun s x z => ?_⟩
  constructor
  · exact fun h => ⟨z, s, (FlowCompile.exact_run ..).mpr ⟨h, rfl⟩, rfl⟩
  · rintro ⟨_, t, call, rfl⟩
    exact ((FlowCompile.exact_run ..).mp call).1

/-- Read the first coordinate of a synchronous product. The other
    coordinate can always execute the identity. -/
private theorem product_universal : Universal Product.D := by
  refine ⟨fun x => x.1, fun z => ⟨(z, nil), rfl⟩, ?_⟩
  intro b
  refine ⟨(FlowCompile.compile b, keep), fun s x z => ?_⟩
  constructor
  · exact fun h => ⟨(z, x.2), s, ⟨(FlowCompile.exact_run ..).mpr ⟨h, rfl⟩, Use.keep⟩, rfl⟩
  · rintro ⟨y, t, call, rfl⟩
    exact ((FlowCompile.exact_run ..).mp call.1).1

private def product_strong : Product.D.Strong where
  image := Product.image
  install := ⟨(RichLive.push, RichLive.push), fun s p =>
    ⟨(cell p.1 s.1, cell p.2 s.2), ⟨RichLive.push_ok .., RichLive.push_ok ..⟩, rfl⟩⟩
  build := by
    refine ⟨(RichLive.build, RichLive.build), ?_⟩
    intro s p hit q
    obtain ⟨l, r⟩ := List.getElem?_zip_eq_some.mp hit
    refine ⟨(seq p.1 q.1, seq p.2 q.2), ⟨RichLive.build_ok l _, RichLive.build_ok r _⟩, ?_⟩
    intro u x z v
    constructor
    · rintro ⟨a, b⟩
      obtain ⟨y, t, f, g⟩ := (RichLive.serial _ _ _ _ _ _).mp a
      obtain ⟨y', t', j, k⟩ := (RichLive.serial _ _ _ _ _ _).mp b
      exact ⟨(y, y'), (t, t'), ⟨f, j⟩, ⟨g, k⟩⟩
    · rintro ⟨_, _, ⟨f, j⟩, ⟨g, k⟩⟩
      exact ⟨Use.seq f g, Use.seq j k⟩
  execute := by
    obtain ⟨d, law⟩ := RichLive.strong.execute
    refine ⟨(d, d), ?_⟩
    intro s x hit p y t
    obtain ⟨l, r⟩ := List.getElem?_zip_eq_some.mp hit
    exact and_congr (law _ _ l _ _ _) (law _ _ r _ _ _)

theorem product : Candidate Product.D :=
  ⟨product_universal, Product.capable, ⟨product_strong⟩⟩

private theorem pull_universal (f : Iso M N) (u : Universal N) : Universal M := by
  obtain ⟨read, onto, realize⟩ := u
  refine ⟨fun x => read (f.toHom.code x), ?_, ?_⟩
  · intro z
    obtain ⟨x, rfl⟩ := onto z
    exact ⟨f.invHom.code x, congrArg read (f.rightX x)⟩
  · intro b
    obtain ⟨p, law⟩ := realize b
    refine ⟨f.invHom.code p, fun s x z => ?_⟩
    rw [law (f.toHom.state s)]
    constructor
    · rintro ⟨y, t, call, rfl⟩
      exact ⟨f.invHom.code y, f.invHom.state t,
        by simpa only [f.leftS, f.leftX] using f.invHom.run call, congrArg read (f.rightX y)⟩
    · rintro ⟨y, t, call, rfl⟩
      exact ⟨_, _, by simpa only [f.rightX] using f.toHom.run call, rfl⟩

private theorem pull_call (f : Iso M N) (s : M.S) (p : N.X) (x y : M.X) (t : M.S) :
    M.run s (f.invHom.code p) x y t ↔
      N.run (f.toHom.state s) p (f.toHom.code x) (f.toHom.code y) (f.toHom.state t) :=
  ⟨fun h => by simpa only [f.rightX] using f.toHom.run h,
   fun h => by simpa only [f.leftS, f.leftX] using f.invHom.run h⟩

private theorem pull_serial (f : Iso M N) {p q : M.X} {r : N.X}
    (e : N.Serial (f.toHom.code p) (f.toHom.code q) r) : M.Serial p q (f.invHom.code r) := by
  intro s x y t
  rw [pull_call, e]
  constructor
  · rintro ⟨z, v, a, b⟩
    exact ⟨f.invHom.code z, f.invHom.state v,
      by simpa only [f.leftS, f.leftX] using f.invHom.run a,
      by simpa only [f.leftS, f.leftX] using f.invHom.run b⟩
  · rintro ⟨_, _, a, b⟩
    exact ⟨_, _, f.toHom.run a, f.toHom.run b⟩

private def pull_log (f : Iso M N) (a : N.Strong) (s : M.S) :=
  (a.image.log (f.toHom.state s)).map f.invHom.code

private theorem lookup (f : Iso M N) (a : N.Strong) {s : M.S} {p : M.X} {i : Nat}
    (h : (pull_log f a s)[i]? = some p) :
    (a.image.log (f.toHom.state s))[i]? = some (f.toHom.code p) := by
  unfold pull_log at h
  rw [List.getElem?_map] at h
  obtain ⟨_, ok, rfl⟩ := Option.map_eq_some_iff.mp h
  rwa [f.rightX]

private theorem pull_install (f : Iso M N) (a : N.Strong) :
    ∃ d, ∀ s p, ∃ t, M.run s d p p t ∧ pull_log f a t = p :: pull_log f a s := by
  obtain ⟨w, install⟩ := a.install
  refine ⟨f.invHom.code w, fun s p => ?_⟩
  obtain ⟨v, hit, upd⟩ := install (f.toHom.state s) (f.toHom.code p)
  refine ⟨f.invHom.state v, ?_, ?_⟩
  · simpa only [f.leftS, f.leftX] using f.invHom.run hit
  · simp only [pull_log, f.rightS, upd, List.map_cons, f.leftX]

private def pull_image (f : Iso M N) (a : N.Strong) : M.Image where
  log := pull_log f a
  empty := by simp only [pull_log, f.toHom.start, a.image.empty, List.map_nil]
  inspect i := by
    obtain ⟨r, read⟩ := a.image.inspect i
    exact ⟨f.invHom.code r, fun s p h x => (pull_call ..).mpr (read _ _ (lookup f a h) _)⟩
  invoke i := by
    obtain ⟨d, law⟩ := a.image.invoke i
    refine ⟨f.invHom.code d, fun s p hit x y t => ?_⟩
    rw [pull_call, law _ _ (lookup f a hit)]
    simpa only [f.leftX] using (pull_call f s (f.toHom.code p) x y t).symm
  grow s p := by
    obtain ⟨d, install⟩ := pull_install f a
    exact ⟨d, p, install s p⟩

private def pull_strong (f : Iso M N) (a : N.Strong) : M.Strong where
  image := pull_image f a
  install := pull_install f a
  build := by
    obtain ⟨d, law⟩ := a.build
    refine ⟨f.invHom.code d, fun s p hit q => ?_⟩
    obtain ⟨r, run, seq⟩ := law _ _ (lookup f a hit) (f.toHom.code q)
    exact ⟨_, by simpa only [f.leftS, f.leftX] using f.invHom.run run, pull_serial f seq⟩
  execute := by
    obtain ⟨d, law⟩ := a.execute
    refine ⟨f.invHom.code d, fun s x hit p y t => ?_⟩
    rw [pull_call, law _ _ (lookup f a hit)]
    simpa only [f.leftX] using (pull_call f s (f.toHom.code p) x y t).symm

private theorem pull_candidate (f : Iso M N) (h : Candidate N) : Candidate M := by
  obtain ⟨u, cap, ⟨a⟩⟩ := h
  obtain ⟨x⟩ := cap.inhabited
  obtain ⟨d, diag⟩ := cap.reflect
  refine ⟨pull_universal f u,
    ⟨⟨f.invHom.code x⟩, ⟨f.invHom.code d, ?_⟩, ⟨pull_image f a⟩, ?_⟩, ⟨pull_strong f a⟩⟩
  · intro s p y t
    rw [pull_call, diag]
    simpa only [f.leftX] using (pull_call f s (f.toHom.code p) p y t).symm
  · intro p q
    obtain ⟨_, e⟩ := cap.closed (f.toHom.code p) (f.toHom.code q)
    exact ⟨_, pull_serial f e⟩

theorem candidate_iff (f : Iso M N) : Candidate M ↔ Candidate N :=
  ⟨pull_candidate ⟨f.invHom, f.toHom, f.rightX, f.leftX, f.rightS, f.leftS⟩, pull_candidate f⟩

theorem complete (h : UniversalHarness.Complete M) : Candidate M := by
  obtain ⟨f⟩ := UniversalIso.necessity h
  exact (candidate_iff f).mpr reference

end HarnessLisp.Width
