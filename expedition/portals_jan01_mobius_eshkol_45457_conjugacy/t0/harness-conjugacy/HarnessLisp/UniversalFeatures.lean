import HarnessLisp.UniversalIso
import HarnessLisp.UnmarkedEvolution

/-! Direct consequences in the older unlabelled vocabulary.
    No evolving or optimal trajectory occurs in the completeness
    hypothesis. -/
namespace HarnessLisp.UniversalFeatures
open UniversalHarness RichTree RichTree.X Unmarked Recovery

variable {M : System} (f : Iso M T)

private theorem iff_run (s p x y u) :
    M.run s p x y u ↔ T.run (f.toHom.state s) (f.toHom.code p) (f.toHom.code x)
      (f.toHom.code y) (f.toHom.state u) :=
  ⟨fun h => f.toHom.run h,fun h => by simpa only [f.leftS,f.leftX] using f.invHom.run h⟩

private theorem hit {s x} {p y t : X}
    (h : T.run (f.toHom.state s) p (f.toHom.code x) y t) :
    M.run s (f.invHom.code p) x (f.invHom.code y) (f.invHom.state t) := by
  simpa only [f.leftS,f.leftX] using f.invHom.run h

theorem serial (p q) :
    M.Serial p q (f.invHom.code (seq (f.toHom.code p) (f.toHom.code q))) := by
  intro s x z v
  rw [iff_run,f.rightX,RichLive.serial]
  constructor
  · rintro ⟨y,t,k,h⟩
    exact ⟨f.invHom.code y,f.invHom.state t,
      by simpa only [f.leftS,f.leftX] using f.invHom.run k,
      by simpa only [f.leftS,f.leftX] using f.invHom.run h⟩
  · rintro ⟨_,_,k,h⟩
    exact ⟨_,_,f.toHom.run k,f.toHom.run h⟩

def history (s : M.S) := (RichLive.log (f.toHom.state s)).map f.invHom.code

private theorem lookup {s p} {i : Nat} (h : (history f s)[i]? = some p) :
    (RichLive.log (f.toHom.state s))[i]? = some (f.toHom.code p) := by
  unfold history at h
  rw [List.getElem?_map] at h
  obtain ⟨_,k,rfl⟩ := Option.map_eq_some_iff.mp h
  rwa [f.rightX]

private theorem install (s p) :
    ∃ t, M.run s (f.invHom.code RichLive.push) p p t ∧ history f t = p :: history f s := by
  refine ⟨f.invHom.state (cell (f.toHom.code p) (f.toHom.state s)),?_,?_⟩
  · simpa only [f.leftX] using hit f (s := s) (x := p) (RichLive.push_ok _ _)
  · simp only [history,f.rightS,RichLive.log,List.map_cons,f.leftX]

def image : M.Image where
  log := history f
  empty := by rw [history,f.toHom.start]; rfl
  inspect i := by
    refine ⟨f.invHom.code (RichLive.reader i),?_⟩
    intro s p k x
    rw [iff_run,f.rightX]
    exact RichLive.reader_ok (lookup f k) _
  invoke i := by
    obtain ⟨d,h⟩ := RichLive.image.invoke i
    refine ⟨f.invHom.code d,?_⟩
    intro s p k x y u
    rw [iff_run,iff_run f s p x y u,f.rightX]
    exact h _ _ (lookup f k) _ _ _
  grow s p := by
    obtain ⟨t,r,h⟩ := install f s p
    exact ⟨_,_,_,r,h⟩

def strong : M.Strong where
  image := image f
  install := ⟨_,install f⟩
  build := by
    refine ⟨f.invHom.code RichLive.build,?_⟩
    intro s p k q
    refine ⟨_,?_,serial f p q⟩
    rw [iff_run,f.rightX,f.rightX]
    exact RichLive.build_ok (lookup f k) _
  execute := by
    obtain ⟨d,h⟩ := RichLive.strong.execute
    refine ⟨f.invHom.code d,?_⟩
    intro s x k p y u
    rw [iff_run,iff_run f s p x y u,f.rightX]
    exact h _ _ (lookup f k) _ _ _

theorem capable (h : Complete M) : M.Capable ∧ Nonempty M.Strong ∧ M.Evolves := by
  obtain ⟨u⟩ := UniversalIso.necessity h
  have closed : M.Closed := fun p q => ⟨_,serial u p q⟩
  refine ⟨⟨⟨u.invHom.code nil⟩,⟨u.invHom.code RichLive.diag,?_⟩,⟨image u⟩,closed⟩,
    ⟨strong u⟩,M.evolves_of_strong closed (strong u)⟩
  intro s p y v
  rw [iff_run,iff_run u s p p y v,u.rightX,RichLive.diag_iff]

end HarnessLisp.UniversalFeatures
