import HarnessLisp.WidthCycle
import HarnessLisp.WidthRequests
import HarnessLisp.WidthUniversal

/-! A self-replacing program writes its successor and a whole request
    into the snapshot. Three successive calls pop the new controller,
    argument and program, leaving exactly the desired initial state.
    An external target or choice of stopping time is never supplied. -/
namespace HarnessLisp.Width
open Unmarked RichTree RichTree.X TreeOrder DataFlow

def unpack (z : X) : Query T := ⟨r (r z), l (r z), l z⟩

theorem safe (w : Requests) (z : X) :
    let q := unpack (w.good z)
    T.Succeeds q.s q.p q.x := by
  obtain ⟨s, p, x, y, t, e, h⟩ := w.safe z
  rw [e]
  exact ⟨y, t, h⟩

private def tag : X := cell nil nil

private def controller (h phase n : X) :=
  DataField.field.pack h (cell h (cell phase n))

/-- A total reindexing lets two machines share a schedule while
    enumerating independently chosen requests. -/
theorem driver (w : Requests) {f : X → X} (tf : Total f) :
    ∃ a b : Nat → X, (∀ i, Loads T (a i) (b i) (unpack (w.raw (f (enum i))))) ∧
      (∀ i, Loads T (b i) (a (i+1)) (unpack (w.good (f (enum i))))) ∧
      Function.Injective b := by
  -- Read a value and leave the remaining snapshot in place.
  obtain ⟨helper, pop⟩ := DataInternal.full UniversalIso.acceptable_T.2 _ (.total .fst)
  have take (x s : X) : T.run (cell x s) helper helper x s := (pop ..).mpr rfl
  -- The interpreter receives ((header,(phase,index)),(state,input)).
  have header := Total.fst.comp .fst
  have info := Total.fst.comp .snd
  have phase := info.comp .fst
  have n := info.comp .snd
  have advance := Total.test phase (.lit nil) (.pair (.lit tag) n)
    (.pair (.lit nil) (.comp n TreeOrder.step))
  have fresh := (Total.pair header (.pair header advance)).comp DataField.field.make
  have index := n.comp tf
  have job := Total.test phase (.lit nil) (index.comp w.raw_total) (index.comp w.good_total)
  have normalize := Total.pair .fst (.pair (.comp .snd .fst) (.comp .snd .snd))
  have write := Total.pair (.lit helper) (.pair fresh (job.comp normalize))
  obtain ⟨h, law⟩ := DataMain.universal _ (.total write)
  let a := fun i => controller h nil (enum i)
  let b := fun i => controller h tag (enum i)
  refine ⟨a, b, ?_, ?_, ?_⟩
  · intro i
    let q := unpack (w.raw (f (enum i)))
    refine ⟨helper, cell (b i) (triple q.s q.p q.x), triple q.s q.p q.x,
      cell q.p q.s, ?_, take .., take .., take ..⟩
    intro s x
    exact (law s (cell h (cell nil (enum i))) x _ _).mpr rfl
  · intro i
    let q := unpack (w.good (f (enum i)))
    refine ⟨helper, cell (a (i+1)) (triple q.s q.p q.x), triple q.s q.p q.x,
      cell q.p q.s, ?_, take .., take .., take ..⟩
    intro s x
    exact (law s (cell h (cell tag (enum i))) x _ _).mpr rfl
  · intro i j eq
    have data := congrArg DataField.field.payload eq
    simp only [b, controller, DataField.field.extract, X.cell.injEq, true_and] at data
    exact TreeOrder.injective data

/-- One seed, three registers, the same nine calls every cycle. -/
theorem upper : Feasible T 3 := by
  obtain ⟨w⟩ := requests
  obtain ⟨a, b, one, two, fresh⟩ := driver w .copy
  refine three one two fresh ?_ (fun i => safe w (enum i)) ?_
  · rintro ⟨s, p, x⟩
    obtain ⟨z, eq⟩ := w.expose s p x
    obtain ⟨n, rfl⟩ := TreeOrder.covers z
    exact ⟨n, congrArg unpack eq⟩
  · intro s p x y t hit
    obtain ⟨z, eq⟩ := w.cover s p x y t hit
    obtain ⟨n, rfl⟩ := TreeOrder.covers z
    exact ⟨n, congrArg unpack eq⟩

end HarnessLisp.Width
