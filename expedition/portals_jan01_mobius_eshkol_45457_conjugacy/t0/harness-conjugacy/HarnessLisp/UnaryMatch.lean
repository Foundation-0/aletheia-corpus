import HarnessLisp.Unary
import HarnessLisp.DataIso

/-! Match the program indices while prescribing, uniformly in the
    interpreter descriptors, how arguments and results are translated. -/
namespace HarnessLisp.Unary
open DataFlow DataRoute RichTree RichTree.X

/-- A fixed extra parameter keeps every generated program above a chosen size. -/
def salted (A : Field) (salt : X) : Field where
  pack k p := A.pack k (cell salt p)
  payload x := r (A.payload x)
  extract k p := by rw [A.extract]; rfl
  room k p := Nat.le_trans (by simp) (A.room k (cell salt p))
  make := (Total.pair .fst (.pair (.lit salt) .snd)).comp A.make
  get := A.get.comp .snd

theorem salt_size (A : Field) (salt k p : X) :
    sizeOf salt < sizeOf ((salted A salt).pack k p) := by
  exact Nat.lt_of_lt_of_le (by simp; omega) (A.room k (cell salt p))

variable {U V : Graph} {A B : Field}

theorem hosts_salted (h : Hosts U A) (salt : X) : Hosts U (salted A salt) := by
  intro F hf
  have strip := Total.pair (Total.fst.comp .snd) .snd
  obtain ⟨k, rule⟩ := h _ (.comp (.total strip) hf)
  refine ⟨k, fun p x y => ?_⟩
  simpa only [salted, l, r, exists_eq_left'] using rule (cell salt p) x y

private theorem header (b : Hosts V B) (eu : Effective U)
    {i o : X → X → X} (ti : Uniform i) (to' : Uniform o) :
    ∃ k, ∀ d p x y, V (push B k d p) x y ↔
      ∃ z, U p (i d x) z ∧ o d z = y := by
  obtain ⟨E, te, run⟩ := eu
  have prep := Total.pair (Total.fst.comp .snd)
    ((Total.pair (Total.fst.comp .fst) .snd).comp ti)
  have out := (Total.pair .fst .snd).comp to'
  have work := Program.pair (.total (Total.fst.comp .fst)) (.comp (.total prep) te)
  obtain ⟨k, apply⟩ := b _ (.comp work (.total out))
  refine ⟨k, fun d p x y => ?_⟩
  rw [push, apply]
  simp only [l, r, exists_eq_left', run]
  constructor
  · rintro ⟨_, ⟨_, z, rfl, hz, rfl⟩, eq⟩
    exact ⟨z, hz, eq⟩
  · rintro ⟨z, hz, eq⟩
    exact ⟨_, ⟨_, z, rfl, hz, rfl⟩, eq⟩

/-- The selected edges translate program positions by go. Input and
    output may follow another pair of mutually inverse translations. -/
theorem twisted (eu : Effective U) (ev : Effective V) (a : Hosts U A) (b : Hosts V B)
    {f g : X → X → X} (tf : Uniform f) (tg : Uniform g)
    (lf : ∀ d x, g d (f d x) = x) (rf : ∀ d x, f d (g d x) = x) :
    ∃ d, ∀ p x y, U p x y ↔ V (go A B d p) (f d x) (f d y) := by
  obtain ⟨k, hk⟩ := header a ev tf tg
  obtain ⟨m, hm⟩ := header b eu tg tf
  let d := cell k m
  refine ⟨d, fun p x y => ?_⟩
  rcases edge A B d p with forward | reverse
  · rw [forward]
    change U p x y ↔ V (push B m d p) _ _
    rw [hm, lf]
    constructor
    · exact fun h => ⟨y, h, rfl⟩
    · rintro ⟨z, h, e⟩
      have q := congrArg (g d) e
      rw [lf, lf] at q
      exact q ▸ h
  · have eq : U p x y ↔ ∃ z, V (go A B d p) (f d x) z ∧ g d z = y :=
      (congrArg (fun q => U q x y) reverse).to_iff.trans (hk d (go A B d p) x y)
    rw [eq]
    constructor
    · rintro ⟨z, h, rfl⟩
      rwa [rf]
    · exact fun h => ⟨_, h, lf ..⟩

theorem matching (eu : Effective U) (ev : Effective V) (a : Hosts U A) (b : Hosts V B) :
    ∃ d, ∀ p x y, U p x y ↔ V (go A B d p) (go A B d x) (go A B d y) :=
  twisted eu ev a b (uniform_go A B) (uniform_back A B)
    (DataRoute.left A B) (DataRoute.right A B)

end HarnessLisp.Unary
