import AbcConjecture.Foundations.WittJets.LevelOperators.WittAction
import AbcConjecture.Foundations.WittJets.LevelOperators.Cancellation
import AbcConjecture.Foundations.WittJets.ExactJets.Exactness
import AbcConjecture.Foundations.WittJets.ExactJets.Words
import AbcConjecture.NumberFields.AllDegrees.SlopeLawStatements

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

variable {p : ℕ} [Fact p.Prime]

def rootLetter (D : ℕ) (t : Kb p) : Kb p := (iterateFrobeniusEquiv (Kb p) p D).symm t
def rootUnit (D : ℕ) (t : (Kb p)ˣ) : (Kb p)ˣ := Units.map (iterateFrobeniusEquiv (Kb p) p D).symm.toMonoidHom t

def TendsNear (p : ℕ) {L : Type} [RkLat L] (x : ℕ → Fil L) (y : Fil L) : Prop :=
  ∃ c : ℝ, ∀ᶠ D in atTop, Near (x D) y (c / (p : ℝ) ^ D)

abbrev WittVec (p : ℕ) [Fact p.Prime] : Type := ℕ →₀ Witt p
def WittVec.Unimodular (v : WittVec p) : Prop := ∃ l, IsUnit (v l)
def WittVec.Congr (n : ℕ) (v v' : WittVec p) : Prop := ∀ l, (p : Witt p) ^ n ∣ v l - v' l
def liftVec {m : ℕ} (a : AA p m) : WittVec p := a.mapRange (fun x => (x.val : Witt p)) (by simp)
def moveVec {m : ℕ} (g : FinitaryGLZModPow p m) (v : WittVec p) : WittVec p := v.sum fun l x => x • liftVec (g.1 (eA l))
def wordVec {m : ℕ} (u : List (AA p m × Kb p)) : WittVec p :=
  (u.map fun l => WittVector.teichmuller p l.2 • liftVec l.1).sum
def rootWord {m : ℕ} (D : ℕ) (u : List (AA p m × Kb p)) : List (AA p m × Kb p) := u.map fun l => (l.1, rootLetter D l.2)

section Abstract
variable {m : ℕ} {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} (X : ExactModuleSystem m Ω κ)

def OrbitCongr : Prop := ∀ u u' : List (AA p m × Kb p), (∀ l ∈ u, l.1 0 = 0) → (∀ l ∈ u', l.1 0 = 0) →
  (wordVec u).Congr (m + 1) (wordVec u') →
  ∃ c : ℝ, ∀ᶠ D in atTop, Near (X.pw D (rootWord D u)) (X.pw D (rootWord D u')) (c / (p : ℝ) ^ D)

def OrbitCauchy : Prop := ∀ u : List (AA p m × Kb p), ∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D,
  Near (X.pw D (rootWord D u)) (X.pw D' (rootWord D' u)) (c / (p : ℝ) ^ D)

structure OrbitPoints where
  pt : WittVec p → Ω.F
  word : ∀ (u : List (AA p m × Kb p)) w, (∀ l ∈ u, l.1 0 = 0) → (wordVec u).Congr (m + 1) w →
    TendsNear p (fun D => X.pw D (rootWord D u)) (pt w)
  move : ∀ (g : FinitaryGLZModPow p m) (w : WittVec p), w 0 = 0 → g.1 (eA 0) = eA 0 → mv g (hyp 1 0) = hyp 1 0 →
    X.a g • pt w = pt (moveVec g w)
  torus : ∀ a (t : (Kb p)ˣ) (w : WittVec p), a ≠ 0 → w 0 = 0 →
    TendsNear p (fun D => ofUnit ((X.nl a).tor p D (rootUnit D t)) • pt w)
      (pt (w.update a (WittVector.teichmuller p (t : Kb p) * w a)))

structure LinePoints extends OrbitPoints X where
  line : WittVec p → ℕ → Ω.F
  congr : ∀ (v v' : WittVec p) j, v 0 = 0 → v' 0 = 0 → v.Unimodular → j ≤ m + 1 → v.Congr (m + 1) v' →
    line v j = line v' j
  int : ∀ (a : AA p m) j, a 0 = 0 → IsUnimodularVector a → j ≤ m + 1 → line (liftVec a) j = X.ζ (ln a j)
  line_move : ∀ (g : FinitaryGLZModPow p m) (v : WittVec p) j, v 0 = 0 → v.Unimodular → j ≤ m + 1 → g.1 (eA 0) = eA 0 →
    mv g (hyp 1 0) = hyp 1 0 → X.a g • line v j = line (moveVec g v) j
  line_torus : ∀ a (t : (Kb p)ˣ) (v : WittVec p) j, a ≠ 0 → v 0 = 0 → v.Unimodular → j ≤ m + 1 →
    TendsNear p (fun D => ofUnit ((X.nl a).tor p D (rootUnit D t)) • line v j)
      (line (v.update a (WittVector.teichmuller p (t : Kb p) * v a)) j)
  swap : ∀ (g : FinitaryGLZModPow p m) (i : ℕ) (v : WittVec p) j, v 0 = 0 → v i = 0 → v.Unimodular → j ≤ m + 1 →
    (∀ l, g.1 (eA l) = eA (Equiv.swap 0 i l)) → X.a g • line v j = line v j
  lives : ∀ (v : WittVec p) j, v 0 = 0 → v.Unimodular → j ≤ m + 1 → X.Over {N | LivesOffFrameVector 1 0 N} (line v j)
  modular : ∀ (v : WittVec p) j, v 0 = 0 → v.Unimodular → j ≤ m + 1 →
    (line v j ⊞₂ X.ζ (ln (eA 0) (m + 1 - j))) ⊞₂ X.ζ (sp (eA 0)) = pt ((p : Witt p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (sp (eA 0))
end Abstract

def ForAllSystems (Q : ∀ {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ}, ExactModuleSystem m Ω κ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteLengthSystem.{0} (Kb p)) (κ : ℝ) (X : ExactModuleSystem m Ω κ), p ≠ 2 → Q X

def NearLimit : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : FiniteLengthSystem.{0} (Kb p)) (x : ℕ → M.F),
  ((∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D, Near (x D) (x D') (c / (p : ℝ) ^ D)) → ∃ y, TendsNear p x y) ∧
  (∀ y y', TendsNear p x y → TendsNear p x y' → y = y') ∧
  ∀ (y y' : M.F) (c : ℝ), M.mass = 1 → 0 ≤ c → Near y y' c → dist y y' ≤ c

def ElementaryWords : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (A : Type) [Fintype A] [DecidableEq A]
  (Q : Matrix A A (Witt p) → Prop), (∀ a b (c : ℤ), a ≠ b → Q (Matrix.transvection a b (c : Witt p))) →
  (∀ a (t : (Kb p)ˣ), Q (Matrix.diagonal (Function.update 1 a (WittVector.teichmuller p (t : Kb p))))) → Q 1 →
  (∀ g h, Q g → Q h → Q (g * h)) → (∀ g h, (∀ a b, (p : Witt p) ^ n ∣ g a b - h a b) → Q g → Q h) →
  (∀ a b (x : Witt p), a ≠ b → Q (Matrix.transvection a b x)) ∧ ∀ g, g.det = 1 → Q g

def FrameCompletion : Prop := ∀ (p : ℕ) [Fact p.Prime] (A σ : Type) [Fintype A] [DecidableEq A] [Fintype σ]
  (w : Matrix σ A (Witt p)), IsFrame w → ∃ (i : σ ↪ A) (g : Matrix (Option A) (Option A) (Witt p)), g.det = 1 ∧
    ∀ α, g (some (i α)) none = 0 ∧ ∀ l, g (some (i α)) (some l) = w α l

def OrbitPointsOf : Prop := NearLimit → ForAllSystems fun X => OrbitCongr X → OrbitCauchy X → Nonempty (OrbitPoints X)
def LinePointsOf : Prop := NearLimit → ElementaryWords → FrameCompletion →
  ForAllSystems fun X => Nonempty (OrbitPoints X) → Nonempty (LinePoints X)

section Rule
variable [NeZero p] {W : ResData p} {n : ℕ}

def scaleColumn {A σ : Type} [DecidableEq A] (l : A) (t : (Kb p)ˣ) (w : Matrix σ A (Witt p)) : Matrix σ A (Witt p) :=
  Matrix.of fun α k => if k = l then WittVector.teichmuller p (t : Kb p) * w α k else w α k

def IsTorusLevel (ζ : Comb W n) (ξ : CombOver W n) {A : Type} [Fintype A] [DecidableEq A] (Z : A → NameSampleSpace → ZMod (p ^ n))
    (l : A) (N : Lvl W.M) : Prop :=
  (∀ a, N.Keeps (ζ Z a)) ∧ ∀ {σ : Type} [Fintype σ] (w : Matrix σ A (Witt p)) a (t : (Kb p)ˣ), IsFrame w →
    TendsNear p (fun D => ofUnit (N.tor p D (rootUnit D t)) • ξ Z w a) (ξ Z (scaleColumn l t w) a)

structure IsTorusRule (ζ : Comb W n) (ξ : CombOver W n) : Prop where
  base : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) a, Unif (fun ω α => E α ω) →
    ξ E 1 a = ζ E a
  pull : ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → NameSampleSpace → ZMod (p ^ n)) (L : Matrix A A' ℤ) (w : Matrix σ A (Witt p)) a, Unif (fun ω α => Z α ω) →
    Unif (fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) → IsFrame w →
    ξ (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) w a = ξ Z (w * L.map (Int.cast : ℤ → Witt p)) a
  torusRuleEquivariant : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → NameSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (Witt p)) a
    (g : GG), Unif (fun ω α => Z α ω) → IsFrame w → g • ξ Z w a = ξ (fun α => variableMap₂ g (Z α)) w a
  congr : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → NameSampleSpace → ZMod (p ^ n)) (w w' : Matrix σ A (Witt p)) a,
    Unif (fun ω α => Z α ω) → IsFrame w → (∀ α l, (p : Witt p) ^ n ∣ w α l - w' α l) → ξ Z w a = ξ Z w' a
  torus : ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → NameSampleSpace → ZMod (p ^ n)) (l : A), Unif (fun ω α => Z α ω) →
    ∃ N, IsTorusLevel ζ ξ Z l N
  fresh : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (Z Z' : A → NameSampleSpace → ZMod (p ^ n)),
    Unif (fun ω α => Z α ω) → Unif (fun ω α => Z' α ω) → ∃ V : B → NameSampleSpace → ZMod (p ^ n),
      Unif (fun ω α => Sum.elim Z V α ω) ∧ Unif (fun ω α => Sum.elim Z' V α ω) ∧
      ∀ b, ∃ N, IsTorusLevel ζ ξ (Sum.elim Z V) (.inr b) N ∧ IsTorusLevel ζ ξ (Sum.elim Z' V) (.inr b) N
  shear : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) a (α γ : σ) (i : ℕ) (χ : ZMod (p ^ n)),
    α ≠ γ → Unif (fun ω α => E α ω) → (∀ k, lev (fun j => a (α, j)) (k + i) ≤ lev (fun j => a (γ, j)) k) →
    ζ (Function.update E α fun ω => E α ω + (p : ZMod (p ^ n)) ^ i * χ * E γ ω) a = ζ E a
end Rule

section System
variable [NeZero p] {W : ResData p} {D : Digits W} (S : Sys D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ)

def IsSystemRule (ξ : CombOver W (m + 1)) : Prop :=
  IsTorusRule (S.comb (gam U) (m + 1)) ξ ∧ ∀ (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] [DecidableEq A] (i : A ↪ ℕ) (l : A)
    (c : A → ZMod (p ^ (m + 1))), c l = 1 →
    ∃ N, IsTorusLevel (S.comb (gam U) (m + 1)) ξ
        (Function.update (fun k => fm ι (eA (i k) : AA p m)) l (fm ι (∑ k, c k • eA (i k) : AA p m))) l N ∧
      N.up = S.zM (gam U) lam ι (sp (∑ k, c k • eA (i k) : AA p m)) ∧ N.dn = S.zM (gam U) lam ι (hyp (1 : FinitaryGLZModPow p m) (i l))

def IsFullRule (ξ : CombOver W (m + 1)) : Prop :=
  IsSystemRule S U lam m ξ ∧ IsFrameRule (S.comb (gam U) (m + 1)) ξ (profileInnerProduct p (gam U) (gam U))

def OrdersAgree (ok : ∀ {A : Type}, (A → Witt p) → Prop) : Prop :=
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : CombOver W (m + 1)) (ξ' : CombOver W (o + 1)), IsFullRule S U lam m ξ →
    IsFullRule S U lam o ξ' → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → NameSampleSpace → ZMod (p ^ (m + 1)))
      (w : Matrix Unit A (Witt p)), Unif (fun ω α => Z α ω) → IsFrame w → ok (w ()) →
      ξ' (fun α ω => JetTheory.red p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) = ξ Z w (Pi.single ((), ⟨o, ho⟩) 1)

def IsLeaf {A : Type} (w : A → Witt p) : Prop := ∃ (a b : A) (c : ℕ) (t : Kb p), a ≠ b ∧ w a = 1 ∧
  w b = (p : Witt p) ^ c * WittVector.teichmuller p t ∧ ∀ k, k ≠ a → k ≠ b → w k = 0
end System

def ForAllDense (Q : ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {D : Digits W}, Sys D → Set ℝ → ℝ≥0 → ℕ → Prop) :
    Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResData p) [W.IsDense] (D : Digits W) (S : Sys D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ),
    IsOpen U → U ⊆ WindowInterval p → Ok p (gam U) lam → Q S U lam m

def LineRenaming : Prop := NearLimit → ForAllDense fun {p} _ _ {W} _ S U lam m =>
  ∀ (ι : ℕ ↪ ℕ) (Ω : FiniteLengthSystem.{0} (Kb p)) (κ : ℝ) (X : ExactModuleSystem m Ω κ) (φ : Ω.toPP.Hom W.M.toPP) (hφ : FiniteLengthSystem.PreservesLength φ)
    (Λ : LinePoints X) (h : GG) (g : FinitaryGLZModPow p m) (v : WittVec p) (j : ℕ),
    (∀ N, IsAdmissibleModule N → homFiltration hφ (X.ζ N) = S.zM (gam U) lam ι N) → v 0 = 0 → v.Unimodular → j ≤ m + 1 → g.1 (eA 0) = eA 0 →
    mv g (hyp 1 0) = hyp 1 0 → (∀ l, v l ≠ 0 → variableMap₂ h (fm ι (eA l : AA p m)) = fm ι (g.1 (eA l))) →
    h • homFiltration hφ (Λ.line v j) = homFiltration hφ (Λ.line (moveVec g v) j)

def SystemRuleOf : Prop := NearLimit → LineRenaming → (ForAllSystems fun X => Nonempty (LinePoints X)) →
  ForAllDense fun S U lam m => ∃ ξ, IsSystemRule S U lam m ξ

def ForAllRules (Q : ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {n : ℕ}, Comb W n → CombOver W n → ℝ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResData p) (n : ℕ) (ζ : Comb W n) (ξ : CombOver W n) (κ : ℝ), 0 < n → p ≠ 2 →
    Exact ζ κ → IsTorusRule ζ ξ → Q ζ ξ κ

def TransportOf : Prop := ElementaryWords → FrameCompletion → ForAllRules fun _ ξ _ => HasTransport ξ
def FrameLawsOf : Prop := NearLimit → ForAllRules fun ζ ξ κ => HasTransport ξ → IsFrameRule ζ ξ κ
def ModulusLawOf : Prop := NearLimit → ForAllRules fun ζ ξ κ => IsFrameRule ζ ξ κ → ∀ κ₁ l, IsZeta ζ κ κ₁ l → ModulusLaw ξ l
def LeafOrders : Prop := NearLimit → ForAllDense fun S U lam m => OrdersAgree S U lam m IsLeaf
def OrdersAgreeOf : Prop := ForAllDense fun S U lam m => OrdersAgree S U lam m IsLeaf → OrdersAgree S U lam m fun _ => True
def WittActionOf : Prop := ForAllDense fun {p} _ _ _ _ S U lam m => (∀ o, ∃ ξ', IsFullRule S U lam o ξ') →
  (OrdersAgree S U lam m fun _ => True) → ∀ ξ, IsFullRule S U lam m ξ →
    HasWittAction (S.comb (gam U) (m + 1)) ξ (profileInnerProduct p (gam U) (gam U))
def CurveLawOf : Prop := NearLimit → ForAllRules fun ζ ξ κ => HasTransport ξ → IsFrameRule ζ ξ κ → HasWittAction ζ ξ κ →
  CurveLaw ξ κ
def FibreLawOf : Prop := ForAllRules fun ζ ξ κ => IsFrameRule ζ ξ κ → CurveLaw ξ κ → FibreLaw ξ κ
def RuleInclusion : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResData p) (c : Core W) (n : ℕ) (ζ : Comb c.W' n)
  (ξ : CombOver c.W' n) (κ : ℝ), (IsTorusRule ζ ξ → IsTorusRule (incComb c ζ) fun Z w a => c.inc (ξ Z w a)) ∧
    (HasWittAction ζ ξ κ → HasWittAction (incComb c ζ) (fun Z w a => c.inc (ξ Z w a)) κ)
def SystemContinued : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResData p) (c : Core W) (D : Digits c.W') (S : Sys D)
  (U : Set ℝ) (lam : ℝ≥0) (m : ℕ), IsOpen U → U ⊆ WindowInterval p → Ok p (gam U) lam →
    ∃ ξ, Continued (incComb c (S.comb (gam U) (m + 1))) ξ (profileInnerProduct p (gam U) (gam U)) lam
def ExistsContinuedOf : Prop := SystemContinued → ExistsContinued

theorem systemContinued_of (lim : NearLimit) (words : ElementaryWords) (frame : FrameCompletion)
    (congr : ForAllSystems fun X => OrbitCongr X) (cauchy : ForAllSystems fun X => OrbitCauchy X) (orbit : OrbitPointsOf)
    (line : LinePointsOf) (ren : LineRenaming) (rule : SystemRuleOf) (transport : TransportOf) (laws : FrameLawsOf)
    (modulus : ModulusLawOf) (leaf : LeafOrders) (orders : OrdersAgreeOf) (action : WittActionOf) (curve : CurveLawOf)
    (fibre : FibreLawOf) (inc : RuleInclusion) : SystemContinued := by
  intro p _ _ W c D S U lam m hU hI ok
  have odd : p ≠ 2 := by have := S.p7; omega
  have lines : ForAllSystems fun X => Nonempty (LinePoints X) := fun p _ m Ω κ X h =>
    line lim words frame p m Ω κ X h (orbit lim p m Ω κ X h (congr p m Ω κ X h) (cauchy p m Ω κ X h))
  have full : ∀ o, ∃ ξ, IsFullRule S U lam o ξ := fun o => by
    obtain ⟨ξ, hξ⟩ := rule lim ren lines p c.W' D S U lam o hU hI ok
    have ex := S.exact hU hI ok (o + 1)
    exact ⟨ξ, hξ, laws lim p _ _ _ ξ _ o.succ_pos odd ex hξ.1 (transport words frame p _ _ _ ξ _ o.succ_pos odd ex hξ.1)⟩
  obtain ⟨ξ, hξ⟩ := full m
  have act : HasWittAction (S.comb (gam U) (m + 1)) ξ (profileInnerProduct p (gam U) (gam U)) :=
    action p c.W' D S U lam m hU hI ok full
      (orders p c.W' D S U lam m hU hI ok (leaf lim p c.W' D S U lam m hU hI ok)) ξ hξ
  have ex := (S.exact hU hI ok (m + 1)).inc c
  have rule' := (inc p W c _ _ ξ (profileInnerProduct p (gam U) (gam U))).1 hξ.1.1
  have act' : HasWittAction _ (fun Z w a => c.inc (ξ Z w a)) _ := (inc p W c _ _ ξ _).2 act
  have tr : HasTransport fun Z w a => c.inc (ξ Z w a) := transport words frame p _ _ _ _ _ m.succ_pos odd ex rule'
  have fr := laws lim p _ _ _ _ _ m.succ_pos odd ex rule' tr
  have cu : CurveLaw (fun Z w a => c.inc (ξ Z w a)) _ := curve lim p _ _ _ _ _ m.succ_pos odd ex rule' tr fr act'
  exact ⟨_, ex, fr, modulus lim p _ _ _ _ _ m.succ_pos odd ex rule' fr _ _ (isZeta_inc c (S.isZeta ok.pf ok.le)), cu,
    fibre p _ _ _ _ _ m.succ_pos odd ex rule' fr cu, tr, act'⟩

end AbcNumberFields.DegreeFree
