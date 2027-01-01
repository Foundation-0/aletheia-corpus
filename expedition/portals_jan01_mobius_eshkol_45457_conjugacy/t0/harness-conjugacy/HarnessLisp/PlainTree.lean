import Std

/-! Finite unlabelled binary trees for serializing data. -/
namespace HarnessLisp.RichTree

inductive X where
  | nil
  | cell (a b : X)
deriving DecidableEq, Repr

end HarnessLisp.RichTree
