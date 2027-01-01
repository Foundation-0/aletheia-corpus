import HarnessLisp.PlainTree

namespace HarnessLisp.Flattening
open RichTree RichTree.X

/-- A fixed bijective coding of pairs. No effectiveness assumption is needed. -/
structure Pairing where
  encode : X × X → X
  decode : X → X × X
  left : ∀ z, decode (encode z) = z
  right : ∀ x, encode (decode x) = x

private def unary : X → Bool
  | nil => true
  | cell nil t => unary t
  | cell (cell _ _) _ => false

private def children : X → X × X
  | nil => (nil, nil)
  | cell a b => (a, b)

private def pack (p : X × X) : X :=
  if unary (cell p.1 p.2) then p.2 else cell p.1 p.2

private def unpack (x : X) : X × X :=
  if unary x then (nil, x) else children x

/-- Ordinary pairing misses the empty tree. Shorten each nonempty unary
    chain by one node, leaving every other pair unchanged. -/
def standard : Pairing where
  encode := pack
  decode := unpack
  left := by
    rintro ⟨x, y⟩
    cases x with
    | nil => cases h : unary y <;> simp [pack, unpack, unary, h, children]
    | cell a b => rfl
  right := by
    intro x
    cases x with
    | nil => rfl
    | cell a b => cases h : unary (cell a b) <;> simp [unpack, pack, h, children, unary]

end HarnessLisp.Flattening
