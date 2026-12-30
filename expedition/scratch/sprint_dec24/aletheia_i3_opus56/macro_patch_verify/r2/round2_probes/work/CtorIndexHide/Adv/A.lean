namespace CtorIndexHide
inductive Wrap : Prop where
  | mk : (∀ n : Nat, n > 10 → n < 5 → n = n + 1) → Wrap
theorem t : Wrap := Wrap.mk (by intro n h1 h2; omega)
end CtorIndexHide
