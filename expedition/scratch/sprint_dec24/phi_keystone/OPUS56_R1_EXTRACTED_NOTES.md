# Opus 5.6 Round 1 Extracted Notes (pre-timeout)

I'll start with the primary sources before computing anything.

---

I'll check three literature facts so the Law-4 N0 labels are accurate, rather than relying on memory.

---

The Lean notes say `grind` handles nonlinear `Int` identities. I'll check which axioms it pulls in before relying on it.

---

`grind` brings in `Classical.choice`, so I won't use it. Distributing with `simp only` and then calling `omega` stays within `[propext, Quot.sound]`. Next I'm writing the verifier.
