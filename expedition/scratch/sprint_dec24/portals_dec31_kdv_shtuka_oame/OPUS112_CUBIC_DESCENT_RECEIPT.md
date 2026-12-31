# OPUS112 · Cubic descent audit

**Verdict** — No fatal gap or counterexample to Theorems I–III found in the reviewed arguments.
I checks out on the cited inputs. II uses its full-line-group case. III also needs elliptic 3-primary finiteness.
The review checks the pinned statements and mathematical interfaces. It does not rebuild the Lean proofs.

- (17)–(19) use characteristic-zero parameter inertia. The first sheet needs an all-directions pointing and the second an inertia-fixed arithmetic lift.
- The cover x³ = t shows why a root change alone fails. Primes 2, 3 and bad models receive separate local treatment.
- (29) retains one relation on thirds. The central minus excludes new relations over the division field.
- (33)–(39) require opposite signed connecting ranks and renewed ray and Frobenius choices for each current Selmer basis.
- Appendix D accounts for infinity, cone directions, plane rank zero, nine nodes and the order of the local quantifiers.
- The decision result gives a recursive rational height bound with no practical estimate or general affine integer decision.

Exact checks include Cassels–Guy and a second diagonal surface, lifts through p¹⁰ at 2, 3, 5, 7 and the 51,840-element Weyl group.
The split Fermat surface has no off-line points over F₇ or F₁₃. The F₁₉ chart checks all seven secant frame coordinates.
All three modes exited 0 with empty stderr and byte-identical stdout. PYCACHE=0.
Stdout SHA-256 `20c706e1badf9186b5c0f40a2af69cbd5d63283194bdc255362a318697fe33d4`.

[Full report](opus112_glazer_cubic_audit/OPUS112_CUBIC_DESCENT_AUDIT_REPORT.md) · [Standalone verifier](opus112_glazer_cubic_audit/verify_cubic_descent_audit.py)
