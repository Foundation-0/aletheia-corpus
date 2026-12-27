# Portal 828 MLC audit verdict

VERDICT: UNCONDITIONAL_FAITHFUL (SOURCE_AUDITED + ARCHIVED_PALOMAR_KERNEL_RECEIPTS)

PALOMAR-2026-12-25-000167 v1, source revision `1927e00ddc59c199d6968d699b3ab8f20c5e8296`.

- Both theorem statements match exactly between `Challenge.lean:15-20` and `Solution.lean:11-16` (`mandelbrot_locallyConnected` and `mandelbrot_locallyConnected_metric`).
- The static audit scanned 2,041 solution-side modules and reviewed 680 source dependency edges. It found 0 solution `sorry`, 0 custom axioms beyond `{propext, Quot.sound, Classical.choice}`, 5 `unsafe` hits (all Aesop rule annotations), and 19 `irreducible_def` declarations with bodies.

## Proof chain

- `Solution.lean:11-12,21` → `Main.lean:17-26` (`mlc_unconditional`) → `RzL.lean:29-31` → `WdH.lean:411-412` for bounded-satellite rigidity.
- All six inputs are traced through `RzL.lean:23-31` to `WdK.lean:560` (`Growth`), `FlQ.lean:17` (`StageEx`), `CtY.lean:35` (`CountGoal 53`), `NyB.lean:17` (`AL`), `Main.lean:17-23` (`WaveBd`), and `RzL.lean:23-26` (`PartB'`).
- `RzL.lean:31` combines rigidity with the reduction at `LyTop2.lean:20-29` → `BdE.lean:45-73,79-109` → `Shrink.lean:248,256,289` for itinerary uniqueness via small copies in the shrinking cases.

## T4 scope boundary

Law-4 local replay (`lake build` / `leanchecker --fresh`) remains pending on this laptop under `K-06` GPU exclusivity. Kernel trust rests on archived Palomar Registry `con-ron` and `nanoda` acceptance receipts together with the full static source audit (`audit.py` + `trace.py`). The receipts record exit 0 for both kernels, toolchain `611c117b`. [Workflow run 51768205400](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51768205400)

## Exact-operator seams

- `Foundation-0/math0` ↔ `Mandelbrot.lean:14,17` and `Solution.lean:11,15-20`. Fix `c : ℂ`, start at `0`, and iterate `f c z = z ^ 2 + c` for every `n : ℕ`. Membership is `Bornology.IsBounded` of the orbit range, equivalently `∃ C : ℝ, ∀ n : ℕ, ‖(f c)^[n] 0‖ ≤ C`.
- `[REDACTED_SECRET:private_org_ref]` ↔ `Solution.lean:11,15-16,21-31`. Use `LocallyConnectedSpace` on the subtype with its induced complex topology. For each `c ∈ S` and `ε > 0`, the metric target gives a connected `V` containing `c` and a `δ > 0` with `S ∩ B(c,δ) ⊆ V ⊆ S ∩ B(c,ε)`.
