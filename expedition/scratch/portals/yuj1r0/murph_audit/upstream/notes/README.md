# Six research notes

These 39 pages preserve the original development of the problem. The proposal denoted by $\Psi_T$ in Note VI is now named the Hamilton Khaki Field Murph Conjecture at the base foundation. The current article introduces the robust version separately. For the current formulation and its assumptions, start with the [main README](../README.md) and the article it links. Page numbers below are local to each note.

| Note | PDF | Where to look | Source |
| --- | --- | --- | --- |
| I | [Can a machine prove what we cannot verify?](01-cross-system-proofs/01-cross-system-proofs.pdf) | pp. 1–2 separate checking a derivation from accepting its conclusion. pp. 3–5 compare public proof methods, oracles and private evidence. | [TeX](01-cross-system-proofs/01-cross-system-proofs.tex) |
| II | [When probabilities travel without their evidence](02-experimental-evidence/02-experimental-evidence.pdf) | p. 2 shows how two identical probability reports diverge after an audit. pp. 3–4 distinguish defining an update from proving its exact value. | [TeX](02-experimental-evidence/02-experimental-evidence.tex) |
| III | [The janitor and the compiler](03-janitor-and-compiler/03-janitor-and-compiler.pdf) | pp. 1–3 follow a fictional proof through a fire and an interrupted write. pp. 4–6 ask what the surviving evidence establishes. | [TeX](03-janitor-and-compiler/03-janitor-and-compiler.tex) |
| IV | [The green light and the distributed proof](04-green-light/04-green-light.pdf) | pp. 1–3 introduce the infinite test. pp. 4–6 give a relay. pp. 7–10 ask which theorem needed the blue dog. | [TeX](04-green-light/04-green-light.tex) |
| V | [Can a proof require the return trip?](05-return-trip/05-return-trip.pdf) | pp. 2–4 specify the circuit certificate and the conjecture $\Phi_T$. pp. 5–8 derive consequences and limits on provability. | [TeX](05-return-trip/05-return-trip.tex) |
| VI | [Who can establish the whole proof?](06-three-lamps/06-three-lamps.pdf) | pp. 1–4 prove the three-lamp separation. pp. 5–6 ask whether one finite example can resist all three pairs at once, in the conjecture $\Psi_T$. | [TeX](06-three-lamps/06-three-lamps.tex) |

The three-lamp theorem concerns which conclusions the specified groups can derive. The conjectures about shortest proofs remain unresolved here. The machine's announcement in Note III is part of a thought experiment.

## Rebuild a note

Use a recent TeX Live installation with pdfLaTeX, Charter, Latin Modern, microtype and TikZ. Run twice from the note's own directory to populate its PDF bookmarks. For example, from the repository root run

```sh
cd notes/06-three-lamps
pdflatex -halt-on-error 06-three-lamps.tex
pdflatex -halt-on-error 06-three-lamps.tex
```

Each directory includes a small `*-guide.pdf` for the page rules and progress marks. The TeX source can also render those elements on its own.
