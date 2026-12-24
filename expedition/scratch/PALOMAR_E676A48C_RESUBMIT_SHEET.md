# Palomar Resubmission Sheet: `dj51e8f50j8q` (Barba completion, dyadic extremal law)

Answers editorial review `c9a0dbf159b2caa0628603ab41b0672ea18e94ab203614dd94b0b5b950829a34` (3 non-blocking warnings).

| Field | Value |
|---|---|
| Repository | `Foundation-0/ground0` |
| Branch | `palomar/barba-dyadic` (fast-forward from `43484bf`) |
| Previous commit | `43484bf55bd1fd1a97160deeca0ad169d29e5027` |
| **New commit** | `67e05d5d583e1e95f3b1f5147106188f5a03dd71` |
| Project directory | `theorems/barba-completion-dyadic-extremal` |
| Comparator configuration | `theorems/barba-completion-dyadic-extremal/comparator.json` (unchanged) |
| Formalization metadata | `theorems/barba-completion-dyadic-extremal/formalization.yaml` |
| Existing Palomar ID | `dj51e8f50j8q` |
| Your relationship | I am a responsible author or maintainer of it |

Lean sources are byte-identical to `43484bf`; only `README.md`, `formalization.yaml` and one `SHA256SUMS` line changed.

How to resubmit: no public repair API was used. Open the submission status page for `e676a48c…` and enter the new commit plus the Notes below. If the page offers no repair action, file a new submission with these fields and put `dj51e8f50j8q` in Existing Palomar ID.

## Notes (one paragraph, copy verbatim)

```text
Pure Lean 4.36.0 (Init only, no dependencies, literal [] axioms) formalisation of the upper bound M(n) <= n + 1, canonical Barba completion, parity, column-Gram and score rigidity, exact two-sign uniqueness, the odd-square obstruction 2n + 1 = r^2, the dyadic law M(2^t) = 2^t for t >= 3, and the n = 4 boundary; these are the package's contribution and hold for every extremal frame whatever its origin. design_realizes formalises A. E. Brouwer's 1983 construction, recorded as a substantive "formalizes" source: its hypotheses are his inputs (C a conference matrix of order q + 1, W the (q + 1) x q sign core with distinct-row inner products -1, L the parallel-class labelling of an affine plane of order q), deleting one column of his Barba matrix of order 2q(q + 1) + 1 gives the packed frame, and sharpness comes from our upper bound; it is instantiated at q in {3, 7, 11, 19}. sharp_12 is a separate kernel-checked witness from the cyclic projective plane of order 3, because at q = 2 two length-2 sign rows have even inner product and cannot meet -1, so design_realizes applies only where its hypotheses hold. Ahraz Arifuddin chose the problem, directed scope and reviewed every result; the arguments and original Lean proofs were produced together in OpenAI Codex sessions (gpt-6.3-astra), Mistral Vibe ported them to Lean 4.36.0 modules and built the package, Gemini (Antigravity CLI) ran pre-submission audits, and Claude Opus 5.5 drafted this revision's text; correctness rests on the Lean kernel and independent checkers.
```

## Point-by-point response

**1. Relationship to Brouwer's construction.** Agreed, and the classification was wrong. Brouwer (1983) is now a `formalizes` source rather than `background`. Its note, the README's item 5 and the project description each map the hypotheses of `design_realizes` onto Brouwer's inputs. `hc_sign`/`hc_diag`/`hc_orth` define a conference matrix of order q + 1. `hw_sign`/`hw_gram`/`hw_sum` define the (q + 1) × q sign core with inner products −1 and row sums 1. `hl_val`/`hl_one` define the parallel-class labelling of an affine plane of order q. The same three places state that deleting one column of Brouwer's Barba matrix of order 2q(q + 1) + 1 gives the frame the theorem outputs. Sharpness comes from `upper`, not from the construction. The original-proof source entry now covers only the bound, completion, rigidity, uniqueness, odd-square, dyadic and n = 4 results. Those results do not depend on Brouwer.

**2. Provenance of `sharp_12`.** Agreed. The README (new item 6 and the theorem table) and the metadata alignment now describe `sharp_12` as a separate certified witness. Its proof never calls `design_realizes`. It takes the 13 translates of the difference set {0, 1, 3, 9} mod 13 (the cyclic projective plane of order 3), deletes one column, checks the 13 × 12 frame by kernel evaluation, and gets the matching bound from `upper`. At q = 2, `hw_gram` asks for length-2 sign rows with inner product −1, but such inner products lie in {−2, 0, 2}. The text now says `design_realizes` applies whenever its hypotheses hold, as it does at q ∈ {3, 7, 11, 19}.

**3. AI disclosure.** Agreed. The single unnamed `agent` entry is now four `automation.methods` entries, each naming its system and role. They were checked against commit history and local session logs:
- **OpenAI Codex (`gpt-6.3-astra`):** produced the mathematical arguments together with the original Lean proofs, under the author's direction. The arguments were not supplied to it in finished form.
- **Mistral Vibe:** port to Lean 4.36.0 modules and the Palomar package.
- **Gemini (Antigravity CLI):** repository descriptions and pre-submission audits.
- **Claude Opus 5.5:** drafted this revision's text.

The README carries the matching disclosure section. Ahraz Arifuddin's role is stated as problem choice, research direction, scope, and review of every statement and result. Correctness rests on the Lean kernel, `comparator`, `leanchecker --fresh` and the stdlib exact-arithmetic checkers.
