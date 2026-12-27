# BatteryCert-Q Round 2 audit receipt

**Ready for PR review** as the contents of `deliverable/` under `[REDACTED_SECRET:private_org_ref]` at `studies/battery-cert-q/`. This is a local review on Python 3.14.8. No remote write, pull request or physical safety assessment was performed.

## Before and after

| Check | Original delivery, rerun | Hardened delivery |
| --- | --- | --- |
| Certificates and paired comparison | 5/5 and pass | 5/5 and pass |
| Distinct mutations killed | 147/147 | 231/231 in each mode |
| Mutation verdicts | 260 | 462 |
| False accepts, crashes, unexpected verdicts in each suite | 0, 0, 0 | 0, 0, 0 |
| Interpreter modes with identical JSON | 3/3 | 3/3 |
| Manifest entries verified | 11/11 | 12/12 |

The original suite reused the pinned verdict for proof edits and ran special cases once. Outside that suite, the old unpinned checker accepted a changed ambient floor, a weaker recovery claim, a missing sample, a duplicate sample, a negative rate lower bound and a zeroed checksum. These showed gaps in statement identity and metadata checks. They did not disprove the five original results.

## Changes

- **Binding.** Both paths require the complete reviewed cell, scenario, claims and ordered rate rows, plus fixed kind, version, constants and thresholds. Published filenames bind the kind even on explicit paths. A changed pin alone cannot authorize different data.

- **Diagnostic mode.** `--unbound` now skips trusted pins while keeping the literal contract and a self-consistency check on the supplied checksum. This tightens the old behaviour for edited statements. Mathematical and schema checks run before the literal comparison in that mode. Genuine unpinned reports still return exit 5.

- **Parsing and resource use.** Kept canonical ASCII rationals with 60 digits per part, decoded duplicate rejection, string-only leaves and the 4 MiB cap. Added limits on depth, structural characters, rate rows and accumulated time denominators. Common-grid upward duration sums avoid growing products of corridor denominators.

- **Enclosures.** Tightened strict peak inequalities, included the post-restoration barrier in the peak check and excluded premature tube crossings before the corridor takes over. Rate samples must be positive and unique. The prior checker already covered steps straddling the onset cutoff.

- **Generator.** It now takes the contiguous onset-free prefix, requires representable time steps and checks exponent reduction. Unresolved rates and exhausted corridor or firewall iterations fail explicitly. The regenerated files match all five originals byte for byte. All five statement pins are unchanged.

- **Tests.** The suite executes every case twice. For ordinary mutations the second run clears pins and raises an error on any digest call. Controls cover checksums, replaced pins, pairing, arithmetic sabotage, filenames and CLI exits. Rejections include bare and quoted numeric variants, signed zero, booleans, null, escaped nested duplicates, huge exponents and integers, and excessive nesting.

- **Documentation.** The proofs now give the rounding induction, interval derivatives, node transition argument, measurable-input comparison and strict first-contact argument. Removed claims of established damage, attainment of the peak bound or a unique critical duration. The model cannot decide those questions.

## Independent mathematics

No rounding or remainder sign defect was found. Positive Horner steps use directed integer quotients. The omitted tail starts at order 17 and subsequent ratios are at most 1/36. Positive squaring preserves order. Reciprocal endpoints reverse for negative arguments before the final rate snap. Neither implementation contained floating-point literals, floating-point calls, math imports or bare assertions.

`arithmetic_tests.py` checks both implementations against separate exact alternating sums at a fixed reduction of 1,024. It covered 35 control arguments and 41,872 distinct prefactor and exponent pairs. A separate interval evaluation replayed all 1,841 closed steps, including the containment test, Euler derivative signs and Taylor remainder. The checker imports no generator or test code.

An additional rational calculation in `work/audit2/independent.py` checked the derived bounds below. Upper bounds are rounded up and lower bounds down. The script and raw logs are local audit material outside the PR payload.

| Result | Independent bound |
| --- | --- |
| Fresh tangent peak | At most 359.81635543 K |
| Linear comparison's nonlinear trajectory | Onset by 67,455 s and runaway by 103,490.17678345 s |
| From 430 K with residual reactants, zero abuse and up to 8 W/K cooling | At least 0.09802935 K/s through runaway and 138.58042837 K/s at the final face |
| Safe basin recovery strip | Cooling at least 0.00720592 K/s |
| Through 4,741 s | At most 363.14531327 K, below 363.15 K. A node exceeds onset by 4,742 s |
| Through 7,440.5 s | Peak at most 420.85105134 K. Restored heating on the tested recovery intervals is at most -1.59792135 W |
| From 7,445.5 s | At most 646.89229429 s more to runaway |
| Baseline cell 2 | Onset by 115 s and runaway by 331.26485019 s |
| Design and stress cell 2 | At most 341.18944129 K and 356.56191984 K |
| Smallest strict slack across cells 2 to 4 | At least 0.00195541 K for design and 0.00348440 K for stress |

The two outage guarantees include their endpoints. The open gap is 5 s, about 0.067% of the lower endpoint. The 430 K result applies along the certified trajectory through 523.15 K. A temperature alone does not specify remaining chemical energy.

The firewall holds for **all nonnegative measurable release rates with integral at most 3.6 MJ**. The constant matrix comparison has a nonnegative exponential. Each convolution is bounded by the component peak times the released fraction of the budget. This needs no peak rate bound. Absolute continuity and strict ceiling slack rule out first contact. The baseline starts with a jump.

## Seal

The three invocations of `check_battery_certificate.py --all --json` used `-I -B`, `-I -O -B` and `-I -B -W error`. Direct byte comparisons agreed with each other and the original report. The SHA-256 is `ea2fbc5d30c65c066864230c2d4d103c5d84e03e21a436654de57ce2070363da`.

| Mutation verdict | Pinned | Unpinned |
| --- | ---: | ---: |
| Mathematical rejection | 47 | 135 |
| Schema rejection | 42 | 81 |
| Binding mismatch | 142 | 15 |

The manifest covers every regular file except itself. Its own SHA-256 is `34123d8da25f3974e5ea712580ff3c5bc7526775d7b9cc34370f00eb5609f576`. The file set passed `sha256sum -c SHA256SUMS` with no cache directories or bytecode. All three public Markdown files passed the requested path, punctuation and internal identifier sweep and the strict prose gate with duplicate checks, zero failures and zero warnings.

The remaining limits are the illustrative model, fixed outage data, conduction-only comparison and unresolved conductance range between 0.27 and 8 W/K. The checker and Python runtime remain trusted. This review does not establish formal correctness of the software.
