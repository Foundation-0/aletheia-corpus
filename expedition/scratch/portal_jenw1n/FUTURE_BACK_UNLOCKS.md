# Future-back experiments · JENW1N

The desired end state is a small independently checkable witness that explains both success and failure. Work backward from what a verifier needs to reject a superficially similar false claim. All three proposals use local CPU work, public data and zero paid calls. The priorities are relative value/cost judgments for this queue, not measured runtimes. The [initial certificate](PORTAL_JENW1N_CERT.json) is the comparison baseline.

## 1 · EXP-LPI119-PARITY · 12/1

**End state.** Given integer presentation matrices and \(j\), return either an element of \(K\cap 2A\) outside \(mA\), or a minimum binary matrix with a rank certificate. Store the basis, its lifted representatives and independent separating characters. The full parity quotient in [Transfer.lean](https://github.com/JENW1N/signed-ray-class-fields-lean/blob/59e7c7ed8c97abba452c1425e6dbe2067176db65/SignedRay/Transfer.lean#L71-L91) is the reference.

**Next experiment.** Compute \(j^{-1}(nB)\) by integer presentations and Smith normal form, then reduce its generators modulo two. Test non-coordinate kernels on \(C_4^3,C_8\times C_4,C_{12}\times C_2\) at 4, 8 and 16. Compare to direct character enumeration on the tractable cases. Replace a separating bit by an already observed bit at unchanged width, and overstate the target exponent. Reject on a single coverage, feasibility or minimality mismatch. A finite proof can be drafted without compilation. No claim of effective number-field construction follows.

## 2 · EXP-LPI119-DUAL · 10/1

**End state.** Every certificate has an explicit equality-to-inequality conversion, a witness of strict separation and an explanation of eliminated coefficients.

**Next experiment.** Encode the 27 one-slot replacements first, then the remaining 2,234 pairs with no empty type. Map to the S154 free-variable Farkas form. Compare acceptance and margin sign with direct type tests. Keep the same profile and support size but move the negative coefficient to a populated type. Include a zero-margin witness and a transposed incidence block. Reject if an invalid witness passes or a valid translated one fails. Case 247 distinguishes a prefix-aware checker from a total-only one. The 44 saved nonzeros do not by themselves imply a byte or runtime reduction.

## 3 · EXP-LPI119-REPLAY · 8/1

**End state.** A read-only preflight distinguishes source mismatch, line-ending variants, missing guards, bad solver evidence and incorrect math.

**Next experiment.** Compare the [pinned tree](https://github.com/JENW1N/zarankiewicz-13x15-certificates/tree/10385847932cd2b61e25cb4e7d039633d108455b) to [release v1](https://github.com/JENW1N/zarankiewicz-13x15-certificates/releases/tag/v1) using separate byte manifests. Preserve raw SHA-256 identity. Label CRLF differences separately. Mutate one digit in each text variant, delete an extension key, and pair a checker exit of zero with missing success text. Use explicit runtime guards. Reject any permissive result across optimization modes or normalization that hides a content mutation. Initial expectations are 90 release matches, 51 direct tree matches and 39 exact newline differences. Hold all upstream work pending explicit PI approval.

## Dispatch and boundaries

Use local Codex CLI for finite mathematics and independent Python for the checkers. From the dossier, replay the existing baseline with

```sh
python3 -I -B verify_portal_jenw1n.py
python3 -I -O -B verify_portal_jenw1n.py
python3 -I -B -W error verify_portal_jenw1n.py
sha256sum -c SHA256SUMS
```

The program consumes only the two adjacent public CC BY 4.0 data fixtures, imports no project code, and emits the deterministic certificate and checksum manifest. [Independent run log](ISOLATED_RUNS.txt) also records ancillary source scans and metadata checks. The CPU SAT and Fermat passes were run separately once to completion on disposable inputs. Future Lean builds or heavy GPU runs require a resource-guarded host with at least 12 GiB available under this directive. Inference in the vision prototype and Ohmlet generation is excluded from the pure-math route. No GPU, public contribution or paid work is queued here.
