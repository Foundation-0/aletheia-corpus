# Independent Verification of OpenAI's Cosmic Censorship Formalization

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25859188.svg)](https://doi.org/10.5281/zenodo.25859188)

**Anthony Vargo - Quantum Pineapple LLC**

## Objective

Independently reproduce the machine verification of OpenAI's
Lean formalization of the simultaneous failure of weak and
strong cosmic censorship in vacuum general relativity.

## Status

**Successful independent computational replay, January 1, 2027 UTC.** The
unmodified CosmicCensorship challenge was accepted by both Nanoda and Lean's
default kernel. Comparator returned exit code 0. This is a verification of
the supplied formal proof at the pinned revision, not a claim of a new
mathematical proof or independent expert review.

## Upstream source

- Repository: https://github.com/openai/math
- Commit: a2bbc6fd79ca59f967fa6599169d1e688ca75185
- Lean: v4.34.1
- Challenge: ComparatorChallenges/CosmicCensorship.json
- Paper: [Vacuum gravitational collapse I: Failure of weak and strong cosmic censorship in vacuum](https://www.alphaxiv.org/abs/2612.cosmic-censorship)

## Verification methodology

- Unmodified upstream proof and challenge.
- Pinned dependency revisions (59 packages; 27 upstream compatibility patches audited).
- Isolated, offline Linux virtual machine.
- Landlock-enforced sandboxing, with ABI 4 limitations documented in the report.
- Lean native kernel verification.
- Independent Nanoda kernel verification.
- Positive and negative verification controls.
- Preservation of execution logs and resource measurements.

## Verification environment

| Component | Specification |
|---|---|
| CPU | AMD Ryzen 9 7950X3D |
| Virtual CPUs | 28 |
| Guest memory | 47.85 GiB usable (50,000 MiB assigned) |
| Virtual disk | 100 GiB |
| Acceleration | KVM |
| Guest OS | Ubuntu 24.04.5 LTS / Linux 6.8.0-155 |
| Network | Disconnected, nonprivileged outer container |

## Results

| Metric | Result |
|---|---|
| Nanoda kernel | Accepted |
| Lean default kernel | Accepted |
| Comparator exit code | 0 |
| Wrapper exit code | 0 |
| Verification start | 2027-01-01 04:07:41 UTC |
| Verification end | 2027-01-01 05:24:38 UTC |
| Wall-clock verification time | 1h 16m 57s |
| CPU time | 13.805 CPU-hours |
| Maximum RSS (GNU time, not aggregate memory) | 21.22 GiB |
| Outer cgroup sampled high-water mark | 47.88 GiB |
| Guest shutdown | Clean; no reported OOM |

[Full report](reports/verification-report.md) · [Machine-readable results](reports/results.json) · [Full stdout](logs/verify-20270101T040741Z/stdout.txt) · [Full stderr](logs/verify-20270101T040741Z/stderr.txt) · [Timing](logs/verify-20270101T040741Z/time.txt)

Comparator's terminal output includes:

~~~text
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running Lean default kernel on solution.
Lean default kernel accepts the solution
Your solution is okay!
~~~

## Reproducing the experiment

Read [the reproduction procedure](scripts/README.md) before running any
scripts. Prepare a dedicated Linux/KVM guest, pin and audit all dependencies,
obtain the Mathlib cache and pass the offline positive and negative controls
without compiling the target. After review, use a fresh offline overlay to run
the unmodified challenge with both kernels enabled.

The launcher and guest wrapper, toolchain versions, source hashes, original
manifest, dependency audit and recorded resource samples are included. The
scripts preserve the original experiment's settings, not universal minimum
resource requirements. Disk and host memory commitment require substantial
headroom. A fresh distribution/toolchain rebuild can differ; investigate
hash or dependency drift rather than bypassing validation. The actual run
was performed once. Do not interpret this package as a guarantee of
bit-identical rebuilds or as evidence of a second run.

## Scope and limitations

This project concerns the computational reproducibility of
the published formal proof. It does not constitute an
independent mathematical derivation, a complete semantic
audit of the formal definitions, or a physical assessment
of the accompanying papers. Only the named CosmicCensorship
challenge was executed. The shared export/comparison infrastructure, host
and toolchain trust, Landlock ABI limitations, and memory measurement
definitions are discussed in the detailed report. No priority claim is made.

## Repository structure

- environment/ - Environment specifications, manifest, versions, source hashes, dependency audit and artifact provenance
- scripts/ - Reproduction and verification scripts
- logs/ - Complete target execution logs, readiness controls and resource records
- reports/ - Methodology, detailed findings and structured results
- SHA256SUMS - Integrity manifest for the reviewed files

Original, unsanitized evidence and private VM disks remain in a separate
verification workspace. This package excludes credentials and replaces the
personal host path in two metadata records with portable placeholders or
relative paths. See [artifact provenance](environment/artifact-provenance.json).

## AI assistance and retrospective check

The project was human-directed; ChatGPT (Metalbag) assisted with environment
preparation, verification execution and documentation. The reported kernel
decisions are recorded tool outputs. See the [disclosure in the report](reports/verification-report.md#ai-assistance-disclosure).

The [trusted challenge statement digest](environment/trusted-challenge-provenance.json)
was obtained retrospectively from the exact upstream commit, separate from
the original run-time input hashes. This distinction is documented in the report.

## Independence

This verification is conducted independently by Quantum
Pineapple LLC, without sponsorship or endorsement from OpenAI.
