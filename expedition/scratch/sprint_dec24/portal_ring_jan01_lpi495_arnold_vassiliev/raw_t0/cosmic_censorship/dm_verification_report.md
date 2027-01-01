# Independent computational verification of the CosmicCensorship formalization

**Anthony Vargo · Quantum Pineapple LLC**  
**Verification date:** 2027-01-01 UTC  
**Outcome:** Accepted by both Lean and Nanoda, Comparator exit code 0.

## Abstract

We independently executed the published Comparator challenge for the joint failure of weak and strong cosmic censorship from the OpenAI math repository at commit a2bbc6fd79ca59f967fa6599169d1e688ca75185. The unmodified challenge and solution were evaluated inside a disconnected, nonprivileged Ubuntu virtual machine using the pinned Lean v4.34.1 toolchain, Comparator v4.34.0 source, Lean4Export, Landrun and Nanoda. Both kernels accepted the solution. The full measured invocation took 1 h 16 min 57 s wall time and 13.805 CPU-hours; GNU time recorded 21.22 GiB maximum resident set size. The outer launcher cgroup recorded a sampled high-water mark of 47.88 GiB. This experiment establishes a successful independent computational replay of the supplied formal proof, not a new mathematical derivation, semantic validation of its definitions or peer review of the accompanying manuscript.

## 1. Research question and scope

Can the unmodified main CosmicCensorship challenge be successfully checked by both the Lean native kernel and the independent Nanoda kernel in an independently prepared offline environment, with pinned dependencies and retained evidence?

This report covers exactly one challenge, not the remaining challenges listed in the upstream family 390 guide. It neither establishes the priority of this replay nor claims independent discovery of the proof. The paper, formalization and evaluation infrastructure are credited to their upstream authors. The work was conducted independently by Quantum Pineapple LLC without sponsorship or endorsement from OpenAI.

- Paper: [Vacuum gravitational collapse I: Failure of weak and strong cosmic censorship in vacuum](https://www.alphaxiv.org/abs/2612.cosmic-censorship).
- Pinned repository: [openai/math, a2bbc6fd79ca59f967fa6599169d1e688ca75185](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185).
- [Upstream methodology](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/ComparatorChallenges/README.md).
- [Exact challenge configuration](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/ComparatorChallenges/CosmicCensorship.json).
- [Exact solution source](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/MathematicalPhysics/VacuumCollapse/CosmicCensorship/CosmicCensorship.lean).
- [Upstream family guide](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/390.md).

The configured theorem is OAI.MathematicalPhysics.VacuumCollapse.CosmicCensorship.cosmicCensorship. The unchanged challenge asks Comparator to compare the formal statement and accepted solution, with permitted axioms propext, Quot.sound, Classical.choice and enable_nanoda=true.

## 2. Environment

| Component | Actual run |
|---|---|
| CPU | AMD Ryzen 9 7950X3D, 16 physical cores / 32 logical threads |
| Host | Windows 11 Pro; 63.15 GiB physical memory |
| WSL2 engine | 54 GB configured cap; Docker reports 56,855,666,688 bytes (52.95 GiB) and 32 logical CPUs |
| Guest | Ubuntu 24.04.5 LTS, Linux 6.8.0-155-generic x86_64 |
| Hypervisor | QEMU q35 with hardware KVM and host CPU model |
| Guest vCPUs | 28 |
| Guest memory | 50,000 MiB assigned; 50,178,968 KiB reported usable (47.85 GiB) |
| Guest storage | 100 GiB sparse QCOW2 overlay; 96 GiB root filesystem; initially 23 GiB used |
| Outer container | 52,048 MiB memory limit; 30 CPU quota; no published ports, network none, cap-drop ALL, no-new-privileges, nonprivileged |
| Guest swap | 0 |
| GPU | Not allocated |

The initial setup VM had 12 vCPUs, 22,000 MiB RAM and a 72 GiB sparse parent disk. A separate offline smoke VM first used 16 vCPUs and 22,000 MiB; after a controlled WSL2 memory resize the high-memory smoke VM used 16 vCPUs and 50,000 MiB. The final experiment increased the vCPU allocation to 28 after checking headroom. Distinct copy-on-write overlays retained the preparation baseline and smoke evidence. The baseline file length and modification time were unchanged after the run; this is not a post-run full-file hash of the virtual disk. The actual target overlay remained preserved separately.

### 2.1 Toolchain pins

| Component | Version or revision |
|---|---|
| Lean | v4.34.1; 5045d0056413266e57c625dcd7c365b10e377c52 |
| Lake | 5.0.0-src+5045d00 |
| Elan | 4.5.0 (36ddaff58) |
| Mathlib | d13f23b723b8a846827a245b89c10fc7d3f11612 |
| [Comparator](https://github.com/leanprover/comparator/tree/d03acab154d269c06e60e4de7e4cc85deebff94b) | v4.34.0 tag, d03acab154d269c06e60e4de7e4cc85deebff94b, built unmodified with Lean 4.34.1 |
| Lean4Export | 076e8e57707e813375e8f9da8bf989799ace9680 |
| [Landrun](https://github.com/Zouuup/landrun/tree/68b39a385e2fa545f3c1ff25cdece2e921e590c5) | 0.2.1, 68b39a385e2fa545f3c1ff25cdece2e921e590c5 |
| [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25) | 0.4.33, 7aa17cf6d5aca6a298db935f5a317076db2d1e25; Cargo.lock enforced |
| Go | 1.26.0 |
| Rust / Cargo | 1.95.0 / 1.95.0 |
There was no observed Comparator v4.34.1 source tag; v4.34.0 was built against the required Lean patch release. The pinned exporter checkout was verified. Exact binary hashes, guest package versions and checkout revisions are listed in [versions.txt](../environment/versions.txt). The Ubuntu image and launcher base image are pinned by hash in the preparation scripts. Dynamic apt repositories were not snapshot-pinned, so a future rebuild may differ at the binary level even when all source pins agree. Binary hashes are observations from this run, not a guarantee of identical future builds.

### 2.2 Source and dependency integrity

All 59 package revisions agreed with the original Lake manifest. The upstream preparation hooks applied 27 distributed compatibility patches; those patches reverse-checked and tracked differences were recorded per dependency. Unpatched dependencies had no recorded tracked modifications. A reverse patch check is evidence of patch presence, not by itself a proof that no other edits coexist in patched packages. The dependency audit was byte-identical after the repeated readiness check and final preflight. The original Lake manifest was byte-identical after lake update and revalidated before verification. Mathlib cache retrieval reported 8,908 files already decompressed. The root project .lake/build directory did not exist before invoking Comparator.

| Input | SHA-256 |
|---|---|
| lake-manifest.json | b0848e3682e0e50761a717d4ea92a40321db8d695a22d3790b3e8b8b13814168 |
| lean-toolchain | d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b |
| ComparatorChallenges/CosmicCensorship.json | 43137044625bbed6577c0fe4107ab93362f06ef72b0c8ba35a2ae69aab041bfd |
| OAI/MathematicalPhysics/VacuumCollapse/CosmicCensorship/CosmicCensorship.lean | 050de50a1923da6e082752af00c58d815f501da0514edc67b75934772205ddd6 |

See [pinned-sha256.txt](../environment/pinned-sha256.txt), [manifest](../environment/upstream-lake-manifest.json), [dependency audit](../environment/dependency-audit.json) and [preflight](../logs/launcher/verification-wrapper.log). Preflight verified the four inputs and four installed verifier binary hashes, clean tracked root source, dependency audit and absence of target build artifacts. The seven launch-time recorded script and audit hashes were rechecked against their retained originals after completion; all matched. The audit's lexical estimate of 4,295 reachable local solution modules (~2.41 million source lines) is not a compiler job count.

#### Retrospective trusted challenge statement identity (2027-01-01)

The trusted Comparator statement is separate from the challenge configuration JSON and the solution. After the original run, the exact upstream file [lean/ComparatorChallenges/CosmicCensorship.lean](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/ComparatorChallenges/CosmicCensorship.lean) was retrieved through the GitHub file API at the pinned commit. Base64 content was decoded to the original 21,027 bytes; the Git blob SHA-1 was independently checked using git hash-object --no-filters, matching the API's cf3685943d7321f8b0b54e896b60e8e67010342e. SHA-256, measured 2027-01-01 05:40:15 UTC:

~~~text
f2c0662bcf1575d9d0ee7d7fee1c4aae8c54fb11fece34499c82e7117b497807  lean/ComparatorChallenges/CosmicCensorship.lean
~~~

This is a **retrospective upstream-blob check**. Original preflight checked the pinned Git HEAD and a clean tracked diff, along with SHA-256 checks of the four inputs in the table above. The trusted challenge statement itself was not separately SHA-256 hashed during the original run, and its bytes were not subsequently extracted from the retained VM disk. Accordingly, the retrospective digest must not be represented as a contemporaneous in-guest hash or an independent later disk check. The original pinned-sha256.txt and raw verification records remain unchanged. See [trusted-challenge-provenance.json](../environment/trusted-challenge-provenance.json).

## 3. Isolation and controls

The initial WSL2 kernel exposed Landlock ABI 1, insufficient for the desired write restrictions, so the verifier used a dedicated Ubuntu 6.8 guest exposing ABI 4. The offline VM was booted inside a nonprivileged container with no network, no exposed ports, cap-drop ALL and no-new-privileges. KVM was the only passed-through device to the launcher, not to the guest. The guest did not mount host filesystems; the launcher bound only the dedicated verification workspace. QEMU user-mode networking used restrict=on, with SSH and QMP available only on launcher loopback. The verifier ran as an unprivileged guest user. The systemd user service set RestrictAddressFamilies=~AF_UNIX and NoNewPrivileges=yes. Landrun, Lean4Export and Nanoda were explicitly selected by path. The synthetic controls were distinct from the target proof.

| Readiness check | Result |
|---|---|
| Hardware acceleration | KVM API 12; empty VM creation succeeded |
| Landlock availability | ABI 4 |
| Landrun write isolation | Allowed write succeeded; attempted protected-file overwrite denied; contents unchanged |
| AF_UNIX socket creation | Rejected, errno 97 |
| Offline egress | Reserved documentation address unreachable; outer network isolated |
| First fresh high-memory positive fixture | Both kernels accepted; wall 2.13 s |
| Second fresh high-memory positive fixture | Both kernels accepted; wall 2.05 s |
| Unauthorized axiom negative fixture | Rejected, exit 1; wall 2.00 s |
| Input integrity / root target build absent | Passed |

The preparation logs record the first offline positive and negative controls, followed by repeated controls after the memory resize. Final execution checked the offline route and AF_UNIX restriction again. Comparator logs warn that ABI 4 does not provide newer device-ioctl, pathname UNIX, UDP and abstract UNIX/signal scoping restrictions. The offline VM/container and systemd AF_UNIX restriction mitigate network and UNIX socket egress; newer ABI features were not falsely claimed. No sandbox substitution or best-effort fallback was used. This setup does not demonstrate protection against arbitrary exploits in trusted components.

## 4. Experimental procedure and outcome

The published prerequisite sequence was run during connected preparation, with a manifest comparison stopping execution on unexpected pin drift. The first target invocation was inside the new offline overlay:

~~~sh
cd lean
lake env comparator ComparatorChallenges/CosmicCensorship.json
~~~

The wrapper captured UTC start/end, stdout, stderr, GNU time, exit codes and systemd accounting. It required exit zero plus both acceptance markers before classifying the result as a successful dual-kernel verification.

| Event | UTC |
|---|---|
| Host launch | 2027-01-01 04:06:58.424 |
| Guest preflight | 2027-01-01 04:07:22.476 |
| Actual challenge invocation | 2027-01-01 04:07:41 |
| Actual command completed | 2027-01-01 05:24:38 |
| Original evidence copied / guest shutdown completed | 2027-01-01 05:25:31.870 |

Challenge build: 8,924 Lake jobs completed. Solution build: 13,218 Lake jobs completed (including dependencies/cache; not a count of newly compiled modules). The challenge statement file emitted the expected sorry warning at line 730 during the challenge build; the solution was subsequently exported and verified. Its presence in the challenge build is distinct from acceptance of a solution using an unauthorized axiom. The preserved stdout records, in order:

~~~text
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running Lean default kernel on solution.
Lean default kernel accepts the solution
Your solution is okay!
~~~

| Outcome | Result |
|---|---|
| Nanoda kernel | Accepted |
| Lean default kernel | Accepted |
| Comparator invocation exit | 0 |
| GNU time exit status | 0 |
| Wrapper exit | 0 |
| Outer container final exit | 0, OOMKilled=false |
| Parent disk length and modification time | Unchanged |

The full proof stdout and stderr, including build warnings and verification output, are in [stdout.txt](../logs/verify-20270101T040741Z/stdout.txt) and [stderr.txt](../logs/verify-20270101T040741Z/stderr.txt). Evidence was copied before guest sync and ACPI/QMP shutdown. No rerun or other challenge was undertaken.

## 5. Resource utilization

| Measure | Observed |
|---|---:|
| Wall time, GNU time | 1:16:57 |
| User CPU seconds | 43,014.12 |
| System CPU seconds | 6,684.12 |
| Total CPU time | 49,698.24 s (13.805 CPU-hours) |
| Mean process-tree CPU utilization | 1,076% (GNU time; about 10.76 logical CPUs on average) |
| Maximum RSS, GNU time | 22,255,516 KiB (21.22 GiB) |
| Maximum observed outer cgroup high-water | 51,415,040,000 bytes (47.88 GiB) |
| Observed QEMU VmHWM | 49,702,096 KiB (47.40 GiB) |
| Maximum sampled cgroup memory.failcnt | 0 |
| Maximum sampled WSL resident set | 53,709,533,184 bytes (50.02 GiB) |
| Minimum sampled host available physical memory | 495,080 KiB (0.47 GiB) |
| Minimum sampled host free virtual memory/commit proxy | 345,816 KiB (0.33 GiB) |
| Minimum sampled host disk free | 63,790,022,656 bytes (59.41 GiB) |
| Guest swap, GNU time swaps | 0; 0 |
| Final overlay physical file length | 20,154,417,152 bytes (18.77 GiB) |

The outer cgroup high-water and QEMU RSS describe the launcher/guest reservation and residency, not the isolated proof process. GNU time reports maximum RSS, not aggregate concurrent memory. Systemd reported a 256 KiB memory peak inconsistent with GNU time; it is retained in stderr, but not treated as valid peak proof memory. Resource polling sampled host/guest approximately once per minute (77 records, including a terminal post-shutdown sample at 05:26:14.826 UTC) and cgroup/QEMU high-water approximately every 30 seconds (153 records, final sample at 05:25:08.716 UTC). Sampled minima/maxima do not establish unsampled extrema; the cgroup high-water is cumulative up to the last sample. Host disk free decreased as the sparse overlay expanded and WSL memory allocation grew; these quantities cannot be attributed solely to the proof. CPU usage was highly parallel in the solution build, then predominantly one busy core during the kernel stage. No memory limit failure or OOM event was recorded. Host physical and commit headroom became exceptionally tight; this was a successful configuration, not a recommended minimum.

See [GNU time](../logs/verify-20270101T040741Z/time.txt), [resource samples](../logs/launcher/resource-samples.jsonl), [high-water samples](../logs/launcher/launcher-highwater-samples.jsonl), and [final container state](../environment/container-final-state.json).

## 6. Interpretation and limitations

This is a single independent replay using the supplied formal statement, proof, standard permitted axiom list and verification infrastructure. Both kernels accepted the same exported solution, under the tested sandbox. The run therefore supplies evidence of computational reproducibility of this specific formalization at the stated commit.

It does not establish that every definition exactly represents the manuscript's intended physical meaning, that every companion theorem or paper was checked, that cosmic censorship fails in every formulation, or that the result has passed expert mathematical review. The export and comparison infrastructure is shared between the two kernels; their acceptance is not equivalent to two independent mathematical derivations. Toolchain provenance and hashes improve reproducibility but are not a proof of a completely trustworthy supply chain. Unverified outputs, dynamic distribution packages, approximate resource estimates, the ABI limitations and the baseline metadata-only check are explicitly retained. There is no priority or first-to-verify claim.

## 7. Reproduction and evidence handling

[Reproduction instructions](../scripts/README.md) give the preparation, isolated controls and explicitly authorized target run sequence. All copied scripts are preserved from the actual experiment; the supplementary setup-completion procedure and documentation are provided for a fresh workspace, but have not been rerun as a second target experiment. Rebuilding on a different machine may change binary hashes, timings, package resolution and resource use. Stop on any unexpected hash/manifest, axiom, isolation or toolchain mismatch rather than bypass the checks.
The [artifact provenance table](../environment/artifact-provenance.json) associates relative source paths with both original and reviewed SHA-256. Full target stdout, stderr, timing, outcome and retained smoke logs are byte-exact copies. The bound host path in container-hostconfig.json was replaced with a placeholder; absolute source paths in launch-input-hashes.csv are represented relative to the dedicated workspace. Original evidence, private credentials and virtual disks remain in the independent verification workspace; credentials and disk images are excluded from this publication package. No private host path or email is needed to reproduce the experiment.

## 8. Pre-publication integrity audit (2027-01-01)

This audit was performed after the experiment, before any publication. Windows Git on the verification host used core.autocrlf=true. The package contains a mixture of LF, CRLF and mixed-ending files, some of which are exact copies of original logs or scripts; normalization would compromise byte-level evidence checks. The repository-level .gitattributes explicitly disables text normalization, eol overrides, clean/smudge filters, ident expansion and working-tree encoding conversion across the entire hashed package. These are repository-local attributes, not modified global Git settings.

A disposable local clone of the existing repository was populated with the reviewed publication candidate and committed only inside that temporary audit repository, under an audit-only identity. Three fresh local clones used explicit core.autocrlf=true, false and input profiles. For each, the audit compared every SHA256SUMS entry to the actual checked-out bytes, compared every file (including SHA256SUMS itself) to the committed Git blob with git cat-file, checked effective file attributes, verified the tracked-file inventory, and required a clean worktree. All 70 manifest entries plus the manifest itself matched in all three profiles. The original publication repository's HEAD and index were not changed.

The 60 provenance records were rechecked against both the retained originals and the reviewed copies. All original and destination hashes matched. No original experimental files were changed. All 29 relative Markdown links, including the disclosure anchor, resolved correctly. A local pattern-based scan of UTF-8 candidate files and existing committed file contents found no credential material, known private contact addresses, or personal host filesystem paths. These checks are evidence of the applied audit, not a formal guarantee that all sensitive data can be detected. Git commit metadata is separate from the tracked-file scan and must be reviewed by the owner before release. The exact upstream challenge-statement digest in section 2.2 was separately obtained after the run.

## AI-assistance disclosure

Anthony Vargo directed the independent verification project, selected its scope and acceptance criteria, and authorized the computational execution. OpenAI ChatGPT (Metalbag) assisted with environment preparation, script creation, execution monitoring, evidence collection, analysis, drafting and packaging this report. The human investigator is responsible for reviewing the methods, evidence and final publication. The underlying acceptance is the recorded output of the pinned Comparator invoking Lean and Nanoda; AI-generated interpretation is not a substitute for those logs or specialist review. The upstream formalization was supplied by OpenAI, not authored or rederived in this project.

**Conclusion:** Both independent kernel checks accepted the pinned CosmicCensorship solution, with zero exit codes and preserved verification evidence. The appropriate scope of the claim is reproducibility of the supplied formal result, not proof of correspondence to the full scientific manuscript.
