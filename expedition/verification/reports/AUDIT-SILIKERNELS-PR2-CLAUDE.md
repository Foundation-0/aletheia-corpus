# AUDIT-SILIKERNELS-PR2-CLAUDE: PR Diff, Build Hygiene, Public ABI & Claim Scope Review

- **Audit ID:** `AUDIT-SILIKERNELS-PR2-EXT` (`#3136` — Verifier 2)
- **Date (UTC):** `2026-11-25`
- **Target:** `publish/silikernels-su2-holonomy/` (`Moissanite-Labs/silikernels`, `isPrivate == false` verified, `HEAD == f18e90b6f5a0eb4db73dd71d35faed5daa58e9d4` vs `origin/main @ 34e0760`)
- **Provenance:** `claude 2.1.332 -p --strict-mcp-config --effort medium --tools "Read,Grep,Glob,Bash" --disallowedTools "Edit,Write,NotebookEdit" --permission-mode dontAsk`, strictly read-only (`0` writes, `0` GPU touch, `0` compiles), CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`), `SOP-11` zero-model-pollution prompt.
- **Final Verdict:** **`NEEDS_FIX`** (before pushing `Moissanite-Labs/silikernels` PR #2: remove internal track/document references `D1` in `su2_holonomy_scan_sm86.cu` + commit `5efd908`, and add `README.md` + `receipts/` coverage `D2` backing the `27/27` zero-spill claims).

---

## Verdict

**NEEDS_FIX**

The code and the build wiring look sound. The blockers are about what gets published: the diff names internal tracks and private documents, and nothing in `README.md` or `receipts/` backs the 27/27 zero-spill claim. Static inspection only (no compilation or GPU run was performed in this review, so the zero-spill and register numbers are verified separately).

## PR Diff, Build & Hygiene Review

**What passed**
- **Commits:** two commits, `5efd908` and `f18e90b`. Both have a `Signed-off-by:` trailer that matches the commit author.
- **Diff size:** `Makefile` (+5/-1) and `cuda/sm86/su2_holonomy_scan_sm86.cu` (+2074, new file).
- **Merge:** `git merge-tree --write-tree HEAD origin/main` gives tree `850996bc...` with `rc=0`, so there are no conflicts.
- **Artifacts:** 0 tracked `*.so`/`*.cubin`/`*.o`/`*.ptx`/weight files, and 0 tracked ELF files. `.gitignore` covers `build/`, `*.so`, `*.cubin`, `*.ptx`, `*.sass`.
- **Path leaks:** grepping the diff for unix home path prefixes, macOS user prefixes, the workspace directory name, username, and email domain found nothing.
- **New Makefile target:** `$(BUILD)/libsu2_holonomy_scan_sm86.so` builds with `$(NVCC) $(CUDA_FLAGS) --shared -Xcompiler -fPIC`. That is the right choice because the file has no `main()`; a plain executable link would fail. It follows the same pattern as `libqwen25_sm86_a16_engine.so`, is added to `CUDA_BINS`, and `clean` removes the `$(BUILD)` directory cleanly.

**Blocking**
- **D1 — Internal codenames and private document references in the public diff:**
  - `cuda/sm86/su2_holonomy_scan_sm86.cu:4`: `Track S114 (PREREG-S114-SILISPHERE-FUSED-ENTITY-V1)`
  - `:1456`: `(S110 #1 Winner)`
  - `:1458`: `Exact ABI matching S110_S111_SURGICAL_INTEGRATION.md §2.3 & beltrami.py!` points to documents that are not in this repo.
  - Kernels 7 & 8 header (~`:849`): `(H6c Confirmed!)`
  - The body of commit `5efd908` says `"HoloSphere / Track S114 kernel foundry"`.
  - Fix: remove these or replace them with public references, and reword the commit body before the PR.
- **D2 — The new kernels are missing from the README and receipts:**
  - `README.md` has 0 matches for `su2|holonomy|silisphere|holosphere`, so the kernel table does not list the new file.
  - `receipts/` has 0 files mentioning `su2|holonomy|S114`.
  - Yet both commit messages make zero-spill claims (`"9/9 kernels ... 0 bytes ..."`, `"27/27 0B-spill"`) with exact register and SMEM counts. The README says every kernel is `"backed by verified ... receipts"`, and right now that is not true for this file.
  - Fix: add a ptxas/SASS inspection receipt plus a README row, or soften the claims.

**Nits**
- **N1:** There is no `sm86` target and no short phony alias for the new library. Users must run `make cuda` or `make build/libsu2_holonomy_scan_sm86.so`.
- **N2:** These problems already exist on `origin/main` but affect anyone cloning the repo:
  - `check-zero-spill` is listed in `.PHONY` but has no rule, so running it fails.
  - `NVCC ?= /opt/cuda/bin/nvcc` is a distro-specific default (README line 47 documents the override).
  - The default `all` target also builds AVX-512 CPU targets with `-march=native`, which breaks `make` on machines without AVX-512.
- **N3:** The file uses `cuda_bf16.h` / `__nv_bfloat16`. Setting `ARCH` below `sm_80` will fail or degrade the build, and the Makefile does not guard against that.
- **N4:** No public header (`.h`) declares the C ABI, so `ctypes` or C++ users have to copy the signatures by hand.

## Public API, Numerics & Claim Calibration Review

**27-kernel count checks out structurally.** The file has 17 `__global__` definitions. Counting template instantiations gives 27:
- 9 V1 kernels
- 2 BF16 SLERP kernels
- `bhtd_{fwd,bwd}` x 4 variants (`f32`/`bf16` x exp/Cayley) = 8
- `cayley2x2_{fwd,bwd}` x 2 types = 4
- `hopf_s3_cayley2x2_{fwd,bwd}` x 2 types = 4

The spill numbers themselves are not receipted (see D2).

**Return codes are inconsistent.**
- Most entry points return `0` when the size is `<= 0` (e.g. `:1607`, `:1688`, `:1843`, `:1869`, `:1973`).
- The four SLERP entry points (`:1778`, `:1812`, `:1931`, `:1957`) return `-1` for `n_rows <= 0`, `d_model <= 0`, or `d_model % 4 != 0`. An empty batch is treated as an error here but not elsewhere.
- Everything else returns `cudaGetLastError()` cast to `int`. This contract is not documented anywhere.

**No null or alignment checks.**
- No entry point checks its required pointers, e.g. `raw_omega`, `u_out`, `codewords`, `scales`.
- Only the optional Q/K/V pointers are skipped when null (`:1045-1053`).
- FP32 entry points `reinterpret_cast` to `float4*`, which silently requires 16-byte-aligned buffers (e.g. `:1616-1622`, `:1849`).
- Fix: document the requirements, or add checks.

**Integer and grid limits.**
- `bsz * n_heads` is multiplied as `int` before the cast to `unsigned` (`:1871`, `:1895`), so it can overflow.
- `gy = ceil(n_blocks/4)` goes over the 65,535 grid-y limit when `n_blocks > 262,140`. The launch error is returned, but this limit is undocumented.

**SLERP "antipodal guard" depends on `eps` and on caller inputs.**
- The forward pass uses `rsqrtf(fmaxf(h2, eps*eps))` and `rsqrtf(fmaf(eps, eps, m2))` (`:669-670`, `:690`, BF16 at `:1276-1296`).
- The backward pass masks with `m_active` (`:773`, `:1380`).
- The header's `"non-antipodal acute-cone"` claim (`:19`) only holds if the caller keeps `alpha_scale < pi/2` (comment at `:646`: `"e.g. 0.45f * pi"`). Nothing enforces it.
- The mix is per channel, so `m = c*h_u + s*d_u` can still go to 0 when `d_u ~ -h_u` and `alpha ~ pi/4`, which is inside the allowed range. In that case only the `eps` floor helps, and the output is not unit-norm.
- `eps` is never validated. Passing `eps = 0` with a zero row gives `rsqrtf(0) = inf`, then `0*inf = NaN`.
- `grad_alpha_logit` uses `atomicAdd` and must be zeroed beforehand. This is stated only in the kernel comment (`:719`), not on the C ABI.

**`q_norm` (`:142-145`).**
- Defaults to `eps = 1e-6f` and is applied after every scan step (`:1032`, `:1035`). This corrects numerical drift as intended.
- Side effect: `u_out` is the renormalized path, not the raw product.
- A zero quaternion stays zero; it is not mapped to the identity.

**A16 dequant (`:916-956`, ABI `:1833`).**
- The masks `0xFFFF/0xAAAA/0xCCCC/0xF0F0/0xFF00` form a correct extended Hamming [16,11,4] syndrome.
- A codeword with a nonzero syndrome is only counted via `atomicAdd`. It is still dequantized, with no correction and no zeroing (`:941-955`).
- `syndrome_errors` is optional (`nullptr` is allowed) but is not reset, so the caller must zero it.
- Bit = 1 maps to `+scale`, bit = 0 to `-scale`. Output is `n_blocks*16` floats, 16-byte aligned.
- The ABI name `holosphere_siliquant_...` mixes the `holosphere_`/`silisphere_` prefixes; the exports use both inconsistently (nit).

**SMEM bank-conflict comment (`:963-965`) matches the code (across 8-thread `128 B` SMEM bus beats).**
- Forward, `sh_q[4][34]` of `float4` = 2,176 B. The row stride is 544 B, i.e. 8 banks mod 32. On the write `sh_q[f_local][t_local]` (`:1023`), each 8-thread group maps `f=0..3` to bank bases `0/8/16/24` and `t` to `+4`, hitting all 32 distinct banks. The read `sh_q[wid][lane]` (`:1027`) accesses consecutive `float4`s (4 `128 B` hardware beats per warp, 0 bank conflicts within each 8-thread beat).
- Backward, `[4][40]` `float` uses bank `8f + t`, covering `0..31`. That is 1,920 B for 3 arrays, as stated.

**Unsupported claims inside the source.**
- `:167` claims `"< 1e-7 err"` for `sincosf_nospill`.
- `:11`, `:617`, `:849`, `:912` claim `"0 B spills"`.
- No test, harness or receipt in the PR supports these yet (`D2`).

## Exact Commands / Inspections Performed

All runs had `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""` set. Nothing was written, compiled, or run on a GPU.

1. `git rev-parse HEAD origin/main`; `git log --format='%h %an <%ae>%n%B---' origin/main..HEAD`; `git diff --stat origin/main..HEAD`; `git merge-tree --write-tree HEAD origin/main`; `git ls-files` artifact/ELF check; `cat .gitignore`; `git diff origin/main..HEAD` leak grep; `cat Makefile`; `git diff origin/main..HEAD -- Makefile`.
2. `ls`; `ls -R receipts`; `grep` on `README.md` and `cuda/sm86/su2_holonomy_scan_sm86.cu` for internal tags, `int main`, `extern "C"`, and `__global__`; `wc -l`.
3. Read `cuda/sm86/su2_holonomy_scan_sm86.cu` lines `1-40`, `630-719`, `905-1059`, and `1585-2074`.
4. Targeted greps on `q_norm`, guards/`eps`/`rsqrtf`, `README.md`, `receipts/*`, and internal track/doc tags (`S11[0-9]|PREREG|SURGICAL|beltrami.py|Winner`).

---

## Delta Sign-Off (`AUDIT-SILIKERNELS-PR2-DELTA` — `publish/silikernels-su2-holonomy @ aebd87bf8b62`, `2026-11-25`)

- **Target:** `publish/silikernels-su2-holonomy/` (`feat/su2-holonomy-scan-sm86` @ `aebd87bf8b62d78002247c51ab360750b2365fec`, single public DCO commit onto `origin/main`, `4` files changed `+2,407/-3`, `Moissanite-Labs/silikernels` `isPrivate == false` verified)
- **Provenance:** `vibe 3.1.4 --model zai-glm-5-3 --trust --auto-approve --enabled-tools bash --enabled-tools read_file` (`session_id: 071487ee-2482-2df2-366e-7bf9d6abcdb0`, `outcome: finished`), strictly read-only (`29/29` pre/post SHA-256 `OK` verified, `0` repo/tmp/`/dev/shm` residuals), CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`, `nvcc` compile in auto-cleaned temp dir only — `0` GPU runtime), `SOP-11` zero-model-pollution prompt.
- **Delta Verdict:** **`VERIFIED`** (`0` defects, `0` blocking nits — **clear to push** `Moissanite-Labs/silikernels` PR #2).

### Verified Closure of `D1-D3` & Live Gates

| Gate | Outcome | Measured Receipt |
|---|---|---|
| Git, DCO, Scope & Cleanliness | **PASS** | `HEAD == aebd87bf8b62d78002247c51ab360750b2365fec`, `1` DCO commit (`Signed-off-by:`), `4` files (`Makefile`, `README.md`, `cuda/sm86/su2_holonomy_scan_sm86.cu` `+2,101`, `receipts/su2_holonomy_sm86_ptxas_receipt.json` `+297`), `merge-tree RC=0` (`2f2a7ba...`), `git status --short` empty pre/post, `29/29` SHAs unchanged |
| `D1` Public Scrub & Numerics/ABI | **PASS** | `0` internal tag hits (`S10x/S11x/PREREG/SURGICAL/beltrami.py/Winner/H6c/H14/AUDIT-`) across tree/diff/commit msg, `0` unix-home leaks, `ELF=0/PYC=0/WEIGHTS=0`; SLERP `m2 < 1e-3f` clamp (`:774, :1380`), `q_norm(0) -> (1,0,0,0)` (`:144`), `_valid_eps(eps)` (`:1598`), `int64_t` grid/`gy64 <= 65535LL` checks (`:1891, :1919`), consistent `0`/`-1` C ABI returns |
| `D2` Live `nvcc 13.4` + Receipt Parity | **PASS** | `/opt/cuda/bin/nvcc 13.4 V13.4.92` (`--shared -Xcompiler -fPIC` + `--ptx`): **`27/27` kernels `0 B stack / 0 B spill stores / 0 B spill loads`**, `ld.local=0, st.local=0`; `27/27` register/cmem/smem multiset matches `receipts/su2_holonomy_sm86_ptxas_receipt.json` (`b6232533...`, `source_sha256=8171710f...`) 1:1; `README.md` consistent |
| `D3` `Makefile` + Dual `audit-check` | **PASS** | `Makefile:77` literal `rm -rf ./build`; `aletheia audit-check . --strict-ancestors --safety-scan --json` **`PASS`** under BOTH `aletheia-fix-lean-gates-v2` and `aletheia-fast-mutate` (`files=29, safety_findings_count=0, leak_count=0, bare_assert_count=0, ancestor_permission_findings_count=0`) |

