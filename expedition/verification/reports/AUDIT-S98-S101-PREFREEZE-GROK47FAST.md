I'll audit both tracks read-only and cite exact defects against the reports, Lean theorems, and verifiers.

Both tracks are present. Next I’ll pull theorem statements, verifier gates, and the Rust canonicalizer for concrete mismatches.

Lean statements look thin against the reports. I’ll now check verifier gates and the canonicalizers for bypasses and edge-case bugs.

## Pre-freeze defect checklist

### 1. Tautological / overclaimed Lean vs `REPORT.md`

**S98** (`TrustBoundaryUnification.lean` vs `REPORT.md` §2–§5)

- **Thm 1** (`56:61`) is list-head inequality. It does not mention domain prefixes, SHA-256, or the three profiles `REPORT.md:26–29` calls “domain separation”.
- **Thm 3** (`81:84`) only scales numerators. No `k ≠ 0`, no positive denominators, no canonical pair. It does not prove the `mde#7` float-drift cure (`REPORT.md:31–33`).
- **Thm 4** (`86:91`) preserves cross-product order for `c > 0` only. Denominators may be ≤ 0, so this is not rational order (`1/1` vs `0/(-1)`: cross-product says `<`, rationals do not).
- **Thm 5** (`94:99`) is `d+n ≤ dMax+nMax` plus “no gap in `Nat`”. It does not pin `max_depth = 64` or `max_nodes = 4096`.
- **Thms 6–8** (`102:121`) are `Nat.add_eq_zero` and 6-way `Bool` conjunction (`rfl`/`decide`). They do not mention Lean syntax, a pre-gate, or six kernels. “Borromean unanimity” (`REPORT.md:116–118`) is conjunction.
- **Thm 9** (`124:152`) is `(s*d1)²+(s*d2)² = s²(d1²+d2²)`. No radius, no `s ≠ 0`, no scaled-norm `2 ≤ 4` from `REPORT.md:91`.
- **Thm 10** (`155:162`) is integer `0 < c ≤ b → 0 ≤ b-c < b`. The report’s Zeno case is `step_cost = 1/10` (`REPORT.md:92`). That rational is not an instance.
- **Thm 11** (`165:179`) shows `c ≤ 0` mints budget. It does not prove the reject path keeps `remaining_budget` unchanged (`REPORT.md:92`).
- **Thm 12** (`182:190`) defines weaver as `gross - upstream`, so conservation holds for every `upstream ≤ gross`. It does not pin `1844674407370955 + 10453154975102080` (`REPORT.md:93`).
- **Thm 13** (`193:197`) is `gOrth < floor → ¬(floor ≤ gOrth)`. `thr` and `gPar` are unused. Dust `3e-12` vs `1e-9` (`REPORT.md:94`) is absent.
- **Thm 15** (`211:216`) closes with `exact ⟨rfl, rfl, rfl⟩`. `permute4Lanes` (`15:16`) applies `f` per lane, so “3/4 untouched” is the definition. No ARX, no C source.
- **Thm 16** (`18:27`, `219:248`) has no self-carried flag. Python does (`s98_trust_boundary_oracle.py:819:832`). The report’s self-carried `4/4 → 0` (`REPORT.md:99`) is not a theorem. Tier 2 is exactly one miss (`pass+1 = total`), which equals “3/4” only when `total = 4`.
- **Thm 17** (`29:38`, `251:256`) skips `d = 0` (`33:33`) and returns `none` on `[d1,d2,0]` only because `d2` overflows (`254:254`). The trailing `0` is never judged. This does not prove “zero-dim rejected” (`REPORT.md:101`).
- **Thm 18** (`306:354`) is the cleared `b ≤ a` inequality. It does not assume `a,b > 0`, and it has no `L = 4` factor to `9/128` (`REPORT.md:102`).
- **Thm 19** (`357:365`): `natPow 2 62 < 4294967296 * 4294967296 * 8` is `2^62 < 2^67`. That atom is also true of products that still fit in `2^64`, so it is not a u64-overflow proof. `228 > 17 ∧ 24 ≥ 20` stays true for 21 attacks. `2^64 ≤ gross*1500` does not pin the royalty split. No `0x7F`, no domain string, no pass/err `1/4` and `242`.

**S101** (`CompilerAndLoomTomography.lean` vs `REPORT.md` §1–§5)

- **Thm 1** (`61:64`) is `u < u+1` on `Nat`. It does not constrain `Type : Type` or Girard (`REPORT.md:33`).
- **Thm 2** (`67:70`) is `k < k+u` for `u > 0`. The `13395/3861` ratio is not in the statement (`REPORT.md:31`).
- **Thm 3** (`73:76`) is `fuel < fuel+extra`. No checker, no `400_000_000` fuel (`REPORT.md:32`).
- **Thm 4** (`83:97`) proves `2^(k+1) = 2·2^k`. The comment says lanes are halved. No warp, no `SHFL.BFLY = 5`.
- **Thm 5** (`100:104`) adds `+ 0` and proves `0+0 = 0`. Spill and occupancy are not in the statement.
- **Thm 6** (`107:161`) is a real `Int` Hadamard identity. The type is `Int`, so int32 wrap is outside the proof. `x_i = 2^30` breaks the identity in int32. `max_abs = 28` (`REPORT.md:47`) is absent.
- **Thm 7** (`164:170`) proves `g*m ≤ 2097152 < 2147483647` (`2^31-1`). The report’s ceiling is `2^22` (`REPORT.md:61`).
- **Thm 8** (`173:176`) is `Int.add_assoc` / `add_comm`. That is not a 0-ULP or atomic-f32 claim (`REPORT.md:45–46`).
- **Thm 9** (`179:183`) drops to `span ≤ width ∧ guard ≤ width` given `span+guard ≤ width`. `522+64 ≤ 640` is not in this theorem.
- **Thms 10–14** (`190:222`) are `Nat` multiplication monotonicity under the caller’s hypotheses. They do not pin `12 µs`, `35 µs`, `1 µs`, `2592×`, `43008×`, `7560×`, or `125440×` (`REPORT.md:57–58`).
- **Thm 13** (`213:216`) is one-slab `S·B_pcie < S·B_gpu`. A ring of depth `⌈1783/60⌉ = 30` can hide that slab. “No ring depth hides” (`REPORT.md:20`, `60`) is stronger than the theorem.
- **Thm 15** (`225:228`) is `bCrit < bpw → bpw - bCrit > 0`. `325/171` does not occur (`REPORT.md:60`).
- **Thm 16** (`231:234`) is `a*c < b*b → a*c-b*b < 0` via `Int.sub_neg_of_lt`. Witness `1*1-2 = -1` (`269:269`) is not `det([[1,1,0],[1,1,1],[0,1,1]])`. Leading `det_2 = 0` and inertia `[2,1,0]` (`REPORT.md:63`) are not proved. `det_2 = 0` also falls outside a strict 2×2 Sylvester test.
- **Thm 17** (`237:248`) has no `mKill ≤ scale`. `Nat` subtraction saturates, so `mKill > scale` makes the product `0` and the `< scale²` bound holds vacuously. `7/10 → 1/50` (`35×`, `REPORT.md:64`) is not stated.
- **Thm 18** (`255:270`) pins LOC sums, `2^5 = 32`, Kulisch `522+64 ≤ 640`, and the three crossover byte counts. It does not pin `b_crit`, collapse ratios, `863/1024`, `15` ULP, `SHFL` count, or `10,737,418,240` MACs. `(48*32*16 = 24576) ≤ 65536` is 48 warps. Full `sm_86` occupancy is 64 warps (`64*512 = 32768`). The witness supports 75% occupancy, not the report’s 100% (`REPORT.md:46`).

**Same blob, two censuses.** `bend2/bendtt.lean` SHA `3e9b678d…` is `228` theorems in `REPORT.md:84` and `s98_trust_boundary_oracle.py:772`, and `227` in `track-s101-…/REPORT.md:15,32`. S101 also states `72` tactic warnings and `stderr = 0 B` on the same line (`REPORT.md:32`). Lean 4.36 warnings are stderr.

### 2. SEC / FR0 partial validation and R11 / `LEAN_PATH`

**S98 — reject code is unbound.** `verify_s98_trust_boundary.py:325–331` requires the independent parser to raise some `S98Error`, then accepts any non-empty `rejected_code` other than `"UNEXPECTED_ACCEPT"`. It never compares that string to the exception code. Re-signing a swapped code passes `secondary_audit_payload` (`566:574`) and `verify_certificate_dict(..., full_replay=False)` (`596:600`). FR1 catches it only at the oracle replay (`597:599`). `REPORT.md:165` says SEC, FR0, and FR1 have `0` bypasses.

**S98 — “independent” canon is a different parser.** `_independent_zone_canon` (`233:275`) calls `_validate_tree` (`102:129`), whose caps are `MAX_JSON_NODES = 16384` and `MAX_INT_BITS = 8192` (`45:47`), not zone-canon `4096` nodes (`s98_trust_boundary_oracle.py:55`). NUL is rejected at `122:123`. The oracle and Rust accept `\u0000` (`s98_trust_boundary_oracle.py:158–159,341–343`; `zone_canon_v1_ref.rs:145–147,396–397`). A 4097-node document is an oracle reject and an independent accept, so node-cap reject rows are not enforced. There is no node-cap reject vector (`s98_trust_boundary_oracle.py:420–433`).

**S98 — R11 hole the report calls closed.** `strip_lean4_comments_and_strings` (`531:581`) blanks every `"…"` body, including `s!"{sorry}"` / `f!"{sorry}"`. `scan_lean4_r10_plus` (`650:680`) then cannot see that `sorry`. The same scanner has no `bv_decide`, no `csimp` attribute (`511:511` is `extern|implemented_by|export|init|builtin_init`), and no non-`Init` import ban. S101 blocks all three (`verify_s101_compiler_loom.py:1252,1282,1587–1590`). `REPORT.md:79` calls this full R11.

**S98 scrub is real and narrow.** `_scrubbed_tool_env` (`623:625`) keeps only `PATH`, `HOME`, `TMPDIR`, `LANG`, `LC_ALL`, and both live tools use it (`653:658`, `702:728`). `PATH` and `TMPDIR` still come from the caller. An `elan` `lean` shim exec’d by absolute path can still follow that `PATH`.

**S101 — SEC and FR0 are inequality gates.** `full_replay=False` skips the oracle equality (`857:899`). The same predicates run for SEC:

- Bend census is `> 0` or `≥ 0`: theorem count, partials, `csimp`, fuel, both timings, catalog size (`544:596`). `tactic_warnings >= 0` (`586:586`) accepts every non-negative integer.
- SASS regs, `cmem`, instruction totals are `> 0`; atom/red/idp4a/ldg/iadd3/prmt/imad are `≥ 1` (`628:661`). `863/1024`, `15` ULP, `2` ULP, `max_abs = 28` are not pinned (`663:676`).
- Bandwidths need only `bw_pcie < bw_gpu` and a recomputed ratio (`712:718`). `1783/5` and `12` are not pinned. `b_crit > 0` (`720:720`). MACs are only `27B > 4B` (`726:727`). `det3 < 0` (`739:739`), not `-1`. Escape rates are any `0 < esc_s < esc_w ≤ 1` with `esc_r = esc_w/esc_s` (`745:747`).

`test_s101_r5.py:631–641` re-signs `proven_commons_catalog_repos = 41` and asserts FR0 returns PASS. The same value passes SEC via `576:596`.

**S101 — no environment scrub on any live tool.** These `subprocess.run` calls inherit the ambient environment, including `LEAN_PATH`, `LEAN_OPTS`, `LD_PRELOAD`, and `LD_LIBRARY_PATH`:

- `git show` `1134:1138`
- `ptxas` `1193:1199`
- `nvdisasm` `1209:1215`
- `lean --stdin` `1649:1656`

`REPORT.md:110` describes this as an R10+ kernel verification. There is no whitelist anywhere in this file.

**S101 — live PTX check is partial.** `verify_ptx_kernels_live` (`1224:1234`) checks spill `0`, register count, `cmem[0]`, `ATOMG.E.CAS`, `RED.E.ADD.F32`, and `IDP.4A.S8.S8` only. `SHFL.BFLY = 5`, `FADD = 5`, `IADD3`, `PRMT`, `IMAD`, `LDG.E.128`, `BSSY`/`BSYNC`/`YIELD`, and `sass_total` (`REPORT.md:45–47`) are not read from `nvdisasm`.

### 3. Canonicalization and Bend 2 / PTX / loom defects

**Zero-dim safetensors accepts, and skips alignment.** `check_strict_safetensors_dims` (`835:854`): a `0` sets `has_zero` and `continue`s (`844:846`); if nothing else overflows, the function returns `(True, 0)` (`850:851`) before the `% 8` check (`852:853`). `[0]` and `[0,4]` with `dtype_bits = 8` are accepted. `dtype_bits = 4`, `dims = [3,0]` is accepted even though `nbits = 12` is misaligned; `[3]` alone is rejected. The report’s `[0, 2^64]` reject (`s98_trust_boundary_oracle.py:896`, `REPORT.md:101`) is the `2^64 > 2^62/8` test (`847:848`), not a zero-dim rule. Lean `checkedProductBits` (`29:38`) skips zeros and returns `some (bits * nonzero dims)`, so a fitting `[1,0]` is `some 8` in Lean and `(True, 0)` in Python.

**Span order is erased.** `check_contiguous_spans` (`857:864`) sorts before the cursor walk. `[(20,48),(0,20)]` with `data_len = 48` fails an in-order cursor and passes after the sort. Lean `spansContiguous` (`40:45`) does not sort.

**DoS bounds do not bound bytes.** Both parsers count nodes and depth only (`s98_trust_boundary_oracle.py:220:231`; `zone_canon_v1_ref.rs:239:248`). One string node is unbounded (`s98_trust_boundary_oracle.py:108:166`; `zone_canon_v1_ref.rs:95:162`). Rust’s SHA-256 length is `(msg.len() as u64) * 8` (`487:487`), which wraps at `≥ 2^61` bytes and still prints `OK` (`580:585`).

**Invalid UTF-8 is not a `REJECT` line.** `read_to_string` failure exits `1` with stderr `ERR:STDIN_READ_FAILED` and empty stdout (`575:577`). The Python gate requires `returncode == 1` and stdout `startswith("REJECT ")` (`verify_s98_trust_boundary.py:734`).

**Bend 2 claims that the Lean file does not carry.** `13,395` vs `3,861`, `17` partials, one `@[csimp]`, `Type : Type`, and `FUEL = 400_000_000` (`REPORT.md:18,30–33`) are census fields. SEC treats them as `> 0` (`584:587`). Neither Lean theorem mentions `bendtt.lean`.

**Loom / PTX numbers that never become proof obligations.** `b_crit = 325/171`, gate residual `7/10 → 1/50`, inertia of `M = [[1,1,0],[1,1,1],[0,1,1]]`, and the opcode rows in `REPORT.md:45–47` are not theorems and are not exact SEC pins (`684:748`). Live `ptxas`/`nvdisasm` does not check the deterministic-kernel opcodes (`1224:1234`), and those processes inherit `LD_PRELOAD` (`1193:1215`).
