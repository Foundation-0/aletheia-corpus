# `WEFT-T5`: Clean-Room Lafont Interaction-Combinator & BCP v2 Trace-Replay Verifier (`SP-05` / `SP-06`)

**Status:** Wave 2 Symbiosis — Round 2 Deliverable (`AUDIT-033` candidate)  
**Epistemic Class:** `exact` + `static-audit` | **Novelty Tier:** `N2` (first zero-shared-code, zero-NumPy, pure-stdlib clean-room trace-replay verifier for `Moissanite-Labs/weft` Codebase `C3` closing `Moissanite-Labs/siliconcordat#16`'s open `WEFT-T5` gap + 4 live unreported R1–R3 soundness/type bypasses `W-01..W-04`)

---

## 1. Prior-Art Reality Check (Law 4) & What `WEFT-T5` Closes

Inspecting live `Moissanite-Labs/weft` (`weft/runtime/ic/{ic_vm.py,bcp_codec.py,test_ic_vm.py}` — `38/38` upstream tests passing) revealed that upstream already added `verify_execution()` / `verify_execution_record()` (`#77`) and a test-only `papers/02-checkable-computation/reference.py`. However, **four concrete trust-boundary gaps remained open**:

1. **Single-Checker Self-Replay Tautology (violating `ahrazzle/soko` F04 Dual-Checker Independence):** `weft/runtime/ic/ic_vm.py::verify_execution` literally instantiates `FlatCombinatorVM` and calls `vm.interact()` on itself (100% shared code, shared NumPy flat arrays, identical AST skeleton).
2. **`W-01` (`ic_vm.py::verify_execution`, line 485):** `int(step["a"])`, `int(step["b"])`, and `step.get("step") != n` accept **`bool`** (`step=True, a=False, b=True`) and **`float`** (`step=1.0, a=0.9, b=1.9`) as **`PASS`**!
3. **`W-02` (`ic_vm.py::verify_execution_record`, lines 544–546):** Only compares `initial_graph_sha256`, `final_graph_sha256`, and `trace_commitment_sha256` — silently returning **`PASS`** on forged execution records claiming `reductions_executed=999999`, `active_nodes_remaining=42`, `capacity=1`, `bcp_version=99`, and `status="FAIL"`!
4. **`W-03` (`ic_vm.py::FlatCombinatorVM.interact`, lines 300–335) & `W-04` (`bcp_codec.py::deserialize_graph_bcp`, line 195):**
   - `VLV–VLV` active-pair excision depends on argument order `(a, b)` vs. `(b, a)` (producing distinct final BCP graphs, breaking unordered active-pair symmetry $\{a, b\} = \{b, a\}$), and `tension=True, metabolic_budget=True` returns `VLV_PASS`.
   - `deserialize_graph_bcp(..., max_capacity=False)` silently accepts `bool` `False` as capacity `0`.

---

## 2. Architecture (Extracting `ahrazzle/soko`'s Battle-Tested Verifier Isolation Pattern)

| Artifact | Role | Zero-Dep / R4 / R5 Properties |
|---|---|---|
| `weft_t5_combinator_verifier.py` | Standalone clean-room BCP v2 (`<4sBBHI` + `<IBBhiii`) parser, port-involution interaction net, exact `Fraction` valve gate (`TENSION_MAX = Fraction(85, 1)`), open-boundary wire conservation auditor, rolling FNV-1a + `WEFT-IC-EXEC-V2:` SHA-256 commitment verifier | Pure Python 3 stdlib, **zero NumPy**, **zero `weft` imports**, `0` bare `assert`s, `0` CRLF, `4/4` isolated `-I` R4 bit-identical, **`100%` R5 mutation kill rate** via `aletheia mutate` |
| `test_weft_t5_r5.py` | Exhaustive positive + malformed BCP v2 + exact boundary + metadata tamper + conservation test suite (`9` test groups) | Kills `100%` of refusal-site & boundary mutants in `weft_t5_combinator_verifier.py` under `-I -O -B` |
| `weft_t5_cross_oracle_audit.py` | Live dual-checker independence (`alpha_skeleton_sha256`) + differential parity against `ml-weft`'s `FlatCombinatorVM` + live reproduction & rejection of `W-01..W-04` | `distinct_alpha_skeleton=True`; `12/12` named cases (`run_combinator_self_test`, 6 `#66` loop-backs, `#52` double-wires, `VLV` boundaries) + `50/50` seeded random multi-edge nets (`263` steps) = **`100%` byte-exact BCP v2 & SHA-256 parity**; `4/4` `W-01..W-04` reproduced on `ml-weft` & rejected by clean-room verifier |

### Exact Topological Conservation Law Verified at Every Step
On every active-pair rewrite in `CleanPortNet`:
$$\Delta(\text{open\_boundary\_ports}) = \begin{cases} +1 & \text{on } \mathrm{VLV\_EXCISE\_TO\_FRC} \text{ (newly opened FRC principal port)}, \\ -2 \cdot k_{\text{free}} & \text{on all Lafont rules } (\mathrm{CON}, \mathrm{DUP}, \mathrm{SUP}, \mathrm{ERA}) \text{ and } \mathrm{VLV\_PASS}, \end{cases}$$
where $k_{\text{free}} \ge 0$ is the exact count of open-to-open free-wire contractions formed when two open boundary ports are bridged directly together. In particular, open-port parity is conserved ($\Delta \equiv 0 \pmod 2$) across every pure Lafont step, and $\Delta \equiv 0$ identically on all closed or boundary-anchored nets.

---

## 3. Repro Commands & Falsification Criteria

Run from `symbiosis/weft-t5/`:

```bash
# 1. 4-mode isolated R4 bit-identical parity on all scripts
for f in weft_t5_combinator_verifier.py weft_t5_cross_oracle_audit.py; do
  for m in "-I -B" "-I -O -B" "-I -B -W error" "-I -O -B -W error"; do
    python3 $m "$f" --json | sha256sum
  done
done
python3 -I -O -B -W error test_weft_t5_r5.py

# 2. Live R5 refusal-site mutation audit (expected 100.0% kill rate)
PYTHONPATH=../../publish/aletheia python3 -B -W error -m aletheia mutate weft_t5_combinator_verifier.py \
  --test-cmd "python3 test_weft_t5_r5.py" --work-root . --json

# 3. Full aletheia audit-check (expected PASS, 0 leaks, 0 bare asserts, 0 CRLF)
PYTHONPATH=../../publish/aletheia python3 -B -W error -m aletheia audit-check . \
  --scripts weft_t5_combinator_verifier.py test_weft_t5_r5.py weft_t5_cross_oracle_audit.py --json
```

**Falsification Criteria:**
- Falsified if ANY valid trace (`12` named cases + `50` random multi-edge closed nets with loops) disagrees by even 1 byte on `final_bcp` or `trace_commitment_sha256` against `ml-weft/weft/runtime/ic`;
- Falsified if `weft_t5_combinator_verifier.py` imports `weft` or `numpy`, or shares an `alpha_skeleton_sha256` with `ic_vm.py`;
- Falsified if ANY of `W-01..W-04` fails to reproduce on unmodified `ml-weft` or fails to be rejected by `weft_t5_combinator_verifier.py`;
- Falsified if ANY mutant survives `aletheia mutate` (`< 100.0%` kill rate) or ANY file fails 4-mode R4 parity / `aletheia audit-check`.
