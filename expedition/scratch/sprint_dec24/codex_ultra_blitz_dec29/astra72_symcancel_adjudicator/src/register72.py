"""Issue the CPU-validated design once. Later invocations only check the seal."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import run_gpu_bench72 as R
import symcancel72 as M


def plan():
    archive = R.read(M.ARCHIVE / "PREREGISTRATION.json")
    names = ["BRIEF_ASTRA72_SYMCANCEL_PREP.md", "VERIFICATION.json", "MUTATIONS.json",
             "R4_PARITY.json", "DRY_RUN.json"]
    names += ["src/" + p.name for p in sorted((M.ROOT/"src").iterdir()) if p.suffix in (".py", ".sh")]
    return {
        "study": "ASTRA-72 SYMCANCEL-PROV-GRAPH",
        "phase": "sealed CPU preparation before GPU test open",
        "schema": 1,
        "archive": M.MANIFEST,
        "preregistration70": M.REG70,
        "guard": M.sha(M.GUARD),
        "inputs": {name: M.sha(M.ROOT/name) for name in names},
        "encoder": archive["encoder"],
        "device": R.DEVICE,
        "seeds": archive["seeds"],
        "lengths": archive["lengths"],
        "calibration": False,
        "learned_parameters": 0,
        "extra_weight_bytes": 0,
        "ingest_nli_calls": 0,
        "examples": 0,
        "protocol": "Frozen offline BF16 model. No pointer refit, training, auxiliary weights, thresholds, temperatures, example selection, prompt search or held-out scalar adjustments. Replay sealed pointer tapes only.",
        "population": "648 short (3 x 216), 360 OOD (5 x 72), 72 DOC (36 matched pairs). Repeat DOC with both framed entries swapped in presentation. Independently scramble all original graphs. No filtering.",
        "prompts": M.PROMPTS,
        "class_order": list(M.ACTIONS),
        "letter_order": M.LETTERS,
        "class_to_letter_indices": M.C3,
        "order_and_label_bits": M.K4,
        "label_ids": R.read(M.ROOT/"DRY_RUN.json")["atomic_ids"],
        "arms": {
            M.S1: "Classify every distinct reachable edge in isolation. Center letter log probabilities within each row and average the three inverse-mapped scores. First semantic maximum. Replay at each key.",
            M.FIXED: "Use only the identity row from each same observed C3 orbit. Same argmax and replay. Paired lift against S1. No separate timing.",
            M.S2: "DOC only. Share S1 singleton decisions. At the sole competing key, use four prompts. Average signed A minus B with signs + - - +. Positive selects the first input edge. At zero choose the lexicographically smaller immutable edge. Score the winner separately and end to end.",
            M.S3: "Share S1 observations. Use S2 only for exactly two writes at the same key and same offset. Never override known chronology. No equal offsets on the frozen tapes.",
            M.NULL: "S1 on ASTRA-70 hash rotation of both endpoints and all provenance mentions. Query and target unchanged. No null-specific rejection rule."
        },
        "graph": "Parsed query only. Exact ASTRA-70 BFS, maximum 24 distinct reachable edges. Empty reads or missing hops return NONE. Mask previous sentence with '-' if absent or it emitted its own proposal. Unmodified edges. End offsets increase, writes replace, retractions clear the role, nonbinding has no effect. Equal-time writes precede retractions, first lexicographic write wins except S3 tie-break.",
        "diagnostic": "Each DOC trial gets independent original and reversed forwards. Exchange presentation positions, keeping frame, clause and t together. No true parent supplied. A correct flip requires two correct different full answers for consecutive trials of the same seed. Isolated acceptance counts any S1 WRITE on the draft, including an overwritten one, or S2 choosing it. Also report isolated final decoy and end-to-end decoy. Both orientations must agree on both final and isolated answers for both arms.",
        "scoring": "Same target matching as ASTRA-70, with parsed-query correctness additionally required for OOD. Keep archived baselines keyed by original stream. Edit+Stress is condition edit_stress. Use full vocabulary FP32 tied projection and FP64 logsumexp. Reduce stored log probabilities as exact rationals.",
        "batch": {"vocabulary": R.VOCAB, "projection_rows": R.CHUNK, "width": R.WIDTH,
                  "max_rows": R.BATCH, "padding": "Right zero padding within one query, causal last real token. No KV reuse. No cross-query batches."},
        "schedule": R.read(M.ROOT/"DRY_RUN.json")["schedule"],
        "measurement": "One synthetic 3-prompt warmup excluded from grid. S1 query span includes BFS, tokenization, scoring, synchronization and replay. All 72 queries at each OOD length including invalid reads. Exact per-length maximum allocated bytes. Tape restoration, setup, nulls, reversed diagnostics and pair scoring excluded from S1 timing. NVML board-only 5 ms requested polling and trapezoidal joules. Clean allocator before subprocess exit, device memory read after exit under guard. CPU replay must match logged scores, rows, timings and summaries before verdict.",
        "gates": R.metrics.GATES,
        "decision": "Pass only if all four gates hold. CPU readiness alone makes no GPU performance claim."
    }


def main():
    M.cpu_only()
    if R.REG.exists():
        R.check_lock()
        M.need(R.REG.read_bytes() == M.encode(plan()), "registration mismatch")
    else:
        M.need(not R.OUT.exists(), "already opened")
        R.receipt_checks()
        M.dump(R.REG, plan(), exclusive=True)
        lock = R.REG.with_suffix(".sha256")
        with lock.open("x") as dst:
            dst.write(f"{M.sha(R.REG)}  {R.REG.name}\n")
        R.REG.chmod(0o444)
        lock.chmod(0o444)
        R.check_lock()
    print(M.sha(R.REG))


if __name__ == "__main__":
    main()
