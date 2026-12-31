"""Issue a single CPU-qualified registration, or verify an existing seal."""
import sys
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parent))
import run_gpu_bench74 as R
import symcancel74 as M
import dev74


def plan():
    archive = R.read(M.ARCHIVE/"PREREGISTRATION.json")
    dry = R.read(M.ROOT/"DRY_RUN.json")
    M.need(dry["status"]=="PASS" and dry["mode"]=="CPU_ONLY" and dry["trace_replay"] and
           dry["coverage"]["original_queries"]==1080 and not dry["hardware_measured"],"dry receipt")
    names = ["BRIEF_ASTRA74_MARGIN_K4.md","DEV74.json","VERIFICATION.json","MUTATIONS.json",
             "R4_PARITY.json","DRY_RUN.json"]
    names += ["src/"+p.name for p in sorted((M.ROOT/"src").iterdir()) if p.suffix in (".py",".sh")]
    return dict(
        study="ASTRA-74",schema=1,phase="CPU prepared before one guarded test open",
        archive=M.MANIFEST,preregistration70=M.REG70,diagnostic72=M.OLD_MANIFEST,
        guard=M.sha(M.GUARD),inputs={k:M.sha(M.ROOT/k) for k in names},
        encoder=archive["encoder"],device=R.DEVICE,seeds=archive["seeds"],lengths=archive["lengths"],
        learned_parameters=0,extra_weight_bytes=0,ingest_nli_calls=0,
        calibration=dev74.validate(),dev="48 independent CPU FP32 singletons with unique synthetic names. Select only on these 48. No test-derived threshold, model, prompt or arm search. No post-open retuning.",
        primary=M.PRIMARY,
        arms={
            M.FIXED:"Identity only. Replay every reachable edge.",
            M.ISO:"Centered inverse-mapped three-row cyclic average on every edge.",
            M.LN:"Use identity iff margin strictly exceeds ln(2), compared by rational atanh series bounds.",
            M.CAL:"Use identity iff margin strictly exceeds the locked dev threshold.",
            M.PRIMARY:"Compare all unordered pairs within every reachable key before any unary filtering. Select maximal sum of signed K4 contrasts, then latest timestamp, then lexicographically least edge. Apply the dev gate to each singleton or winner. Suppress losers. Winners may write, retract or be nonbinding. No resurrection of losing writes."
        },
        graph="Original six-field ASTRA-70 edges, masked previous proposal. Exact BFS on parsed query up to 24 distinct edges. Replay increasing time, role-wide retraction, ignore nonbinding. Stop at missing hop. No suite or annotation input to adjudication.",
        k4="Signed A minus B logits, mean over order and label swap, signs + - - +. Each timestamp travels with its evidence. Award +delta to first edge, -delta to second. Compare even when unary actions would agree.",
        mgc3="Raw top minus runner-up logit, ties use cyclic. Confident primary only runs ID. Low confidence additionally runs ROT. Finish all missing unary rows in a separate control span for the four paired ablations. No cross-query caching.",
        population="1080 originals (T1/T2/T3 each 216 including 216 edit_stress in aggregate, 360 OOD over five lengths, 72 DOC), 1080 matched ASTRA-70 endpoint/provenance scrambles with query and target unchanged, 72 independent reversed DOC forwards. All five arms on every graph.",
        scoring="Original target match with extra query_ok requirement for OOD. No filtering. DOC isolated = answer at the sole competing key after action, including NONE. Count final decoy, isolated decoy and changes under reversal independently. Matched swaps scored if both correct.",
        prompts=M.PROMPTS,class_order=M.ACTIONS,letter_order=M.LETTERS,class_to_letter_indices=M.C3,
        order_and_label_bits=M.K4,label_ids=dry["atomic_ids"],coverage=dry["coverage"],
        batch=dict(vocabulary=R.VOCAB,width=R.WIDTH,max_rows=R.BATCH,
                   padding="Right zero within a single query, last real token. BF16 Qwen, tied FP32 letter dot products. Use exact dyadic logits with no partition term."),
        measurement="One excluded warmup. Primary spans include BFS through graph resolution and device sync. CUDA allocated peak reset each span. All 72 original queries per OOD length. Pointer extraction and fixture ingest excluded. Separate completion spans for shared controls. 5 ms requested NVML board polling with interval endpoint samples and trapezoid integration. Throughput counts logical stream tokens. Post-process memory read under lock. CPU replay all prompts, observations, timings, powers, rows and summary before verdict.",
        gates=R.metrics.GATES,decision="Only the primary counts. All four gates required for PASS. Some passing is PARTIAL and zero passing is FAIL."
    )


def main():
    M.cpu_only()
    R.receipt_checks()
    data = plan()
    if not R.REG.exists():
        M.need(not R.OUT.exists(),"test already open")
        M.dump(R.REG,data,True)
        lock = R.REG.with_suffix(".sha256")
        with lock.open("x") as dst:
            dst.write(f"{M.sha(R.REG)}  {R.REG.name}\n")
        manifest = M.ROOT/"SHA256SUMS.txt"
        digests = data["inputs"] | {R.REG.name:M.sha(R.REG),lock.name:M.sha(lock)}
        with manifest.open("x") as dst:
            dst.writelines(f"{digests[k]}  {k}\n" for k in sorted(digests))
        for k in [*digests,manifest.name]:
            p = M.ROOT/k
            if p.name.startswith("BRIEF_"):
                continue
            p.chmod(0o555 if p.suffix==".sh" else 0o444)
    R.check_lock()
    M.need(R.REG.read_bytes()==M.encode(data),"plan mismatch")
    print("Sealed",M.sha(R.REG))


if __name__=="__main__":
    main()
