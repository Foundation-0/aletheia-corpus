"""Replay a complete synthetic file ledger through the measured CPU path."""
from pathlib import Path
import sys
import tempfile
from unittest.mock import patch

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE))
import pilot_d_stage1 as p
import zoo_replay_d as z


def timing(speed, parameters, depth, size):
    per_layer = 2 * (p.HW["prefill_sequence"] + p.HW["decode_tokens"]) * p.MODEL["kv_heads"] * p.MODEL["head_dim"] * 2
    return dict(prefill_seconds=[512 / speed] * p.HW["prefill_trials"],
                decode_seconds=[128 / speed] * p.HW["decode_trials"], median_prefill_tok_per_second=speed,
                median_decode_tok_per_second=speed, parameters=parameters, kv_cache_bytes=per_layer * depth,
                peak_reserved_bytes=3 * p.GIB, safetensors_bytes=size)


def smoke():
    base = p.verify_base(full=True)
    ids, inputs = p.verify_inputs()
    preregistration = p.freeze_hashes()
    device = dict(name="NVIDIA GeForce RTX 3080 Laptop GPU", total_bytes=8 * p.GIB)
    bi = [abs(i - 10) for i in range(p.MODEL["depth"])]
    heuristic = list(zip(bi, list(reversed(bi)), strict=True))
    search = p.calibrate(p.synthetic_score, bi, bi[::-1])
    with tempfile.TemporaryDirectory(prefix="lpi420-d-replay-fixture-") as scratch:
        root = Path(scratch)
        model = root / p.CFG["export"]
        model.mkdir()
        weights = model / p.CFG["base"]["weight_file"]
        weights.write_bytes(b"Digest-bound placeholder for a synthetic ledger")
        hashes = {weights.name: p.file_hash(weights)}
        reference = root / "cold_reference.f32"
        reference.write_bytes(b"Synthetic cold reference")
        request = root / "cold_request.json"
        p.emit(request, dict(checkpoints=hashes, prompts=ids["cal"][:p.HW["prefill_batch"]].tolist(),
                             preregistration=preregistration, reference_sha256=p.file_hash(reference)))
        freeze = root / "freeze.json"
        p.emit(freeze, dict(preflight=preregistration, device=device, base=base, inputs=inputs,
                            export_hashes=hashes, importance=heuristic,
                            timing_seconds=[0.3] * search["total_score_calls"], **search))
        cold = root / "cold_reload.json"
        p.emit(cold, dict(device=device, num_hidden_layers=p.MODEL["pruned_depth"],
                          architecture=p.MODEL["architecture"], trust_remote_code=False,
                          max_abs_logit_diff=0.0, reload_peak_reserved_bytes=3 * p.GIB,
                          request_sha256=p.file_hash(request),
                          metrics=timing(120, base["pruned_parameters"], 22, weights.stat().st_size)))
        evidence = root / "evidence.json"
        p.emit(evidence, dict(mode="MEASURED", preregistration=preregistration,
                              freeze_sha256=p.file_hash(freeze), cold_receipt_sha256=p.file_hash(cold),
                              rows=z.fixture_rows(losing_seeds=1), device=device, folding_runtime_max_abs_diff=0.0,
                              seconds=600, peak_reserved_bytes=4 * p.GIB, search_peak_reserved_bytes=4 * p.GIB,
                              overlap_64bytes=0, new_weights=[], finite=True,
                              teacher=timing(100, base["teacher_parameters"], 28, p.CFG["base"]["weight_bytes"])))
        with patch.object(p, "ROOT", root):
            # Model and dataset pins were verified above. Reuse their CPU receipts in the fixture.
            with patch.object(p, "verify_base", return_value=base), patch.object(p, "verify_inputs", return_value=(ids, inputs)):
                candidate = z.replay_measured(require_completion=False)
                p.require(candidate["outcome"] == p.GATES["promote"], "synthetic measured replay failed")
                with_completion = root / "decision.json"
                p.emit(with_completion, candidate)
                p.emit(root / "completion.json", dict(decision_sha256=p.file_hash(with_completion), total_seconds=601))
                p.require(p.canonical(z.replay_measured(require_completion=True)) == p.canonical(candidate),
                          "decision replay drift")
                weights.write_bytes(b"Altered export")
                try:
                    z.replay_measured(require_completion=True)
                except ValueError as error:
                    p.require("SHA-256 drift" in str(error), "altered export failed for the wrong reason")
                else:
                    raise ValueError("altered export was accepted")
    p.require("torch" not in sys.modules, "CPU replay imported torch")
    return dict(status="PASS", synthetic=True, measured_gpu=False, reconstructed_search_calls=search["total_score_calls"],
                completed_decision_replay="PASS", altered_export="REJECTED", torch_imported=False)


if __name__ == "__main__":
    print(p.canonical(smoke()), end="")
