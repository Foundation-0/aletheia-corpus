"""Verify both local receipts, seal the cards and run the publish helper in dry-run mode."""

import argparse
import ast
import fcntl
import math
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import uuid

import yaml

os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from dory_spheremap import (
    ANCHOR, BASE, LOGICAL_TENSORS, PARAMETERS, REPOS, TIERS, local_tokenizer, read_json, require,
)
import eval_dory_v2_nvml as ev

PUBLISHER = Path.home() / ".agents/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh"
PROSE_GATE = HERE.parents[3] / "scripts/verify_apros_gate.py"
MARKER = "[PENDING_GPU_EVAL]"
MUST_HAVE = {
    *ev.INPUT_FILES, "quant_manifest.json", "ane_q15_16_certificate.json", "generation_config.json",
    "LICENSE", "LICENSE-APACHE-2.0.txt", "NOTICE_UPSTREAM_LICENSE.txt", "special_tokens_map.json",
    "chat_template.jinja",
}
PRIVACY = re.compile(
    r"/(?:home|Users)/|\btrack[-_ ]s\d+[a-z0-9_-]*|\b(?:exp-q|kg-|sop-|cs-|audit-|lpi-)"
    r"[a-z]*\d+[a-z0-9_.-]*|(?<![/\w])#[345]\d{3}\b",
    re.IGNORECASE,
)
LICENSE_SHA = "2ab44b68365473c112f5092211a38f231cb23e50de68b75a13369adbd76a74df"


def private_scan(path):
    require(PRIVACY.search(path.name) is None, f"Private identifier in {path.name}")
    if path.suffix == ".safetensors":
        return
    text = path.read_text(encoding="utf-8")
    require(PRIVACY.search(text) is None, f"Private path or identifier in {path.name}")
    if path.suffix == ".py":
        require(not any(isinstance(node, ast.Assert) for node in ast.walk(ast.parse(text))),
                f"Bare assertion in {path.name}")


def staged_inputs(folder, tier):
    require(folder.is_dir() and not folder.is_symlink(), f"Invalid bundle directory {tier}")
    names = {path.name for path in folder.iterdir()}
    require(MUST_HAVE <= names, f"Missing bundle assets for {tier}: {sorted(MUST_HAVE - names)}")
    for path in folder.iterdir():
        require(path.is_file() and not path.is_symlink() and not path.name.startswith(".")
                and path.suffix != ".pyc", f"Unexpected bundle asset {path.name}")
        private_scan(path)
    weights = folder / "model.safetensors"
    require(stat.S_IMODE(weights.stat().st_mode) == 0o644, f"{tier} weights must be mode 0644")
    manifest = read_json(folder / "quant_manifest.json")
    require(manifest["tier"] == tier and manifest["model_bytes"] == weights.stat().st_size,
            "Staged manifest does not match checkpoint size or tier")
    require(manifest["taxonomy"]["total_params"] == PARAMETERS
            and manifest["taxonomy"]["total_tensors"] == LOGICAL_TENSORS, "Invalid manifest inventory")
    config = read_json(folder / "config.json")
    require(config["model_type"] == "dory2" and config["architectures"] == ["Dory2ForCausalLM"]
            and config["spheremap_v2_quant_config"]["tier"] == tier, "Unexpected model configuration")
    cert = read_json(folder / "ane_q15_16_certificate.json")
    require(cert["mlp_down_proj_count"] == 23 and cert["overflow_count_after_shield"] == 0
            and cert["base_model"] == BASE
            and cert["base_revision"] == config["spheremap_v2_quant_config"]["base_revision"],
            "Invalid fixed-point certificate")
    notice = (folder / "NOTICE_UPSTREAM_LICENSE.txt").read_text(encoding="utf-8")
    require(BASE in notice and "OpenMDW" in notice and cert["base_revision"] in notice
            and ev.sha256(folder / "LICENSE") == LICENSE_SHA
            and "Apache License" in (folder / "LICENSE-APACHE-2.0.txt").read_text(encoding="utf-8"),
            "Invalid inherited license or notice")
    require(read_json(folder / "eval_protocol.json") == ev.protocol(), "Evaluation protocol differs")
    return manifest


def card_checks(card, manifest):
    meta = yaml.safe_load(card.split("---", 2)[1])
    expected = {
        "license": "other", "license_name": "openmdw-1.1",
        "license_link": "https://openmdw.ai/license/1-1/", "base_model": BASE,
        "base_model_relation": "quantized", "library_name": "custom-cuda",
        "pipeline_tag": "text-generation",
    }
    require(card.startswith("---\n") and all(meta.get(k) == v for k, v in expected.items())
            and isinstance(meta.get("tags"), list) and bool(meta["tags"]), "Invalid model card metadata")
    require(manifest["model_sha256"] in card and ev.DISCLAIMER in card and
            "### Energy Efficiency & Power Profile" in card and
            "Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)" in card,
            "Missing checksum or telemetry language")


def output_checks(record):
    def metric(value, low, high):
        return type(value) in (int, float) and math.isfinite(value) and low <= value <= high

    corpus = record["corpus"]
    reference = record["reference"]
    for data in (corpus, reference["corpus"]):
        require(type(data["scored_tokens"]) is int and data["scored_tokens"] > 0
                and data["nonfinite_logits"] == 0 and metric(data["nll"], 0, 100)
                and math.isclose(data["nll"], data["nll_sum"] / data["scored_tokens"])
                and math.isclose(data["perplexity"], math.exp(data["nll"])), "Invalid corpus metrics")
    require(reference["model"] == ANCHOR and reference["file_sha256"]["model.safetensors"] == ev.ANCHOR_SHA
            and corpus["token_ids_sha256"] == reference["corpus"]["token_ids_sha256"]
            and corpus["scored_tokens"] == reference["corpus"]["scored_tokens"]
            and metric(reference["max_allocated_mib"], 1, ev.LIMIT_MIB)
            and metric(reference["post_exit_vram_mib"], 0, 49), "Invalid comparison reference")
    for agreement in (record["cross_tier_agreement"], record["reference_agreement"]):
        require(agreement["compared_tokens"] == corpus["scored_tokens"]
                and metric(agreement["top1_agreement"], 0, 1)
                and metric(agreement["mean_kl_reference_to_candidate"], 0, 1e6)
                and metric(agreement["logit_rmse"], 0, 1e6), "Invalid agreement")
    gen = record["generation"]
    require(set(gen["examples"]) == set(ev.PROMPTS), "Generation prompts differ")
    for name, example in gen["examples"].items():
        require(example["prompt"] == ev.PROMPTS[name] and isinstance(example["completion"], str)
                and example["sanity_check_pass"] is ev.generation_sanity(name, example["completion"])
                and 1 <= len(example["token_ids"]) <= ev.NEW_TOKENS
                and all(type(tok) is int and 0 <= tok < 131072 for tok in example["token_ids"]),
                f"Invalid generation result for {name}")
    require(gen["nonfinite_logits"] == 0 and metric(gen["seconds"], 0.01, 420)
            and gen["generated_tokens"] == sum(len(x["token_ids"]) for x in gen["examples"].values())
            and math.isclose(gen["tokens_per_second"], gen["generated_tokens"] / gen["seconds"]),
            "Invalid throughput or logits")

    for key in ("resident_mib", "max_allocated_mib", "max_reserved_mib", "max_sampled_board_mib"):
        require(metric(record[key], 1, ev.LIMIT_MIB) and record[key] < ev.LIMIT_MIB,
                f"Memory ceiling failed for {key}")
    require(record["resident_mib"] <= record["max_allocated_mib"] <= record["max_reserved_mib"]
            and record["post_cleanup_allocated_bytes"] == 0
            and metric(record["post_exit_vram_mib"], 0, 49), "Worker cleanup failed")

    nvml = record["nvml_telemetry"]
    samples = [ev.Sample(*row) for row in nvml["trace"]]
    require(nvml["source"] in ("NVML", "nvidia-smi (NVML)") and len(samples) >= 4
            and all(metric(s.t, -420, 420) and metric(s.power, 0, 1000) and metric(s.temp, 0, 120)
                    and metric(s.memory_mib, 0, record["max_sampled_board_mib"])
                    and type(s.active) is int and type(s.supported) is int
                    and s.active >= 0 and s.supported >= 0 for s in samples)
            and all(a.t < b.t for a, b in zip(samples, samples[1:])), "Invalid live telemetry trace")
    computed = ev.energy(samples, 0, gen["seconds"], gen["generated_tokens"], nvml["source"])
    require(all(nvml[k] == value for k, value in computed.items()), "Telemetry summary differs from trace")


def accepted_receipt(folder, tier, checksums, manifest):
    path = folder / ev.RECEIPT
    copy = HERE / f"{tier}_{ev.RECEIPT}"
    require(path.is_file() and copy.is_file(), f"{tier} is missing its live GPU receipt or prep copy")
    require(path.read_bytes() == copy.read_bytes(), f"The two GPU receipt copies differ for {tier}")
    rec = read_json(path)
    require(str(uuid.UUID(rec["run_id"])) == rec["run_id"] and rec["schema"] == ev.SCHEMA
            and rec["tier"] == tier and rec["workload_sha256"] == ev.workload_sha()
            and rec["harness_sha256"] == ev.sha256(HERE / "eval_dory_v2_nvml.py")
            and rec["model_bytes"] == manifest["model_bytes"] and rec["num_loops"] == 4
            and rec["dtype"] == "bfloat16" and "RTX 3080" in rec["gpu"]
            and 7600 <= rec["gpu_capacity_mib"] <= 8300
            and rec["file_sha256"] == {name: checksums[name] for name in ev.INPUT_FILES}
            and rec["inventory"] == {"parameters": PARAMETERS, "tensors": LOGICAL_TENSORS,
                                     "w4": 231, "w8": 2, "bf16": 541},
            f"Receipt identity or input checksums differ for {tier}")
    output_checks(rec)
    tokenizer = local_tokenizer(folder)
    token_ids = [[1, *tokenizer.encode(text, add_special_tokens=False).ids] for text in ev.CORPUS]
    require(rec["corpus"]["token_ids_sha256"] == ev.digest_json(token_ids)
            and rec["corpus"]["scored_tokens"] == sum(len(ids) - 1 for ids in token_ids),
            "Receipt does not match the fixed corpus tokens")
    examples = rec["generation"]["examples"]
    require(all(tokenizer.decode(item["token_ids"], skip_special_tokens=True) == item["completion"]
                for item in examples.values()), "Generation text disagrees with token IDs")
    return rec


def render(card, rec):
    corp, ref, gen = rec["corpus"], rec["reference"]["corpus"], rec["generation"]
    anchor, cross, nvml = rec["reference_agreement"], rec["cross_tier_agreement"], rec["nvml_telemetry"]
    screens = ", ".join("pass" if gen["examples"][name]["sanity_check_pass"] else "flagged"
                        for name in ev.PROMPTS)
    values = {
        "Tokens scored": f"{corp['scored_tokens']:,}",
        "Dory mean NLL (nats)": f"{corp['nll']:.6f}",
        "Dory perplexity": f"{corp['perplexity']:.4f}",
        "CrystalSpec v2 perplexity": f"{ref['perplexity']:.4f}",
        "Perplexity delta vs CrystalSpec v2": f"{corp['perplexity'] - ref['perplexity']:+.4f}",
        "Top-1 agreement with CrystalSpec v2": f"{anchor['top1_agreement']:.2%}",
        "KL from CrystalSpec v2 (nats/token)": f"{anchor['mean_kl_reference_to_candidate']:.6f}",
        "Tier 1 / Tier 2 top-1 agreement": f"{cross['top1_agreement']:.2%}",
        "Tier 1 / Tier 2 logit RMSE": f"{cross['logit_rmse']:.6f}",
        "Greedy screen (math, code, prose)": screens,
        "Throughput including prompt prefill (tok/s)": f"{gen['tokens_per_second']:.3f}",
        "Resident PyTorch allocation (MiB)": f"{rec['resident_mib']:.3f}",
        "Peak PyTorch allocation (MiB)": f"{rec['max_allocated_mib']:.3f}",
        "Peak sampled board memory (MiB)": f"{rec['max_sampled_board_mib']:.3f}",
        "Non-finite logits": "0",
        "Board memory after worker exit (MiB)": str(rec["post_exit_vram_mib"]),
        "NVML sampling rate (Hz)": f"{nvml['measured_hz']:.2f}",
        "Mean board power (W)": f"{nvml['nvml_avg_power_w']:.3f}",
        "Energy per generated token (J/tok)": f"{nvml['energy_j_per_tok']:.5f}",
        "Generated tokens per joule (tok/J)": f"{nvml['energy_tok_per_j']:.5f}",
        "Run energy (Wh)": f"{nvml['energy_wh_run']:.6f}",
        "Peak GPU temperature (°C)": f"{nvml['gpu_temp_c']:.1f}",
    }
    for label, value in values.items():
        row = f"| {label} | {MARKER} |"
        require(card.count(row) == 1, f"Expected exactly one live table row for {label}")
        card = card.replace(row, f"| {label} | {value} |")
    require(MARKER not in card, "An unresolved live GPU cell remains")
    return card.replace("[Evaluation protocol](./eval_protocol.json)",
                        "[Evaluation protocol](./eval_protocol.json) · [Run receipt](./eval_nvml_receipt.json)")


def gate(cmd, *, online_auth=False, cwd=None):
    env = dict(os.environ)
    if online_auth:
        # The canonical audit verifies identity with a read-only Hub request.
        env.pop("HF_HUB_OFFLINE", None)
    result = subprocess.run(cmd, check=False, env=env, cwd=cwd, capture_output=True, text=True, timeout=180)
    if result.returncode != 0:
        raise RuntimeError(result.stdout + result.stderr)
    return result.stdout


def stage_candidates(root, *, draft_audit):
    candidates = []
    records = []
    for index, (tier, repo) in enumerate(zip(TIERS, REPOS, strict=True), 1):
        folder = ev.RELEASE / tier
        manifest = staged_inputs(folder, tier)
        candidate = root / tier
        candidate.mkdir()
        for asset in sorted(folder.iterdir()):
            if asset.name not in ("README.md", "SHA256SUMS") and (not draft_audit or asset.name != ev.RECEIPT):
                os.link(asset, candidate / asset.name)
        draft = (HERE / f"README_tier{index}_draft.md").read_text(encoding="utf-8")
        card_checks(draft, manifest)
        known = {asset.name: ev.sha256(asset) for asset in candidate.iterdir()}
        require(known["model.safetensors"] == manifest["model_sha256"], f"{tier} checkpoint SHA-256 differs")
        if draft_audit:
            card = draft
        else:
            rec = accepted_receipt(folder, tier, known, manifest)
            records.append(rec)
            card = render(draft, rec)
        card_checks(card, manifest)
        path = candidate / "README.md"
        path.write_text(card, encoding="utf-8")
        private_scan(path)
        prose = gate([sys.executable, "-I", "-B", str(PROSE_GATE), "--dupes", "--strict", "README.md"],
                     cwd=candidate)
        require("0 failure(s), 0 warning(s)" in prose, "The strict prose gate did not report 0/0")
        known["README.md"] = ev.sha256(path)
        (candidate / "SHA256SUMS").write_text(
            "".join(f"{digest}  {name}\n" for name, digest in sorted(known.items())), encoding="utf-8")
        audit = gate(["bash", str(PUBLISHER), "--type", "model", "--repo", repo, "--dir", str(candidate),
                      "--message", "Local verification", "--sha256", known["model.safetensors"], "--dry-run"],
                     online_auth=True)
        require("DRY_RUN_COMPLETE=PASS" in audit, "The publishing audit did not pass")
        print(f"{tier} prose: 0 failure(s), 0 warning(s)", flush=True)
        print("\n".join(line for line in audit.splitlines() if line.startswith(("GATE_", "HF_AUTH="))),
              flush=True)
        print(f"{tier} DRY_RUN_COMPLETE=PASS", flush=True)
        candidates.append((candidate, folder, known))
    if not draft_audit:
        one, two = records
        require(all(one[k] == two[k] for k in ("run_id", "reference", "cross_tier_agreement", "gpu"))
                and one["corpus"]["token_ids_sha256"] == two["corpus"]["token_ids_sha256"]
                and one["corpus"]["scored_tokens"] == two["corpus"]["scored_tokens"],
                "The tiers belong to different GPU runs or have different scored tokens")
    return candidates


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--draft-audit", action="store_true", help="Audit throwaway copies of the draft cards")
    args = parser.parse_args()
    if not args.draft_audit:
        for tier in TIERS:
            require((ev.RELEASE / tier / ev.RECEIPT).is_file()
                    and (HERE / f"{tier}_{ev.RECEIPT}").is_file(), f"{tier} is missing a live GPU receipt")
    # Lock the release root without adding any tracked or publishable lock file.
    fd = os.open(ev.RELEASE, os.O_RDONLY)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        with tempfile.TemporaryDirectory(prefix=".dory-audit-", dir=ev.RELEASE) as tmp:
            candidates = stage_candidates(Path(tmp), draft_audit=args.draft_audit)
            if not args.draft_audit:
                for candidate, folder, checksums in candidates:
                    for name in ("README.md", "SHA256SUMS"):
                        (candidate / name).replace(folder / name)
                    require(ev.sha256(folder / "README.md") == checksums["README.md"], "Card changed during installation")
    finally:
        os.close(fd)


if __name__ == "__main__":
    try:
        main()
    except (KeyError, ValueError, OSError, RuntimeError, subprocess.SubprocessError) as exc:
        print(f"Preflight failed: {exc}", file=sys.stderr)
        raise SystemExit(1) from None
