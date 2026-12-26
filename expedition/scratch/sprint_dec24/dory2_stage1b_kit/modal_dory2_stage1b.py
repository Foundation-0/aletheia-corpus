# SPDX-License-Identifier: Apache-2.0
"""Offline cost check by default. Live launch requires externally bounded billing."""

import argparse
from decimal import Decimal
import json
import os
from pathlib import Path
import re
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
RATE = Decimal("0.00158048")
CAP = Decimal("1.80")
START, EXEC, RESERVE = 120, 840, 90
SECONDS = START + EXEC + RESERVE
OTHER = Decimal("0.14")


def budget():
    if SECONDS > 1050 or RATE * SECONDS + OTHER > CAP:
        raise RuntimeError("refusing over-budget configuration")
    return {
        "billable_seconds": SECONDS,
        "compute": str(RATE * SECONDS),
        "all_in": str(RATE * SECONDS + OTHER),
    }


def admit():
    budget()
    if os.getenv("KG336B_MODAL") != "PI+external-cap-1.80+1050s+other-0.14":
        raise RuntimeError(
            "need PI authorization and independent all-in limits incl. build, volume and restarts"
        )
    image = os.environ["KG336B_IMAGE"]
    if not re.fullmatch(r"[^\s@]+@sha256:[a-f0-9]{64}", image):
        raise ValueError("use a prebuilt, digest-pinned worker image")
    return image


def launch(traces, stage_base=False):
    ref = admit()
    from nebius_dory2_traces import (
        MODEL,
        BASE,
        STAGE,
        DOMAINS,
        Tokenizer,
        ImmutableSandboxedEnvironment,
        validate,
    )

    tok = Tokenizer.from_file(str(BASE / "tokenizer.json"))
    template = ImmutableSandboxedEnvironment().from_string(
        (STAGE / "chat_template.jinja").read_text()
    )
    rows = [json.loads(line) for line in traces.read_text().splitlines()]
    if not rows or len(rows) % 5 or len(rows) > 100:
        raise ValueError("expected 1 to 20 complete rounds")
    for i, row in enumerate(rows):
        validate(row, tok, template)
        if row["source"] != MODEL or row["domain"] != DOMAINS[i % 5]:
            raise ValueError("fixture or wrong round order")
    assets = [
        "config.json",
        "tokenizer.json",
        "tokenizer_config.json",
        "special_tokens_map.json",
        "generation_config.json",
        "model.safetensors.index.json",
        "model-00001-of-00002.safetensors",
        "model-00002-of-00002.safetensors",
    ]
    if stage_base and not all((BASE / name).is_file() for name in assets):
        raise ValueError("incomplete cached base")
    import modal

    # Pre-stage the immutable base in the volume. Only send the explicit source allowlist.
    volume = modal.Volume.from_name("kg336b", create_if_missing=stage_base)
    app = modal.App("kg336b-stage1b")
    image = modal.Image.from_registry(ref).env(
        {
            "FLA_TILELANG": "0",
            "HF_HUB_OFFLINE": "1",
            "PYTORCH_CUDA_ALLOC_CONF": "expandable_segments:True",
            "PYTHONDONTWRITEBYTECODE": "1",
        }
    )
    for path in [
        HERE / f
        for f in ("stage1b_train.py", "eagle_mtp_dory2.py", "nebius_dory2_traces.py")
    ] + [
        STAGE / f
        for f in (
            "configuration_dory2.py",
            "modeling_dory2.py",
            "chat_template.jinja",
            "cal_eval_corpora.json",
        )
    ]:
        image = image.add_local_file(
            str(path), remote_path="/opt/kg/" + path.parent.name + "/" + path.name
        )

    @app.function(
        image=image,
        gpu="H200",
        cpu=(4, 4),
        memory=(65536, 65536),
        retries=0,
        startup_timeout=START,
        timeout=EXEC,
        max_containers=1,
        min_containers=0,
        scaledown_window=2,
        volumes={"/data": volume},
        serialized=True,
    )
    def train():
        end = time.monotonic() + EXEC - 45
        if not os.environ.get("MODAL_TASK_ID"):
            raise RuntimeError("remote worker only")
        sys.path.insert(0, "/opt/kg/dory2_stage1b_kit")
        from stage1b_train import run

        return run(Path("/data"), volume, end)

    receipt = Path.home() / ".kg336b-modal-reserved"
    with receipt.open("x") as f:
        print(json.dumps(budget()), file=f)
        f.flush()
        os.fsync(f.fileno())
    with volume.batch_upload() as batch:
        if stage_base:
            for name in assets:
                batch.put_file(str(BASE / name), "/base/" + name)
        batch.put_file(str(traces), "/traces.jsonl")
    with app.run():
        started = time.monotonic()
        job = train.spawn()
        try:
            status = job.get(
                timeout=max(1, START + EXEC - (time.monotonic() - started))
            )
        except BaseException:
            job.cancel(terminate_containers=True)
            raise
        if status != "PASS":
            raise RuntimeError(f"Stage 1B held: {status}")
        print(status)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--live", type=Path, metavar="VERIFIED_JSONL")
    parser.add_argument("--stage-base", action="store_true")
    args = parser.parse_args()
    if args.live:
        launch(args.live, args.stage_base)
    else:
        print(json.dumps(budget()))
