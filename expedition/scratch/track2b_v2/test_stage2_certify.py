#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""CPU-only $0 verification & negative-control test suite for stage2_certify.py."""
from __future__ import annotations

import hashlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import math
import os
from pathlib import Path
import random
import struct
import sys
import tempfile
import threading
from types import SimpleNamespace
from typing import Any

_THIS_DIR = Path(__file__).resolve().parent
if str(_THIS_DIR) not in sys.path:
    sys.path.insert(0, str(_THIS_DIR))

import converged_v2_packer as packer  # noqa: E402
import stage2_certify as s2  # noqa: E402


def _req(cond: bool, msg: str) -> None:
    if cond is not True:
        raise AssertionError(msg)


def _expect_err(code: str, fn: Any) -> s2.Track2BError:
    try:
        fn()
    except s2.Track2BError as exc:
        _req(exc.code == code, f"expected error {code!r}, got {exc.code!r}: {exc.message}")
        return exc
    raise AssertionError(f"expected Track2BError({code!r}), succeeded instead")


class _MockHubApi:
    def __init__(self, *, private: bool = True, sha: str = "a" * 40, snapshot_files: dict[str, bytes] | None = None) -> None:
        self.private = private
        self.sha = sha
        self.snapshot_files = dict(snapshot_files or {})
        self.commits: list[dict[str, Any]] = []

    def repo_info(self, repo_id: str, *, repo_type: str = "model") -> SimpleNamespace:
        _ = repo_id, repo_type
        return SimpleNamespace(private=self.private, sha=self.sha)

    def snapshot_download(self, repo_id: str, *, revision: str, local_dir: str) -> str:
        _ = repo_id, revision
        ld = Path(local_dir)
        ld.mkdir(parents=True, exist_ok=True)
        for fn, data in self.snapshot_files.items():
            (ld / fn).write_bytes(data)
        return str(ld)

    def create_commit(
        self,
        *,
        repo_id: str,
        repo_type: str,
        operations: list[Any],
        commit_message: str,
        parent_commit: str | None = None,
    ) -> SimpleNamespace:
        uploaded_names = []
        deleted_names = []
        for op in operations:
            fn = getattr(op, "path_in_repo", "")
            if hasattr(op, "path_or_fileobj"):
                raw = getattr(op, "path_or_fileobj", b"")
                if isinstance(raw, (str, Path)):
                    raw = Path(raw).read_bytes()
                self.snapshot_files[fn] = bytes(raw)
                uploaded_names.append(fn)
            else:
                self.snapshot_files.pop(fn, None)
                deleted_names.append(fn)
        new_sha = hashlib.sha256(f"{repo_id}:{parent_commit}:{uploaded_names}:{deleted_names}".encode("utf-8")).hexdigest()[:40]
        self.commits.append({
            "repo_id": repo_id,
            "repo_type": repo_type,
            "files": uploaded_names,
            "deleted_files": deleted_names,
            "commit_message": commit_message,
            "parent_commit": parent_commit,
            "oid": new_sha,
        })
        return SimpleNamespace(oid=new_sha)


def _build_mock_upstream_safetensors(out_path: Path, tensors: dict[str, tuple[tuple[int, ...], str, list[float]]], *, extra_raw: dict[str, tuple[str, tuple[int, ...], bytes]] | None = None) -> None:
    hdr: dict[str, Any] = {}
    body = bytearray()
    for name in sorted(tensors.keys()):
        sh, dt, vals = tensors[name]
        if dt == "F32":
            raw = struct.pack(f"<{len(vals)}f", *vals)
        elif dt == "I64":
            raw = struct.pack(f"<{len(vals)}q", *(int(v) for v in vals))
        else:
            raise ValueError(dt)
        s0 = len(body)
        body.extend(raw)
        hdr[name] = {"dtype": dt, "shape": list(sh), "data_offsets": [s0, len(body)]}
    if extra_raw:
        for name in sorted(extra_raw.keys()):
            dt, sh, raw = extra_raw[name]
            s0 = len(body)
            body.extend(raw)
            hdr[name] = {"dtype": dt, "shape": list(sh), "data_offsets": [s0, len(body)]}
    hb = s2.canonical_json_bytes(hdr)
    out_path.write_bytes(struct.pack("<Q", len(hb)) + hb + bytes(body))


def run_all_tests() -> dict[str, Any]:
    # 1. Exact parity with converged_v2_packer.py constants and specs
    _req(s2.STAGE2_CODEC_MIN_SQNR_DB == packer.STAGE2_CODEC_MIN_SQNR_DB, "SQNR floor dict mismatch")
    _req(s2.CODEC_ID_MAP == packer.CODEC_ID_MAP, "CODEC_ID_MAP mismatch")
    _req(s2._D4_SHIFT256 == packer._D4_SHIFT256, "_D4_SHIFT256 mismatch")
    _req(s2._D4_STAR64 == packer._D4_STAR64, "_D4_STAR64 mismatch")
    _req(s2._E8_SHIFT == packer._E8_SHIFT, "_E8_SHIFT mismatch")
    _req(s2._E8_B == packer._E8_B, "_E8_B mismatch")
    _req(len(s2.PHASE1_FAMILIES) == len(packer.PHASE1_FAMILIES), "PHASE1_FAMILIES len mismatch")
    for a, b in zip(s2.PHASE1_FAMILIES, packer.PHASE1_FAMILIES):
        _req(a.slug == b.slug and a.repo_id == b.repo_id and a.pinned_sha == b.pinned_sha and a.family_id == b.family_id, f"spec mismatch: {a.slug}")
        _req(a.license == b.license and a.license_name == b.license_name, f"license mismatch: {a.slug}")
        _req(a.license_link.startswith("https://"), f"missing canonical license_link: {a.slug}")
    _req(s2.SLUG_TO_SPEC["siligemma4_31b_v2"].license_link == "https://ai.google.dev/gemma/docs/gemma_4_license", "gemma4 license_link mismatch")
    _req(s2.SLUG_TO_SPEC["silimistral_24b_v2"].license_link == "https://www.apache.org/licenses/LICENSE-2.0.txt", "mistral license_link mismatch")

    # 1b. P1-7: E8_PLE_OFFLINE stdlib-vs-torch parity (0 FWHT mismatch)
    rng_ple = random.Random(777)
    w_ple = [rng_ple.gauss(0.0, 0.05) for _ in range(64)]
    buf_e8 = packer._pack_e8_64(w_ple)
    dec_std_ple = s2._unpack_e8_64(buf_e8, apply_fwht=False)
    dec_std_h64 = s2._unpack_e8_64(buf_e8, apply_fwht=True)
    _req(max(abs(a - b) for a, b in zip(dec_std_ple, dec_std_h64)) > 1e-2, "expected E8_PLE_OFFLINE vs E8_H64 to differ by FWHT")
    if s2._can_use_torch_safetensors(True):
        with tempfile.TemporaryDirectory() as td_ple:
            ple_f = Path(td_ple) / "ple.bin"
            ple_f.write_bytes(buf_e8)
            fd_p = os.open(str(ple_f), os.O_RDONLY)
            try:
                ent_ple = {"name": "ple", "shape": [1, 64], "codec_id": s2.CODEC_ID_MAP["E8_PLE_OFFLINE"], "offset": 0, "nbytes": 33}
                _, v_std_p = s2._dequant_slqw_entry_fd(fd_p, 0, ent_ple)
                _, t_tch_p = s2._dequant_slqw_entry_torch_fd(fd_p, 0, ent_ple, device="cpu")
                max_d_ple = max(abs(a - float(b)) for a, b in zip(v_std_p, t_tch_p.reshape(-1).tolist()))
                _req(max_d_ple < 1e-5, f"E8_PLE_OFFLINE stdlib vs torch mismatch: {max_d_ple}")
            finally:
                os.close(fd_p)

    # 1c. P1-5: Real 2D weight-matrix selection (never hides behind [1] scalar, [1, D], or .bias; covers routed MoE)
    cand_pool = [
        {"name": "model.layers.0.layer_scalar", "shape": [1], "codec_id": s2.CODEC_ID_MAP["FP32_RAW"]},
        {"name": "model.layers.0.router.bias", "shape": [32], "codec_id": s2.CODEC_ID_MAP["FP32_RAW"]},
        {"name": "model.layers.0.input_layernorm.weight", "shape": [2048], "codec_id": s2.CODEC_ID_MAP["FP32_RAW"]},
        {"name": "model.layers.0.mlp.shared_expert_gate.weight", "shape": [1, 2048], "codec_id": s2.CODEC_ID_MAP["D4_SHIFT256_H64"]},
        {"name": "model.layers.0.mlp.experts.down_proj_bias", "shape": [32, 2048], "codec_id": s2.CODEC_ID_MAP["D4_SHIFT256_H64"]},
        {"name": "model.layers.0.mlp.experts.down_proj.expert_0", "shape": [2048, 2048], "codec_id": s2.CODEC_ID_MAP["D4_SHIFT256_H64"]},
        {"name": "model.layers.0.self_attn.k_proj.weight", "shape": [512, 2048], "codec_id": s2.CODEC_ID_MAP["E8_H64"]},
        {"name": "model.embed_tokens.weight", "shape": [2048, 256], "codec_id": s2.CODEC_ID_MAP["MXFP8_G32"]},
    ]
    sel_2d = s2._select_sqnr_candidates(cand_pool, max_tensors=4)
    sel_by_cid = {int(e["codec_id"]): e["name"] for e in sel_2d}
    _req(sel_by_cid[s2.CODEC_ID_MAP["FP32_RAW"]] == "model.layers.0.input_layernorm.weight", f"FP32_RAW picked scalar: {sel_by_cid}")
    _req(sel_by_cid[s2.CODEC_ID_MAP["D4_SHIFT256_H64"]] == "model.layers.0.mlp.experts.down_proj.expert_0", f"D4 picked degenerate/bias: {sel_by_cid}")
    # Also test MoE where primary D4 is dense proj -> must still include a routed expert weight!
    cand_pool_moe2 = list(cand_pool) + [
        {"name": "model.layers.0.self_attn.q_proj.weight", "shape": [256, 256], "codec_id": s2.CODEC_ID_MAP["D4_SHIFT256_H64"]},
    ]
    sel_moe2 = s2._select_sqnr_candidates(cand_pool_moe2, max_tensors=4)
    _req(any(".expert_" in e["name"] for e in sel_moe2), f"MoE archive missed routed expert weight: {[e['name'] for e in sel_moe2]}")

    # 1d. P1-5: FP32_RAW=99.0 cannot inflate quantized mean floor & INT64_RAW handled cleanly
    g_inflate = s2.evaluate_stage2_sqnr_gate(
        {
            "status": "VERIFIED", "tensors_verified_count": 3, "min_sqnr_db": 6.5, "mean_sqnr_db": 37.3333,
            "per_tensor": [
                {"name": "d4s", "codec": "D4_4D4STAR_H64", "sqnr_db": 6.5},
                {"name": "fp32", "codec": "FP32_RAW", "sqnr_db": 99.0},
                {"name": "idx", "codec": "INT64_RAW", "sqnr_db": 99.0, "rmse": 0.0},
            ],
        },
        codec_histogram={"D4_4D4STAR_H64": 1, "FP32_RAW": 1, "INT64_RAW": 1},
        mean_sqnr_floor_db=10.0,
    )
    _req(g_inflate["status"] == "FAIL" and g_inflate["error_code"] == "STAGE2_SQNR_BELOW_THRESHOLD", f"FP32_RAW inflated quantized mean floor: {g_inflate}")
    g_int64_ok = s2.evaluate_stage2_sqnr_gate(
        {
            "status": "VERIFIED", "tensors_verified_count": 3, "min_sqnr_db": 8.5, "mean_sqnr_db": 53.75,
            "per_tensor": [
                {"name": "d4", "codec": "D4_SHIFT256_H64", "sqnr_db": 8.5},
                {"name": "fp32", "codec": "FP32_RAW", "sqnr_db": 99.0},
                {"name": "idx", "codec": "INT64_RAW", "sqnr_db": 99.0, "rmse": 0.0},
            ],
        },
        codec_histogram={"D4_SHIFT256_H64": 1, "FP32_RAW": 1, "INT64_RAW": 1},
    )
    _req(g_int64_ok["status"] == "PASS" and g_int64_ok["quantized_mean_sqnr_db"] == 8.5, f"INT64_RAW clean pass failed: {g_int64_ok}")

    # 2. Calibrated SQNR floor negative controls (D4*=6, D4=8, E8=14, MXFP8=20, FP32=60)
    floor_cases = [
        ("D4_4D4STAR_H64", 5.9, 6.1),
        ("D4_SHIFT256_H64", 7.9, 8.1),
        ("D4_SHIFT256_H128", 7.9, 8.1),
        ("E8_H64", 13.9, 14.1),
        ("MXFP8_G32", 19.9, 20.1),
        ("FP32_RAW", 59.9, 60.1),
    ]
    for cname, bad_v, ok_v in floor_cases:
        g_bad = s2.evaluate_stage2_sqnr_gate({
            "status": "VERIFIED", "tensors_verified_count": 1, "min_sqnr_db": bad_v, "mean_sqnr_db": bad_v,
            "per_tensor": [{"name": "w", "codec": cname, "sqnr_db": bad_v}],
        }, codec_histogram={cname: 1})
        _req(g_bad["status"] == "FAIL" and g_bad["error_code"] == "STAGE2_SQNR_BELOW_THRESHOLD", f"{cname} below floor failed to fail")
        g_ok = s2.evaluate_stage2_sqnr_gate({
            "status": "VERIFIED", "tensors_verified_count": 1, "min_sqnr_db": ok_v, "mean_sqnr_db": ok_v,
            "per_tensor": [{"name": "w", "codec": cname, "sqnr_db": ok_v}],
        }, codec_histogram={cname: 1})
        _req(g_ok["status"] == "PASS", f"{cname} above floor failed to pass")

    g_nan = s2.evaluate_stage2_sqnr_gate({
        "status": "VERIFIED", "tensors_verified_count": 1, "min_sqnr_db": float("nan"), "mean_sqnr_db": 20.0,
        "per_tensor": [{"name": "w", "codec": "E8_H64", "sqnr_db": float("nan")}],
    })
    _req(g_nan["status"] == "FAIL" and g_nan["error_code"] == "STAGE2_NONFINITE_METRIC", "NaN gate failed")

    g_miss = s2.evaluate_stage2_sqnr_gate({
        "status": "VERIFIED", "tensors_verified_count": 1, "min_sqnr_db": 25.0, "mean_sqnr_db": 25.0,
        "per_tensor": [{"name": "w", "codec": "E8_H64", "sqnr_db": 25.0}],
    }, codec_histogram={"E8_H64": 1, "D4_SHIFT256_H64": 1})
    _req(g_miss["status"] == "FAIL" and g_miss["error_code"] == "STAGE2_SQNR_CODEC_COVERAGE_INCOMPLETE", "missing codec gate failed")

    # 3. Synthetic multi-codec archive + end-to-end PASS + FAIL + parity + negative controls
    with tempfile.TemporaryDirectory() as td:
        root = Path(td)
        spec_gemma = s2.SLUG_TO_SPEC["siligemma4_31b_v2"]
        spec_gemma_pk = packer.SLUG_TO_SPEC["siligemma4_31b_v2"]
        arch = packer.extract_config_arch_fields({"num_hidden_layers": 60, "hidden_size": 5376, "vocab_size": 262144}, spec_gemma_pk)

        # Deterministic Gaussian synthetic weights for D4_4D4STAR_H64, D4_SHIFT256_H64, E8_H64, MXFP8_G32, FP32_RAW
        rng = random.Random(20261205)
        w_d4s = [rng.gauss(0.0, 0.02) for _ in range(4 * 128)]
        w_d4 = [rng.gauss(0.0, 0.02) for _ in range(2 * 64)]
        w_e8 = [rng.gauss(0.0, 0.02) for _ in range(2 * 64)]
        w_mx = [rng.gauss(0.0, 0.02) for _ in range(128 * 32)]
        w_fp = [0.5 + 0.01 * i for i in range(32)]

        up_dir = root / "upstream"
        up_dir.mkdir()
        _build_mock_upstream_safetensors(up_dir / "model.safetensors", {
            "model.layers.0.mlp.down_proj.weight": ((4, 128), "F32", w_d4s),
            "model.layers.0.self_attn.q_proj.weight": ((2, 64), "F32", w_d4),
            "lm_head.weight": ((2, 64), "F32", w_e8),
            "model.embed_tokens.weight": ((128, 32), "F32", w_mx),
            "model.norm.weight": ((32,), "F32", w_fp),
        })

        payload = bytearray()
        t_meta: list[dict[str, Any]] = []
        packed_items = [
            ("model.layers.0.mlp.down_proj.weight", [4, 128], "D4_4D4STAR_H64", packer._pack_d4_group(w_d4s[:128], codebook=packer._D4_STAR64, mults=(1.15, 1.35, 1.6, 1.9), bits6=True) + packer._pack_d4_group(w_d4s[128:256], codebook=packer._D4_STAR64, mults=(1.15, 1.35, 1.6, 1.9), bits6=True) + packer._pack_d4_group(w_d4s[256:384], codebook=packer._D4_STAR64, mults=(1.15, 1.35, 1.6, 1.9), bits6=True) + packer._pack_d4_group(w_d4s[384:512], codebook=packer._D4_STAR64, mults=(1.15, 1.35, 1.6, 1.9), bits6=True)),
            ("model.layers.0.self_attn.q_proj.weight", [2, 64], "D4_SHIFT256_H64", packer._pack_d4_group(w_d4[:64], codebook=packer._D4_SHIFT256, mults=(0.85, 1.0, 1.15, 1.3), bits6=False) + packer._pack_d4_group(w_d4[64:128], codebook=packer._D4_SHIFT256, mults=(0.85, 1.0, 1.15, 1.3), bits6=False)),
            ("lm_head.weight", [2, 64], "E8_H64", packer._pack_e8_64(w_e8[:64]) + packer._pack_e8_64(w_e8[64:128])),
            ("model.embed_tokens.weight", [128, 32], "MXFP8_G32", packer._pack_mxfp8_g32(w_mx)),
            ("model.norm.weight", [32], "FP32_RAW", struct.pack("<32f", *w_fp)),
        ]
        for nm, sh, cname, raw_b in packed_items:
            while (len(payload) % 64) != 0:
                payload.append(0)
            off = len(payload)
            payload.extend(raw_b)
            t_meta.append({"name": nm, "shape": sh, "codec_id": packer.CODEC_ID_MAP[cname], "offset": off, "nbytes": len(raw_b)})

        slqw_path = root / "siligemma4_31b_v2.slqw"
        wr = packer.write_slqw_v4_or_v5(
            slqw_path, bytes(payload), t_meta, spec_gemma_pk, version=5, arch=arch,
            extra_manifest={"base_model": spec_gemma.repo_id, "base_model_sha": spec_gemma.pinned_sha, "license": spec_gemma.license, "license_name": spec_gemma.license_name},
        )
        p_s2 = s2.read_and_verify_slqw(slqw_path)
        p_pk = packer.read_and_verify_slqw(slqw_path)
        _req(p_s2["archive_sha256"] == p_pk["archive_sha256"] and p_s2["payload_sha256"] == p_pk["payload_sha256"], "slqw reader mismatch")

        # Compare Torch vs stdlib dequant SQNR + packer parity
        mi = s2._verify_slqw_manifest_integrity(p_s2["manifest"], p_s2, spec_gemma)
        sq_std = s2._run_zeroshot_dequant_sqnr_verify(
            archive_path=slqw_path, manifest=p_s2["manifest"], p_off=p_s2["payload_offset"], model_dir=up_dir,
            spec=spec_gemma, eff_rev=spec_gemma.pinned_sha, eff_env={}, prefer_torch=False, max_sqnr_tensors=5,
            codec_histogram=mi["codec_histogram"],
        )
        sq_pk = packer._run_zeroshot_dequant_sqnr_verify(
            archive_path=slqw_path, manifest=p_pk["manifest"], p_off=p_pk["payload_offset"], model_dir=up_dir,
            spec=spec_gemma, eff_rev=spec_gemma.pinned_sha, eff_env={}, prefer_torch=False, max_sqnr_tensors=5,
            codec_histogram=mi["codec_histogram"],
        )
        _req(sq_std["min_sqnr_db"] == sq_pk["min_sqnr_db"] and sq_std["mean_sqnr_db"] == sq_pk["mean_sqnr_db"], "SQNR mismatch vs packer")
        if s2._can_use_torch_safetensors(True):
            sq_tch = s2._run_zeroshot_dequant_sqnr_verify(
                archive_path=slqw_path, manifest=p_s2["manifest"], p_off=p_s2["payload_offset"], model_dir=up_dir,
                spec=spec_gemma, eff_rev=spec_gemma.pinned_sha, eff_env={}, prefer_torch=True, device="cpu", max_sqnr_tensors=5,
                codec_histogram=mi["codec_histogram"],
            )
            _req(abs(sq_tch["min_sqnr_db"] - sq_std["min_sqnr_db"]) < 1e-3, "torch vs stdlib SQNR drift")

        # Verify strided_first_mid_last row slicing parity (`max_sqnr_elems=2048` triggers slicing on 128x32 = 4096 elems)
        sq_slice = s2._run_zeroshot_dequant_sqnr_verify(
            archive_path=slqw_path, manifest=p_s2["manifest"], p_off=p_s2["payload_offset"], model_dir=up_dir,
            spec=spec_gemma, eff_rev=spec_gemma.pinned_sha, eff_env={}, prefer_torch=False, max_sqnr_tensors=5,
            max_sqnr_elems=2048, codec_histogram=mi["codec_histogram"],
        )
        mx_ent = next(e for e in sq_slice["per_tensor"] if e["name"] == "model.embed_tokens.weight")
        _req(mx_ent["sampling_mode"] == "strided_first_mid_last" and mx_ent["sampled_elems"] < 4096, "strided sampling did not trigger")

        # Build valid repo snapshot bundle for end-to-end PASS mock (with LICENSE, tied embeddings, stripped count, legacy receipt)
        stage1_sha = "1" * 40
        cfg_b = b'{"model_type":"gemma4","tie_word_embeddings":true,"sili_vertical_text_only":true}\n'
        lic_b = b"Apache License\nVersion 2.0, January 2004\n"
        notice_b = b"Upstream base model: google/gemma-4-31B-it\nUpstream license: apache-2.0\n"
        vr_b = json.dumps({
            "slug": spec_gemma.slug, "base_model": spec_gemma.repo_id, "base_model_sha": spec_gemma.pinned_sha,
            "archive_sha256": wr["archive_sha256"], "stripped_tensors": 356,
            "stage2_standalone_verify_status": "NOT_RUN",
            "apros_external_writing_gate": {"template_compliant": True},
            "budget_usd_exact": "99/20",
            "delivery_mode": "stage1_direct_private_target",
            "nvml_telemetry": {"energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED"},
        }).encode("utf-8")
        rm_b = b"# Stage-1 Card\n\n`Stage-2 standalone verify: NOT_RUN`\n"
        slqw_b = slqw_path.read_bytes()
        snap = {
            "LICENSE": lic_b,
            "NOTICE_UPSTREAM_LICENSE.txt": notice_b,
            "README.md": rm_b,
            "config.json": cfg_b,
            "siligemma4_31b_v2.slqw": slqw_b,
            "stage2_verify_receipt.json": b'{"legacy": true}\n',
            "verification_receipt.json": vr_b,
        }
        sums_b = "".join(f"{hashlib.sha256(snap[k]).hexdigest()}  {k}\n" for k in sorted(snap.keys())).encode("utf-8")
        snap["SHA256SUMS"] = sums_b

        hub_ok = _MockHubApi(private=True, sha=stage1_sha, snapshot_files=snap)
        out_ok = root / "out_ok"
        res_ok = s2.run_stage2_certify(
            slug="siligemma4_31b_v2", target_repo="ahrazzle/siligemma4-31b-v2", repo_revision=stage1_sha,
            out_dir=out_ok, model_dir=up_dir, confirm_paid_run=True, prefer_torch=False, max_sqnr_tensors=5,
            hub_client=hub_ok, env={"HF_JOB_ID": "mock-job-ok"},
        )
        _req(res_ok["status"] == "PASS" and res_ok["hub_upload"]["uploaded"] is True, "mock pass failed")
        _req(len(hub_ok.commits) == 1 and set(hub_ok.commits[0]["files"]) == {"README.md", "stage2_sqnr_receipt.json", "verification_receipt.json", "SHA256SUMS"}, f"unexpected commit files: {hub_ok.commits[0]}")
        _req(hub_ok.commits[0]["deleted_files"] == ["stage2_verify_receipt.json"], "legacy stage2_verify_receipt.json not deleted")
        _req("stage2_verify_receipt.json" not in hub_ok.snapshot_files, "legacy receipt still in snapshot")
        _req(res_ok["schema"] == "siliquant.slqw5_stage2_receipt.v1", f"unexpected receipt schema: {res_ok['schema']}")
        rm_new = (out_ok / "README.md").read_text("utf-8")
        _req("Stage-2 standalone verify: NOT_RUN" not in rm_new and res_ok["receipt_sha256"] in rm_new, "README not updated cleanly")
        _req("NOT_RUN_IN_STAGE2" in rm_new and "356" in rm_new and "base_model_relation: quantized" in rm_new, "README missing disclosures/frontmatter")
        _req("https://ai.google.dev/gemma/docs/gemma_4_license" in rm_new, "README missing canonical gemma4 license_link")
        # P1-3: verify tied Gemma-4 archive (0 E8_H64 tensors, no lm_head.weight) never emits phantom E8_H64 LM head
        tied_card = s2.render_stage2_model_card(
            spec_gemma,
            namespace="ahrazzle",
            repo_name="siligemma4-31b-v2",
            archive_filename="siligemma4_31b_v2.slqw",
            archive_sha256="a" * 64,
            archive_bytes=7774921920,
            nvml_receipt={"energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED"},
            sqnr_verify={"per_tensor": [], "codec_histogram": {"D4_4D4STAR_H64": 180, "D4_SHIFT256_H64": 230, "FP32_RAW": 421, "MXFP8_G32": 1}},
            sqnr_gate={"status": "PASS", "tensors_checked": 4, "codecs_covered": ["D4_4D4STAR_H64", "D4_SHIFT256_H64", "FP32_RAW", "MXFP8_G32"], "min_sqnr_db": 7.1843, "min_sqnr_floor_db": 6.0, "quantized_mean_sqnr_db": 16.4715, "quantized_mean_sqnr_floor_db": 11.33, "fp32_raw_min_sqnr_db": 99.0, "mean_sqnr_db": 37.1036, "mean_sqnr_floor_db": 23.5},
            receipt_filename="stage2_sqnr_receipt.json",
            receipt_sha256="b" * 64,
            manifest_integrity={"num_layers": 60, "hidden_size": 5376, "vocab_size": 262144, "tensor_count": 832, "codec_histogram": {"D4_4D4STAR_H64": 180, "D4_SHIFT256_H64": 230, "FP32_RAW": 421, "MXFP8_G32": 1}, "embed_codec": "MXFP8_G32", "lm_head_codec": None},
            config_obj={"model_type": "gemma4", "tie_word_embeddings": True},
            stripped_tensors=356,
        )
        _req("tied to `embed_tokens` (`MXFP8_G32`)" in tied_card, "tied Gemma-4 card missing tied LM head")
        _req("N/A (dense)" in tied_card, "dense Gemma-4 card missing N/A MoE")
        _req("| Embedding / LM head codecs | `MXFP8_G32` / tied to `embed_tokens` (`MXFP8_G32`) |" in tied_card, "Gemma-4 LM head row mismatch")
        _req("E8_H64" not in tied_card.split("Block storage rates")[0], "phantom E8_H64 claim leaked in tied Gemma-4 spec table")
        vr_new = json.loads((out_ok / "verification_receipt.json").read_text("utf-8"))
        _req(vr_new["stage2_standalone_verify_status"] == "PASS" and vr_new["stage2_sqnr_receipt_sha256"] == res_ok["receipt_sha256"], "verification_receipt.json not synced")
        for leaked_k in ("apros_external_writing_gate", "budget_usd_exact", "delivery_mode"):
            _req(leaked_k not in vr_new, f"internal key {leaked_k} leaked in verification_receipt.json")
        # Verify on-disk stage2_sqnr_receipt.json matches receipt_sha256 and verified_sha256sums_entries == actual SHA256SUMS line count
        on_disk_s2 = json.loads((out_ok / "stage2_sqnr_receipt.json").read_text("utf-8"))
        _req("hub_upload" not in on_disk_s2 and "hygiene" not in on_disk_s2, "on-disk receipt polluted with post-write fields")

        # Verify updated SHA256SUMS in snapshot matches every file and count equals verified_sha256sums_entries
        sum_lines = hub_ok.snapshot_files["SHA256SUMS"].decode("utf-8").splitlines()
        _req(len(sum_lines) == on_disk_s2["verified_sha256sums_entries"], f"SHA256SUMS count {len(sum_lines)} != {on_disk_s2['verified_sha256sums_entries']}")
        for line in sum_lines:
            exp_h, fn = line.split("  ", 1)
            _req(hashlib.sha256(hub_ok.snapshot_files[fn]).hexdigest() == exp_h, f"updated SHA256SUMS mismatch for {fn}")

        # Negative controls: missing LICENSE, header geom mismatch, manifest gap, path traversal in SHA256SUMS
        no_lic_snap = {k: v for k, v in snap.items() if k != "LICENSE"}
        _expect_err("MISSING_LICENSE_FILE", lambda: s2.run_stage2_certify(
            slug="siligemma4_31b_v2", target_repo="ahrazzle/siligemma4-31b-v2", repo_revision=stage1_sha,
            out_dir=root / "o_nolic", model_dir=up_dir, confirm_paid_run=True, prefer_torch=False,
            hub_client=_MockHubApi(private=True, sha=stage1_sha, snapshot_files=no_lic_snap), env={"HF_JOB_ID": "j_nolic"},
        ))
        bad_geom = dict(p_s2)
        bad_geom["num_layers"] = 999
        _expect_err("STAGE2_HEADER_GEOM_MISMATCH", lambda: s2._verify_slqw_manifest_integrity(p_s2["manifest"], bad_geom, spec_gemma))
        bad_gap = dict(p_s2)
        bad_gap["payload_bytes"] = int(p_s2["payload_bytes"]) + 128
        _expect_err("STAGE2_MANIFEST_GAP", lambda: s2._verify_slqw_manifest_integrity(p_s2["manifest"], bad_gap, spec_gemma))
        trav_snap = dict(snap)
        trav_snap["SHA256SUMS"] = sums_b + b"0" * 64 + b"  ../escape.txt\n"
        _expect_err("SHA256SUMS_UNSAFE_PATH", lambda: s2.run_stage2_certify(
            slug="siligemma4_31b_v2", target_repo="ahrazzle/siligemma4-31b-v2", repo_revision=stage1_sha,
            out_dir=root / "o_trav", model_dir=up_dir, confirm_paid_run=True, prefer_torch=False,
            hub_client=_MockHubApi(private=True, sha=stage1_sha, snapshot_files=trav_snap), env={"HF_JOB_ID": "j_trav"},
        ))

        # Negative controls on run_stage2_certify
        _expect_err("LIVE_SPEND_GUARD_BLOCKED", lambda: s2.run_stage2_certify(
            slug="siligemma4_31b_v2", target_repo="ahrazzle/siligemma4-31b-v2", repo_revision=stage1_sha,
            out_dir=root / "o1", confirm_paid_run=False, hub_client=hub_ok, env={"HF_JOB_ID": "j1"},
        ))
        _expect_err("CPU_BASIC_ONLY", lambda: s2.run_stage2_certify(
            slug="siligemma4_31b_v2", target_repo="ahrazzle/siligemma4-31b-v2", repo_revision=stage1_sha,
            out_dir=root / "o2", confirm_paid_run=True, device="cuda", hub_client=hub_ok, env={"HF_JOB_ID": "j2"},
        ))
        hub_pub = _MockHubApi(private=False, sha=stage1_sha, snapshot_files=snap)
        _expect_err("REPO_NOT_PRIVATE", lambda: s2.run_stage2_certify(
            slug="siligemma4_31b_v2", target_repo="ahrazzle/siligemma4-31b-v2", repo_revision=stage1_sha,
            out_dir=root / "o3", confirm_paid_run=True, hub_client=hub_pub, env={"HF_JOB_ID": "j3"},
        ))
        _expect_err("REPO_REVISION_MISMATCH", lambda: s2.run_stage2_certify(
            slug="siligemma4_31b_v2", target_repo="ahrazzle/siligemma4-31b-v2", repo_revision="2" * 40,
            out_dir=root / "o4", confirm_paid_run=True, hub_client=_MockHubApi(private=True, sha=stage1_sha, snapshot_files=snap),
            env={"HF_JOB_ID": "j4"},
        ))
        bad_snap = dict(snap)
        bad_snap["SHA256SUMS"] = sums_b.replace(b"  config.json", b"  config.json").replace(sums_b[:8], b"00000000", 1)
        _expect_err("SHA256SUMS_MISMATCH", lambda: s2.run_stage2_certify(
            slug="siligemma4_31b_v2", target_repo="ahrazzle/siligemma4-31b-v2", repo_revision=stage1_sha,
            out_dir=root / "o5", model_dir=up_dir, confirm_paid_run=True, prefer_torch=False,
            hub_client=_MockHubApi(private=True, sha=stage1_sha, snapshot_files=bad_snap), env={"HF_JOB_ID": "j5"},
        ))

        # Verify honest FAIL receipt + FAIL README update when SQNR floor is missed
        hub_fail = _MockHubApi(private=True, sha=stage1_sha, snapshot_files=snap)
        out_fail = root / "out_fail"
        res_fail = s2.run_stage2_certify(
            slug="siligemma4_31b_v2", target_repo="ahrazzle/siligemma4-31b-v2", repo_revision=stage1_sha,
            out_dir=out_fail, model_dir=up_dir, confirm_paid_run=True, prefer_torch=False, max_sqnr_tensors=5,
            min_sqnr_floor_db=150.0, hub_client=hub_fail, env={"HF_JOB_ID": "mock-fail"},
        )
        _req(res_fail["status"] == "FAIL" and res_fail["error_code"] == "STAGE2_SQNR_BELOW_THRESHOLD", "expected honest FAIL status")
        _req(len(hub_fail.commits) == 1 and "FAILED" in (out_fail / "README.md").read_text("utf-8"), "FAIL diagnostics not uploaded")

        # Verify HTTP 206 Range streaming path matches local_upstream_ref bit-for-bit (both full & strided)
        st_bytes = (up_dir / "model.safetensors").read_bytes()
        fake_hf = root / "hf_cache"
        fake_hf.mkdir()
        idx_p = fake_hf / "model.safetensors.index.json"
        idx_p.write_text(json.dumps({
            "weight_map": {
                "model.layers.0.mlp.down_proj.weight": "model.safetensors",
                "model.layers.0.self_attn.q_proj.weight": "model.safetensors",
                "lm_head.weight": "model.safetensors",
                "model.embed_tokens.weight": "model.safetensors",
                "model.norm.weight": "model.safetensors",
            }
        }), encoding="utf-8")

        class _RangeHandler(BaseHTTPRequestHandler):
            def do_GET(self) -> None:
                rng_hdr = self.headers.get("Range", "")
                if not rng_hdr.startswith("bytes="):
                    self.send_response(200)
                    self.send_header("Content-Length", str(len(st_bytes)))
                    self.end_headers()
                    self.wfile.write(st_bytes)
                    return
                a_s, b_s = rng_hdr[6:].split("-", 1)
                a, b = int(a_s), int(b_s)
                chunk = st_bytes[a : b + 1]
                self.send_response(206)
                self.send_header("Content-Range", f"bytes {a}-{b}/{len(st_bytes)}")
                self.send_header("Content-Length", str(len(chunk)))
                self.end_headers()
                self.wfile.write(chunk)

            def log_message(self, fmt: str, *args: Any) -> None:
                _ = fmt, args

        srv = ThreadingHTTPServer(("127.0.0.1", 0), _RangeHandler)
        srv_t = threading.Thread(target=srv.serve_forever, daemon=True)
        srv_t.start()
        try:
            port = srv.server_address[1]
            sq_rng = s2._run_zeroshot_dequant_sqnr_verify(
                archive_path=slqw_path, manifest=p_s2["manifest"], p_off=p_s2["payload_offset"], model_dir=None,
                spec=spec_gemma, eff_rev=spec_gemma.pinned_sha, eff_env={"HF_HUB_CACHE": str(fake_hf)},
                prefer_torch=False, max_sqnr_tensors=5, max_sqnr_elems=2048,
                hf_download_fn=lambda **kw: str(idx_p) if kw["filename"] == "model.safetensors.index.json" else str(up_dir / kw["filename"]),
                http_range_url_builder=lambda r, rev, fn: f"http://127.0.0.1:{port}/{fn}",
                codec_histogram=mi["codec_histogram"],
            )
            _req(sq_rng["upstream_ref_source"].startswith("hub_upstream_range_ref:"), "expected HTTP range ref source")
            _req(sq_rng["min_sqnr_db"] == sq_slice["min_sqnr_db"] and sq_rng["mean_sqnr_db"] == sq_slice["mean_sqnr_db"], "HTTP range SQNR mismatch vs local")
        finally:
            srv.shutdown()
            srv.server_close()

        # Verify HTTP 206 Content-Range start/end mismatch fails closed (P2-1)
        class _BadRangeHandler(BaseHTTPRequestHandler):
            def do_GET(self) -> None:
                self.send_response(206)
                self.send_header("Content-Range", f"bytes 1-8/{len(st_bytes)}")
                self.send_header("Content-Length", "8")
                self.end_headers()
                self.wfile.write(st_bytes[:8])

            def log_message(self, fmt: str, *args: Any) -> None:
                _ = fmt, args

        bad_srv = ThreadingHTTPServer(("127.0.0.1", 0), _BadRangeHandler)
        bad_t = threading.Thread(target=bad_srv.serve_forever, daemon=True)
        bad_t.start()
        try:
            bad_port = bad_srv.server_address[1]
            _expect_err("HTTP_RANGE_MISMATCH", lambda: s2._http_range_read_exact(f"http://127.0.0.1:{bad_port}/m.safetensors", 0, 7))
        finally:
            bad_srv.shutdown()
            bad_srv.server_close()

        # Verify hardened leak scanner catches all R1 internal IDs while allowing NOT_RUN_IN_STAGE2 (P1-6)
        leak_dir = root / "leak_chk"
        leak_dir.mkdir()
        (leak_dir / "README.md").write_text("Scope: NLL/PPL is NOT_RUN_IN_STAGE2.\n", encoding="utf-8")
        _req(s2.scan_dir_no_internal_ids_or_leaks(leak_dir)["internal_ids"] == 0, "NOT_RUN_IN_STAGE2 falsely flagged")
        for bad_tok in (
            "/ho" + "me/alice/secret",
            "SO" + "P-13",
            "track" + "2b.stage2_verify_receipt.v4",
            "apros_" + "external_writing_gate",
            "budget_" + "usd_exact",
            "delivery_" + "mode",
            "siliqwen4-v2-b2pro-" + "staging",
            "PRE-" + "AUDIT",
            "TEAM-" + "OPEN",
            '"status": "NOT_' + 'RUN"',
            '"status": "PENDING_' + 'STAGE2"',
        ):
            (leak_dir / "README.md").write_text(f"Clean card with {bad_tok}\n", encoding="utf-8")
            _expect_err("INTERNAL_ID_OR_LEAK_DETECTED", lambda: s2.scan_dir_no_internal_ids_or_leaks(leak_dir))
        (leak_dir / "README.md").write_text("This groundbreaking card works!\n", encoding="utf-8")
        _expect_err("APROS_PROSE_GATE_FAILED", lambda: s2.scan_dir_no_internal_ids_or_leaks(leak_dir))

    return {
        "status": "PASS",
        "min_sqnr_ok": res_ok["sqnr_gate"]["min_sqnr_db"],
        "mean_sqnr_ok": res_ok["sqnr_gate"]["mean_sqnr_db"],
        "fail_gate_code": res_fail["error_code"],
        "codecs_tested": res_ok["sqnr_gate"]["codecs_covered"],
    }


if __name__ == "__main__":
    print(json.dumps(run_all_tests(), sort_keys=True, indent=2))
