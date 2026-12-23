#!/usr/bin/env python3
"""LPI-303A Automated Backend Verification Suite (GPU + CPU fallback + R4 3-mode).

Modes:
  --offline-unit  : Fast pure-unit & synthetic PyTorch hook/schema/pacing/AST checks
                    (passes identically under -I -B, -I -O -B, and -I -B -W error).
  --full          : Full verification on real local checkpoints under heavy_model_loader.lock:
                      1. Geometry extraction on smollm2-360m & qwen2.5-0.5b (+ delta_mode check)
                      2. Exact zero-hook parity (max_abs_diff == 0.0, kl == 0.0)
                      3. Causal verification of ALL 5 ops (scale=0.0, scale=2.5, clamp=+3.0,
                         add_vec, isolate, patch A->B) with determinism + causality checks
                      4. Live HTTP/SSE integration + mid-gen hot hooks + pacing accuracy
                         (tok_per_sec=2.0 -> mean interval in [0.45s, 0.65s]) + pause/step/stop
                      5. Export real app/data/demo_{geometry,capture}_smollm2.json
                      6. Clean unload (VRAM < 50 MiB), port release, disk weight integrity check

ZERO bare assert statements anywhere (R4 compliant).
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import http.client
import json
import math
import os
import queue
import socket
import sys
import tempfile
import threading
import time
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any

os.environ.setdefault("HF_HUB_OFFLINE", "1")
os.environ.setdefault("TRANSFORMERS_OFFLINE", "1")
os.environ.setdefault("PYTORCH_CUDA_ALLOC_CONF", "expandable_segments:True")

SUITE_ROOT = Path(__file__).resolve().parent
if str(SUITE_ROOT) not in sys.path:
    sys.path.insert(0, str(SUITE_ROOT))

import torch
import torch.nn as nn
import torch.nn.functional as F

from geometry_extractor import (
    GeometryBundle,
    checkpoint_disk_fingerprint,
    export_demo_geometry,
    extract_weight_geometry,
    load_hf_model,
    probe_cuda_runtime,
    release_cuda_memory,
)
from hook_engine import (
    ActivationSnapshot,
    HookSession,
    PatchStore,
    TelemetrySession,
    empty_hook_program,
    normalize_hook_program,
    parse_node_id,
)
from live_interp_server import HeavyLoaderLock, InterpEngine, _kl_from_logits, create_server
from weight_groups import WeightGroupStore, build_targets, compute_fingerprint


def _check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFY_FAIL: {msg}")


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(1024 * 1024)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


# ----------------------------------------------------------------------
# R4 Bare-Assert AST Hygiene Check
# ----------------------------------------------------------------------
def check_zero_bare_asserts() -> dict[str, int]:
    targets = [
        SUITE_ROOT / "geometry_extractor.py",
        SUITE_ROOT / "hook_engine.py",
        SUITE_ROOT / "live_interp_server.py",
        SUITE_ROOT / "verify_backend_v2.py",
        SUITE_ROOT / "weight_groups.py",
    ]
    counts: dict[str, int] = {}
    for p in targets:
        tree = ast.parse(p.read_text(encoding="utf-8"), filename=str(p))
        n_assert = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
        counts[p.name] = n_assert
        _check(n_assert == 0, f"{p.name} contains {n_assert} bare assert statements")
    return counts


# ----------------------------------------------------------------------
# Offline Synthetic Unit Tests (R4 3-mode safe, fast)
# ----------------------------------------------------------------------
class _ToyConfig:
    def __init__(self, n_layers: int = 3, d_model: int = 16, n_heads: int = 4, d_mlp: int = 24) -> None:
        self.num_hidden_layers = n_layers
        self.hidden_size = d_model
        self.num_attention_heads = n_heads
        self.head_dim = d_model // n_heads
        self.intermediate_size = d_mlp


class _ToyAttn(nn.Module):
    def __init__(self, d: int) -> None:
        super().__init__()
        self.q_proj = nn.Linear(d, d, bias=False)
        self.o_proj = nn.Linear(d, d, bias=False)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        return self.o_proj(torch.tanh(self.q_proj(x)))


class _ToyMLP(nn.Module):
    def __init__(self, d: int, dm: int) -> None:
        super().__init__()
        self.gate_proj = nn.Linear(d, dm, bias=False)
        self.up_proj = nn.Linear(d, dm, bias=False)
        self.down_proj = nn.Linear(dm, d, bias=False)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        return self.down_proj(F.silu(self.gate_proj(x)) * self.up_proj(x))


class _ToyLayer(nn.Module):
    def __init__(self, d: int, dm: int) -> None:
        super().__init__()
        self.self_attn = _ToyAttn(d)
        self.mlp = _ToyMLP(d, dm)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        h = x + self.self_attn(x)
        return h + self.mlp(h)


class _ToyInner(nn.Module):
    def __init__(self, cfg: _ToyConfig) -> None:
        super().__init__()
        self.layers = nn.ModuleList(
            [_ToyLayer(cfg.hidden_size, cfg.intermediate_size) for _ in range(cfg.num_hidden_layers)]
        )


class _ToyModel(nn.Module):
    def __init__(self, cfg: _ToyConfig) -> None:
        super().__init__()
        self.config = cfg
        self.model = _ToyInner(cfg)
        self.lm_head = nn.Linear(cfg.hidden_size, 32, bias=False)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        h = x
        for layer in self.model.layers:
            h = layer(h)
        return self.lm_head(h)


def _param_sha(m: nn.Module) -> str:
    h = hashlib.sha256()
    for name, p in m.named_parameters():
        h.update(name.encode("utf-8"))
        h.update(p.detach().cpu().contiguous().numpy().tobytes())
    return h.hexdigest()


def run_groups_unit_tests() -> dict[str, Any]:
    """LPI-303C Weight Groups & Lab Notebook verification (offline, ephemeral)."""
    t0 = time.perf_counter()
    results: dict[str, Any] = {}

    with tempfile.TemporaryDirectory(prefix="interp_groups_test_") as tmp_dir:
        groups_dir = Path(tmp_dir) / "groups"
        cache_dir = Path(tmp_dir) / "cache"
        cache_dir.mkdir(parents=True, exist_ok=True)

        # Write a synthetic geometry cache for centroid computation
        synth_geom = {
            "schema": "weight_geometry_v1",
            "model_id": "test-model",
            "nodes": [
                {"id": "L16:mlp:42", "layer": 16, "module": "mlp_neuron", "index": 42,
                 "xyz": [0.3, -0.1, 0.2], "layer_xyz": [0.3, -0.1, 0.03]},
                {"id": "L16:mlp:108", "layer": 16, "module": "mlp_neuron", "index": 108,
                 "xyz": [0.32, -0.18, 0.24], "layer_xyz": [0.32, -0.18, 0.03]},
                {"id": "L17:head:4", "layer": 17, "module": "attn_head", "index": 4,
                 "xyz": [0.31, -0.14, 0.22], "layer_xyz": [0.31, -0.14, 0.06]},
            ],
        }
        (cache_dir / "geom_test-model.json").write_text(json.dumps(synth_geom), encoding="utf-8")

        store = WeightGroupStore(groups_dir, cache_dir=cache_dir)

        # 1. Fingerprint invariant: order-independent & deduplicated
        fp1 = compute_fingerprint("test-model", ["L16:mlp:42", "L16:mlp:108", "L17:head:4"])
        fp2 = compute_fingerprint("test-model", ["L17:head:4", "L16:mlp:42", "L16:mlp:108"])
        fp3 = compute_fingerprint("test-model", ["L16:mlp:42", "L16:mlp:108", "L17:head:4", "L16:mlp:42"])
        _check(fp1 == fp2 == fp3, f"fingerprint not order-independent/dedup: {fp1} {fp2} {fp3}")
        expected_fp = hashlib.sha256("test-model|L16:mlp:108,L16:mlp:42,L17:head:4".encode("utf-8")).hexdigest()
        _check(fp1 == expected_fp, f"fingerprint mismatch: {fp1} != {expected_fp}")
        results["fingerprint_invariant"] = True
        results["fingerprint_sha256"] = fp1

        # 2. build_targets deterministic parsing
        targets = build_targets(["L17:head:4", "L16:mlp:42", "L16:mlp:108", "L16:mlp:42"])
        _check(len(targets) == 2, f"expected 2 targets, got {len(targets)}")
        _check(targets[0] == {"layer": 16, "module": "mlp_neuron", "indices": [42, 108]}, f"bad target[0]: {targets[0]}")
        _check(targets[1] == {"layer": 17, "module": "attn_head", "indices": [4]}, f"bad target[1]: {targets[1]}")
        # Test kind aliases
        t_alias = build_targets(["L5:resid:3", "L5:channel:7", "L6:delta:0"])
        _check(t_alias[0]["module"] == "resid_channel" and t_alias[0]["indices"] == [3, 7], f"resid/channel alias failed: {t_alias}")
        _check(t_alias[1]["module"] == "delta_mode", f"delta alias failed: {t_alias}")
        results["build_targets"] = True

        # 3. Create group with geometry-aware summary
        node_ids = ["L16:mlp:42", "L16:mlp:108", "L17:head:4"]
        g = store.create_group(
            model_id="test-model",
            name="L16-L18 Capital Gate Cluster",
            node_ids=node_ids,
            description="High-norm SwiGLU cluster on upper-right cone",
            color="#f59e0b",
            pinned_overlay=True,
        )
        gid = g["id"]
        _check(g["schema"] == "weight_group_v1", "bad schema")
        _check(g["fingerprint_sha256"] == fp1, "fingerprint mismatch on create")
        _check(g["summary"]["node_count"] == 3, f"bad node_count: {g['summary']}")
        _check(g["summary"]["layers"] == [16, 17], f"bad layers: {g['summary']}")
        _check(g["summary"]["counts_by_module"] == {"mlp_neuron": 2, "attn_head": 1}, f"bad counts: {g['summary']}")
        _check(g["summary"]["centroid_xyz"] != [0.0, 0.0, 0.0], "centroid should be computed from geometry")
        _check(len(g["notes"]) == 0, "expected empty notes")
        results["create_group"] = {"id": gid, "summary": g["summary"]}

        # 4. Persistence across store re-instantiation
        store2 = WeightGroupStore(groups_dir, cache_dir=cache_dir)
        g2 = store2.get_group(gid)
        _check(g2["id"] == gid and g2["name"] == "L16-L18 Capital Gate Cluster", "persistence failed")
        _check(g2["fingerprint_sha256"] == fp1, "fingerprint not persisted")
        results["persistence"] = True

        # 5. Path traversal rejection
        traversal_ids = ["../etc/passwd", "..\\..\\evil", "a/b", "a\\b", ".hidden", "x" * 81, "grp;rm -rf", "grp$(id)"]
        for bad_id in traversal_ids:
            try:
                store2.get_group(bad_id)
                raise RuntimeError(f"VERIFY_FAIL: traversal id {bad_id!r} was not rejected")
            except ValueError:
                pass
            except FileNotFoundError:
                raise RuntimeError(f"VERIFY_FAIL: traversal id {bad_id!r} gave FileNotFoundError instead of ValueError")
        results["path_traversal_rejection"] = {"tested": len(traversal_ids), "all_rejected": True}

        # 6. Update group: mutable fields + node_ids immutability
        g_upd = store2.update_group(gid, {"name": "Renamed Cluster", "color": "#ef4444"})
        _check(g_upd["name"] == "Renamed Cluster", "name update failed")
        _check(g_upd["color"] == "#ef4444", "color update failed")
        _check(g_upd["fingerprint_sha256"] == fp1, "fingerprint changed on metadata-only update!")
        _check(g_upd["node_ids"] == sorted(set(node_ids)), "node_ids changed on metadata-only update!")

        # Update with explicit node_ids -> recomputes fingerprint
        new_nodes = ["L16:mlp:42", "L20:head:0"]
        g_upd2 = store2.update_group(gid, {"node_ids": new_nodes})
        new_fp = compute_fingerprint("test-model", new_nodes)
        _check(g_upd2["fingerprint_sha256"] == new_fp, "fingerprint not recomputed on node_ids update")
        _check(g_upd2["node_ids"] == sorted(set(new_nodes)), "node_ids not updated")
        # Restore original
        store2.update_group(gid, {"node_ids": node_ids, "name": "L16-L18 Capital Gate Cluster", "color": "#f59e0b"})
        results["update_group"] = True

        # 7. Multi-note chronological comparison with structured context
        note1, _ = store2.add_note(
            gid,
            "Gain 2.5x strengthened France/Paris certainty.",
            tags=["gain-sweep", "factual-recall"],
            context={
                "op": "scale", "value": 2.5, "hooks_snapshot": [],
                "prompt": "The capital of France is",
                "baseline_text": " Paris.",
                "steered_text": " Paris, the largest city",
                "mean_kl": 0.1423, "max_ripple_layer": 31,
                "tok_per_sec": 1.0, "capture_id": None,
            },
        )
        time.sleep(0.01)
        note2, _ = store2.add_note(
            gid,
            "Gain 0.0x shifted output toward generic article 'the'.",
            tags=["gain-sweep", "knockout"],
            context={
                "op": "scale", "value": 0.0, "hooks_snapshot": [],
                "prompt": "The capital of France is",
                "baseline_text": " Paris.",
                "steered_text": " the capital",
                "mean_kl": 0.3891, "max_ripple_layer": 28,
                "tok_per_sec": 1.0, "capture_id": None,
            },
        )
        _check(note1["context"]["value"] == 2.5, "note1 context value wrong")
        _check(note2["context"]["value"] == 0.0, "note2 context value wrong")
        _check(note1["ts_utc"] <= note2["ts_utc"], "notes not chronological")

        g_with_notes = store2.get_group(gid)
        _check(len(g_with_notes["notes"]) == 2, f"expected 2 notes, got {len(g_with_notes['notes'])}")
        results["multi_note_chronological"] = {
            "note_count": 2,
            "scale_2.5x_kl": note1["context"]["mean_kl"],
            "scale_0.0x_kl": note2["context"]["mean_kl"],
        }

        # 8. Update & delete note
        store2.update_note(gid, note1["id"], text="Updated: Gain 2.5x strengthened Paris certainty.", tags=["gain-sweep"])
        g_check = store2.get_group(gid)
        n1 = next(n for n in g_check["notes"] if n["id"] == note1["id"])
        _check("Updated" in n1["text"], "note text update failed")
        store2.delete_note(gid, note2["id"])
        g_check2 = store2.get_group(gid)
        _check(len(g_check2["notes"]) == 1, "note delete failed")
        # Re-add note2 for export test
        store2.add_note(gid, "Gain 0.0x shifted output toward generic article 'the'.",
                        tags=["gain-sweep", "knockout"],
                        context={"op": "scale", "value": 0.0, "mean_kl": 0.3891})
        results["note_update_delete"] = True

        # 9. JSON atlas export
        atlas_json = store2.export_atlas(model_id="test-model", fmt="json")
        _check(isinstance(atlas_json, dict), "JSON atlas should be dict")
        _check(atlas_json["schema"] == "weight_cloud_atlas_v1", "bad atlas schema")
        _check(atlas_json["group_count"] == 1, f"bad group_count: {atlas_json['group_count']}")
        _check(len(atlas_json["groups"]) == 1, "bad groups length")
        results["export_json"] = True

        # 10. Markdown atlas export
        atlas_md = store2.export_atlas(model_id="test-model", fmt="md")
        _check(isinstance(atlas_md, str), "MD atlas should be str")
        _check("# Weight Cloud Atlas" in atlas_md, "MD missing title")
        _check("L16-L18 Capital Gate Cluster" in atlas_md, "MD missing group name")
        _check("fingerprint" in atlas_md.lower() or "Fingerprint" in atlas_md, "MD missing fingerprint")
        _check("Lab Notes" in atlas_md, "MD missing Lab Notes section")
        _check("scale 2.5" in atlas_md or "2.5" in atlas_md, "MD missing op context")
        results["export_markdown"] = True

        # 11. List groups with model_id filter + newest-first sort
        g_other = store2.create_group(model_id="other-model", name="Other", node_ids=["L0:head:0"])
        all_groups = store2.list_groups()
        _check(len(all_groups) == 2, f"expected 2 groups, got {len(all_groups)}")
        filtered = store2.list_groups(model_id="test-model")
        _check(len(filtered) == 1 and filtered[0]["id"] == gid, "model_id filter failed")
        # Newest updated first
        _check(all_groups[0]["updated_utc"] >= all_groups[1]["updated_utc"], "not sorted newest-first")
        results["list_groups"] = True

        # 12. Delete group
        store2.delete_group(g_other["id"])
        remaining = store2.list_groups()
        _check(len(remaining) == 1, "delete_group failed")
        results["delete_group"] = True

        # 13. Live ephemeral HTTP round-trip on all 9 /api/groups* routes
        http_groups_dir = Path(tmp_dir) / "http_groups"
        server = create_server(host="127.0.0.1", port=0, captures_dir=Path(tmp_dir) / "caps", groups_dir=http_groups_dir)
        port = int(server.server_address[1])
        base_url = f"http://127.0.0.1:{port}"
        srv_th = threading.Thread(target=server.serve_forever, kwargs={"poll_interval": 0.1}, daemon=True)
        srv_th.start()

        http_results: dict[str, Any] = {}
        try:
            # POST /api/groups (create)
            create_resp = _http_json(base_url, "POST", "/api/groups", {
                "model_id": "http-model",
                "name": "HTTP Test Group",
                "node_ids": ["L16:mlp:42", "L17:head:4"],
                "description": "Created via HTTP",
                "color": "#3b82f6",
            })
            _check(create_resp["ok"] is True, f"HTTP create failed: {create_resp}")
            http_gid = create_resp["group"]["id"]
            http_results["POST_/api/groups"] = True

            # GET /api/groups (list)
            list_resp = _http_json(base_url, "GET", "/api/groups")
            _check(list_resp["ok"] is True and len(list_resp["groups"]) == 1, f"HTTP list failed: {list_resp}")
            http_results["GET_/api/groups"] = True

            # GET /api/groups?model_id=http-model (filter)
            filter_resp = _http_json(base_url, "GET", "/api/groups?model_id=http-model")
            _check(filter_resp["ok"] is True and len(filter_resp["groups"]) == 1, "HTTP filter failed")
            http_results["GET_/api/groups?model_id"] = True

            # GET /api/groups/<id>
            get_resp = _http_json(base_url, "GET", f"/api/groups/{http_gid}")
            _check(get_resp["ok"] is True and get_resp["group"]["id"] == http_gid, f"HTTP get failed: {get_resp}")
            http_results["GET_/api/groups/<id>"] = True

            # PATCH /api/groups/<id>
            patch_resp = _http_json(base_url, "PATCH", f"/api/groups/{http_gid}", {"name": "HTTP Renamed", "color": "#22c55e"})
            _check(patch_resp["ok"] is True and patch_resp["group"]["name"] == "HTTP Renamed", f"HTTP patch failed: {patch_resp}")
            http_results["PATCH_/api/groups/<id>"] = True

            # POST /api/groups/<id>/notes
            note_resp = _http_json(base_url, "POST", f"/api/groups/{http_gid}/notes", {
                "text": "HTTP note with context",
                "tags": ["http-test"],
                "context": {"op": "scale", "value": 1.5, "mean_kl": 0.05},
            })
            _check(note_resp["ok"] is True and note_resp["note"]["text"] == "HTTP note with context", f"HTTP note failed: {note_resp}")
            http_nid = note_resp["note"]["id"]
            http_results["POST_/api/groups/<id>/notes"] = True

            # PATCH /api/groups/<id>/notes/<note_id>
            note_patch = _http_json(base_url, "PATCH", f"/api/groups/{http_gid}/notes/{http_nid}", {"text": "HTTP note updated"})
            _check(note_patch["ok"] is True and note_patch["note"]["text"] == "HTTP note updated", f"HTTP note patch failed: {note_patch}")
            http_results["PATCH_/api/groups/<id>/notes/<note_id>"] = True

            # GET /api/groups/export?format=json
            exp_json = _http_json(base_url, "GET", "/api/groups/export?format=json")
            _check(exp_json["ok"] is True and exp_json["group_count"] == 1, f"HTTP export json failed: {exp_json}")
            http_results["GET_/api/groups/export?format=json"] = True

            # GET /api/groups/export?format=md (raw markdown, not JSON)
            md_req = urllib.request.Request(f"{base_url}/api/groups/export?format=md", method="GET")
            with urllib.request.urlopen(md_req, timeout=10) as md_resp:
                md_body = md_resp.read().decode("utf-8")
                ct = md_resp.headers.get("Content-Type", "")
                cd = md_resp.headers.get("Content-Disposition", "")
            _check("text/markdown" in ct, f"bad content-type: {ct}")
            _check("weight_cloud_atlas.md" in cd, f"bad content-disposition: {cd}")
            _check("# Weight Cloud Atlas" in md_body, "MD body missing title")
            _check("HTTP Renamed" in md_body, "MD body missing group name")
            http_results["GET_/api/groups/export?format=md"] = True

            # DELETE /api/groups/<id>/notes/<note_id>
            note_del = _http_json(base_url, "DELETE", f"/api/groups/{http_gid}/notes/{http_nid}")
            _check(note_del["ok"] is True and note_del["deleted_note"] == http_nid, f"HTTP note delete failed: {note_del}")
            http_results["DELETE_/api/groups/<id>/notes/<note_id>"] = True

            # DELETE /api/groups/<id>
            del_resp = _http_json(base_url, "DELETE", f"/api/groups/{http_gid}")
            _check(del_resp["ok"] is True and del_resp["deleted"] == http_gid, f"HTTP delete failed: {del_resp}")
            http_results["DELETE_/api/groups/<id>"] = True

            # Verify path traversal rejection over HTTP (400)
            try:
                _http_json(base_url, "GET", "/api/groups/../etc/passwd")
                raise RuntimeError("VERIFY_FAIL: HTTP traversal not rejected")
            except urllib.error.HTTPError as he:
                _check(he.code == 400, f"expected 400 for traversal, got {he.code}")
            http_results["HTTP_path_traversal_400"] = True

            # Verify CORS headers include PATCH, DELETE
            options_req = urllib.request.Request(f"{base_url}/api/groups", method="OPTIONS")
            with urllib.request.urlopen(options_req, timeout=10) as opt_resp:
                acam = opt_resp.headers.get("Access-Control-Allow-Methods", "")
            _check("PATCH" in acam and "DELETE" in acam, f"CORS missing PATCH/DELETE: {acam}")
            http_results["CORS_methods"] = acam

            results["http_round_trip"] = http_results
        finally:
            server.engine.sse.close()
            server.shutdown()
            server.server_close()
            srv_th.join(timeout=3.0)

        # Verify ephemeral port cleanly closed
        with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s_chk:
            err_code = s_chk.connect_ex(("127.0.0.1", port))
            _check(err_code != 0, f"HTTP server port {port} still accepting connections after shutdown!")
        results["http_server_cleanly_stopped"] = True

    results["elapsed_s"] = round(time.perf_counter() - t0, 3)
    return results


def run_offline_unit_tests() -> dict[str, Any]:
    t0 = time.perf_counter()
    assert_counts = check_zero_bare_asserts()

    # 1. Schema normalization & training-phase slot preservation
    hp = normalize_hook_program({
        "schema": "hook_program_v1",
        "phase": "inference",
        "ops": [
            {
                "id": "h1",
                "op": "scale",
                "value": 0.0,
                "enabled": True,
                "target": {"node_ids": ["L0:head:1", "L1:mlp:3"]},
                "grad_mask": "freeze_off_target",
            }
        ],
    })
    _check(hp["phase_meta"]["training_ready"] is True, "training_ready metadata missing")
    _check(hp["ops"][0]["grad_mask"] == "freeze_off_target", "training slot not preserved")
    _check(parse_node_id("L18:head:4") == (18, "attn_head", 4), "parse_node_id head failed")
    _check(parse_node_id("L7:delta:2") == (7, "delta_mode", 2), "parse_node_id delta failed")

    # 2. Synthetic PyTorch model exact parity + ALL 5 surgical ops + zero weight mutation
    torch.manual_seed(42)
    cfg = _ToyConfig()
    model = _ToyModel(cfg).eval()
    sha_before = _param_sha(model)
    x_a = torch.randn(1, 4, cfg.hidden_size)
    x_b = torch.randn(1, 3, cfg.hidden_size)

    with torch.no_grad():
        y_base_a = model(x_a)
        y_base_b = model(x_b)

    # Zero-hook parity (empty ops & disabled op)
    with HookSession(model, "causal", empty_hook_program()):
        with torch.no_grad():
            y_empty = model(x_a)
    diff_empty = float((y_empty - y_base_a).abs().max().item())
    _check(diff_empty == 0.0, f"zero-hook parity failed: {diff_empty}")

    disabled_hp = {
        "schema": "hook_program_v1",
        "phase": "inference",
        "ops": [{
            "id": "dis",
            "op": "scale",
            "value": 0.0,
            "enabled": False,
            "target": {"layer": 1, "module": "attn_head", "indices": [0, 1]},
        }],
    }
    with HookSession(model, "causal", disabled_hp):
        with torch.no_grad():
            y_dis = model(x_a)
    _check(float((y_dis - y_base_a).abs().max().item()) == 0.0, "disabled-hook parity failed")

    # Test all 5 ops on synthetic model
    syn_ops = [
        ("scale_ko", {"op": "scale", "value": 0.0, "target": {"layer": 1, "module": "attn_head", "indices": [0, 2]}}),
        ("scale_amp", {"op": "scale", "value": 2.5, "target": {"layer": 1, "module": "mlp_neuron", "indices": [0, 1, 2, 3]}}),
        ("clamp", {"op": "clamp", "value": 3.0, "target": {"layer": 1, "module": "mlp_neuron", "indices": [2, 5, 8]}}),
        ("add_vec", {"op": "add_vec", "value": 2.0, "target": {"layer": 1, "module": "attn_head", "indices": [1]}}),
        ("isolate", {"op": "isolate", "value": 1.0, "target": {"layer": 1, "module": "attn_head", "indices": [0]}}),
        ("resid_clamp", {"op": "clamp", "value": -2.5, "target": {"layer": 1, "module": "resid_channel", "indices": [0, 3]}}),
    ]
    op_diffs: dict[str, float] = {}
    for name, op_body in syn_ops:
        prog = {"schema": "hook_program_v1", "phase": "inference", "ops": [{"id": name, "enabled": True, **op_body}]}
        with HookSession(model, "causal", prog):
            with torch.no_grad():
                y1 = model(x_a)
        with HookSession(model, "causal", prog):
            with torch.no_grad():
                y2 = model(x_a)
        d_eff = float((y1 - y_base_a).abs().max().item())
        d_rep = float((y1 - y2).abs().max().item())
        _check(d_eff > 1e-4, f"synthetic op {name} had negligible effect {d_eff}")
        _check(d_rep == 0.0, f"synthetic op {name} non-deterministic: {d_rep}")
        op_diffs[name] = round(d_eff, 6)

    # Patch A->B via PatchStore + patch_id
    snap = ActivationSnapshot()
    with torch.no_grad():
        h_a = x_a
        for l_i, lay in enumerate(model.model.layers):
            q_act = torch.tanh(lay.self_attn.q_proj(h_a))
            snap.attn_heads[l_i] = q_act[0, -1].view(cfg.num_attention_heads, cfg.head_dim).clone()
            h_a = lay(h_a)
            snap.resid[l_i] = h_a[0, -1].clone()
    pstore = PatchStore()
    prec = snap.extract_patch_record(["L1:head:0", "L1:head:1"], label="A")
    pstore.put(prec)
    patch_prog = {
        "schema": "hook_program_v1",
        "phase": "inference",
        "ops": [{
            "id": "p1",
            "op": "patch",
            "value": 1.0,
            "enabled": True,
            "patch_id": prec["patch_id"],
            "target": {"layer": 1, "module": "attn_head", "indices": [0, 1], "node_ids": ["L1:head:0", "L1:head:1"]},
        }],
    }
    with HookSession(model, "causal", patch_prog, patch_store=pstore):
        with torch.no_grad():
            y_patched = model(x_b)
    d_patch = float((y_patched - y_base_b).abs().max().item())
    _check(d_patch > 1e-4, f"synthetic patch A->B had zero effect: {d_patch}")
    op_diffs["patch"] = round(d_patch, 6)

    # Confirm zero leftover hooks and zero weight mutation
    with torch.no_grad():
        y_post = model(x_a)
    _check(float((y_post - y_base_a).abs().max().item()) == 0.0, "hook leak after context exit!")
    _check(_param_sha(model) == sha_before, "synthetic model weights mutated!")

    # 3. Interruptible pacing response latency test (<15 ms target)
    eng = InterpEngine()
    eng.set_pace({"tok_per_sec": 0.2, "ms_per_layer": 0, "step_mode": "stream"})
    wake_times: list[float] = []

    def _sleeper() -> None:
        t_s = time.perf_counter()
        eng._interruptible_sleep_until(t_s, mode="token")
        wake_times.append(time.perf_counter() - t_s)

    th = threading.Thread(target=_sleeper, daemon=True)
    th.start()
    time.sleep(0.03)
    t_trig = time.perf_counter()
    eng.set_pace({"tok_per_sec": None})
    th.join(timeout=1.0)
    wake_latency_ms = (time.perf_counter() - t_trig) * 1000.0
    _check(not th.is_alive(), "interruptible sleeper did not wake")
    _check(wake_latency_ms < 50.0, f"pace wake latency too slow: {wake_latency_ms:.2f}ms")

    # 4. LPI-303C Weight Groups & Lab Notebook tests
    groups_results = run_groups_unit_tests()

    return {
        "mode": "offline-unit",
        "assert_counts": assert_counts,
        "zero_hook_max_abs_diff": diff_empty,
        "op_diffs": op_diffs,
        "pace_wake_ms": round(wake_latency_ms, 2),
        "weights_unmodified": True,
        "groups": groups_results,
        "elapsed_s": round(time.perf_counter() - t0, 3),
    }


# ----------------------------------------------------------------------
# Full Live Model + HTTP/SSE Verification
# ----------------------------------------------------------------------
def _http_json(base_url: str, method: str, path: str, body: dict[str, Any] | None = None) -> dict[str, Any]:
    data = None if body is None else json.dumps(body).encode("utf-8")
    req = urllib.request.Request(
        f"{base_url}{path}",
        data=data,
        method=method,
        headers={"Content-Type": "application/json"} if data is not None else {},
    )
    with urllib.request.urlopen(req, timeout=120) as resp:
        raw = resp.read().decode("utf-8")
        return json.loads(raw)


def _validate_geometry(bundle: GeometryBundle, expected_mid: str) -> dict[str, Any]:
    g = bundle.geometry
    _check(g["schema"] == "weight_geometry_v1", "wrong geometry schema")
    _check(g["model_id"] == expected_mid, f"wrong model_id {g['model_id']}")
    L = int(g["n_layers"])
    H = int(g["n_heads"])
    d_model = int(g["d_model"])
    d_mlp = int(g["d_mlp"])
    nodes = g["nodes"]
    _check(len(nodes) == L * H + L * 64 + 48 + g["counts"].get("delta_mode", 0), "unexpected node count")
    _check(len(nodes) <= 4500, f"too many nodes: {len(nodes)}")
    var3 = float(g["basis"]["var3"])
    _check(math.isfinite(var3) and 0.0 < var3 <= 1.0, f"invalid var3={var3}")

    for nd in nodes:
        _check(0 <= int(nd["layer"]) < L, f"bad layer on {nd['id']}")
        mod = nd["module"]
        idx = int(nd["index"])
        if mod == "attn_head":
            _check(0 <= idx < H, f"bad head index {idx}")
        elif mod == "mlp_neuron":
            _check(0 <= idx < d_mlp, f"bad mlp index {idx}")
        elif mod == "resid_channel":
            _check(0 <= idx < d_model, f"bad resid index {idx}")
        _check(math.isfinite(nd["norm"]) and nd["norm"] >= 0.0, f"bad norm on {nd['id']}")
        _check(0.0 <= nd["scratchpad_frac"] <= 1.0, f"bad scratchpad_frac on {nd['id']}")
        for key in ("xyz", "layer_xyz"):
            vec = nd[key]
            _check(len(vec) == 3, f"bad {key} len")
            for v in vec:
                _check(math.isfinite(v) and -1.0001 <= v <= 1.0001, f"coord out of bounds: {v}")
    return {
        "model_id": expected_mid,
        "nodes": len(nodes),
        "counts": g["counts"],
        "var3": var3,
        "extract_s": g["basis"]["extract_s"],
    }


def _sse_reader(
    host: str,
    port: int,
    out_q: queue.Queue[tuple[float, str, dict[str, Any]]],
    stop_ev: threading.Event,
) -> None:
    conn = http.client.HTTPConnection(host, port, timeout=5.0)
    try:
        conn.request("GET", "/api/events")
        resp = conn.getresponse()
        ev_name = "message"
        while not stop_ev.is_set():
            line = resp.readline()
            if not line:
                break
            s = line.decode("utf-8", errors="replace").strip()
            if not s or s.startswith(":"):
                continue
            if s.startswith("event:"):
                ev_name = s[len("event:"):].strip()
            elif s.startswith("data:"):
                payload = json.loads(s[len("data:"):].strip())
                out_q.put((time.perf_counter(), ev_name, payload))
    except Exception:
        pass
    finally:
        try:
            conn.close()
        except Exception:
            pass


def run_full_verification(device: str = "auto") -> dict[str, Any]:
    t0 = time.perf_counter()
    report: dict[str, Any] = {
        "cuda_probe": probe_cuda_runtime(),
        "unit": run_offline_unit_tests(),
    }

    with HeavyLoaderLock():
        # 1. Disk integrity pre-check (full SHA-256 on smollm2-360m & qwen2.5-0.5b!)
        fp_pre = {
            "smollm2-360m": checkpoint_disk_fingerprint("smollm2-360m", full_sha256=True),
            "qwen2.5-0.5b": checkpoint_disk_fingerprint("qwen2.5-0.5b", full_sha256=True),
        }

        # 2. Geometry extraction verification on SmolLM2-360M AND Qwen2.5-0.5B (+ streaming delta_mode!)
        g_smol = extract_weight_geometry("smollm2-360m", force_recompute=True, use_cache=True)
        g_smol_cached = extract_weight_geometry("smollm2-360m", force_recompute=False, use_cache=True)
        _check(g_smol.geometry["nodes"][0] == g_smol_cached.geometry["nodes"][0], "cache mismatch")
        g_qwen = extract_weight_geometry("qwen2.5-0.5b", force_recompute=True, use_cache=True)
        g_delta = extract_weight_geometry("qwen2.5-1.5b-instruct", delta_mode=True, use_cache=True)
        _check(g_delta.geometry["counts"]["delta_mode"] == 32, "expected 32 delta_mode nodes on 1.5B-Instruct")

        report["geometry"] = {
            "smollm2-360m": _validate_geometry(g_smol, "smollm2-360m"),
            "qwen2.5-0.5b": _validate_geometry(g_qwen, "qwen2.5-0.5b"),
            "qwen2.5-1.5b-instruct": _validate_geometry(g_delta, "qwen2.5-1.5b-instruct"),
        }

        demo_geom_path = export_demo_geometry("smollm2-360m")
        report["demo_geometry_path"] = str(demo_geom_path)
        report["demo_geometry_sha256"] = _sha256_file(demo_geom_path)

        # 3. Direct PyTorch zero-hook parity + ALL 5 causal ops on real SmolLM2-360M
        model, tok, meta = load_hf_model("smollm2-360m", device=device)
        dev = next(model.parameters()).device
        report["smollm2_load"] = meta

        prompt_a = "The capital of France is the city of Paris, and the capital of Italy is"
        prompt_b = "The capital of Japan is the city of Tokyo, and the capital of France is"
        ids_a = tok(prompt_a, return_tensors="pt").input_ids.to(dev)
        ids_b = tok(prompt_b, return_tensors="pt").input_ids.to(dev)

        def _fwd_with_tel(ids: torch.Tensor, hp: dict[str, Any] | None, pstore: PatchStore | None = None):
            with torch.no_grad():
                if hp is None:
                    with TelemetrySession(model, "causal", g_smol, capture_snapshot=True) as tel:
                        out = model(input_ids=ids, use_cache=False)
                        return out.logits[0, -1, :].float().cpu(), tel
                with HookSession(model, "causal", hp, bundle=g_smol, patch_store=pstore), \
                        TelemetrySession(model, "causal", g_smol, capture_snapshot=True) as tel:
                    out = model(input_ids=ids, use_cache=False)
                    return out.logits[0, -1, :].float().cpu(), tel

        base_logits_a, base_tel_a = _fwd_with_tel(ids_a, None)
        base_logits_b, base_tel_b = _fwd_with_tel(ids_b, None)

        # Exact zero-hook parity
        empty_logits_a, _ = _fwd_with_tel(ids_a, empty_hook_program())
        dis_hp = {
            "schema": "hook_program_v1",
            "phase": "inference",
            "ops": [{
                "id": "disabled",
                "op": "scale",
                "value": 0.0,
                "enabled": False,
                "target": {"layer": 16, "module": "attn_head", "indices": [0, 1, 2]},
            }],
        }
        dis_logits_a, _ = _fwd_with_tel(ids_a, dis_hp)
        zero_diff = float((empty_logits_a - base_logits_a).abs().max().item())
        dis_diff = float((dis_logits_a - base_logits_a).abs().max().item())
        zero_kl = _kl_from_logits(base_logits_a, empty_logits_a)
        _check(zero_diff == 0.0 and dis_diff == 0.0 and zero_kl == 0.0,
               f"real zero-hook parity failed: zero_diff={zero_diff} dis_diff={dis_diff} kl={zero_kl}")
        report["zero_hook_parity"] = {"max_abs_diff": zero_diff, "disabled_diff": dis_diff, "kl": zero_kl}

        # Snapshot A for real cross-patch A->B
        target_layer = 16
        top_mlp_l16 = g_smol.mlp_indices_by_layer[target_layer][:16]
        patch_nodes = [f"L{target_layer}:head:{h}" for h in range(6)] + [
            f"L{target_layer}:mlp:{m}" for m in top_mlp_l16[:8]
        ]
        pstore = PatchStore()
        prec = base_tel_a.snapshot.extract_patch_record(patch_nodes, label="France->Japan", bundle=g_smol)
        pstore.put(prec)

        causal_tests = [
            (
                "scale_0.0_knockout",
                ids_a,
                base_logits_a,
                base_tel_a,
                {
                    "schema": "hook_program_v1",
                    "phase": "inference",
                    "ops": [{
                        "id": "ko",
                        "op": "scale",
                        "value": 0.0,
                        "enabled": True,
                        "target": {"layer": target_layer, "module": "attn_head", "indices": [0, 1, 2, 3, 4]},
                    }],
                },
            ),
            (
                "scale_2.5_amplify",
                ids_a,
                base_logits_a,
                base_tel_a,
                {
                    "schema": "hook_program_v1",
                    "phase": "inference",
                    "ops": [{
                        "id": "amp",
                        "op": "scale",
                        "value": 2.5,
                        "enabled": True,
                        "target": {"layer": target_layer, "module": "mlp_neuron", "indices": top_mlp_l16},
                    }],
                },
            ),
            (
                "clamp_+3.0_poke",
                ids_a,
                base_logits_a,
                base_tel_a,
                {
                    "schema": "hook_program_v1",
                    "phase": "inference",
                    "ops": [{
                        "id": "poke",
                        "op": "clamp",
                        "value": 3.0,
                        "enabled": True,
                        "target": {"layer": target_layer, "module": "mlp_neuron", "indices": top_mlp_l16},
                    }],
                },
            ),
            (
                "add_vec_+4.0",
                ids_a,
                base_logits_a,
                base_tel_a,
                {
                    "schema": "hook_program_v1",
                    "phase": "inference",
                    "ops": [{
                        "id": "addv",
                        "op": "add_vec",
                        "value": 4.0,
                        "enabled": True,
                        "target": {"layer": target_layer, "module": "attn_head", "indices": [0, 1, 2]},
                    }],
                },
            ),
            (
                "isolate_solo",
                ids_a,
                base_logits_a,
                base_tel_a,
                {
                    "schema": "hook_program_v1",
                    "phase": "inference",
                    "ops": [{
                        "id": "iso",
                        "op": "isolate",
                        "value": 1.0,
                        "enabled": True,
                        "target": {"layer": target_layer, "module": "attn_head", "indices": [0, 1]},
                    }],
                },
            ),
            (
                "patch_A_to_B",
                ids_b,
                base_logits_b,
                base_tel_b,
                {
                    "schema": "hook_program_v1",
                    "phase": "inference",
                    "ops": [{
                        "id": "pat",
                        "op": "patch",
                        "value": 1.0,
                        "enabled": True,
                        "patch_id": prec["patch_id"],
                        "target": {"node_ids": patch_nodes},
                    }],
                },
            ),
        ]

        causal_results: dict[str, Any] = {}
        for cname, ids_t, b_log, b_tel, hp in causal_tests:
            s_log_1, s_tel_1 = _fwd_with_tel(ids_t, hp, pstore=pstore)
            s_log_2, _ = _fwd_with_tel(ids_t, hp, pstore=pstore)
            kl = _kl_from_logits(b_log, s_log_1)
            rep_diff = float((s_log_1 - s_log_2).abs().max().item())
            ripples = [
                float((s_tel_1.resid_last[l_i] - b_tel.resid_last[l_i]).norm().item())
                for l_i in range(len(b_tel.resid_last))
            ]
            pre_ripple = max(ripples[:target_layer])
            post_ripple = max(ripples[target_layer:])
            _check(kl > 1e-5, f"{cname}: KL too small ({kl})")
            _check(pre_ripple == 0.0, f"{cname}: acausal upstream ripple {pre_ripple}")
            _check(post_ripple > 1e-4, f"{cname}: missing downstream ripple {post_ripple}")
            _check(rep_diff == 0.0, f"{cname}: non-deterministic repeat diff {rep_diff}")
            causal_results[cname] = {
                "kl": round(kl, 6),
                "pre_layer_ripple": round(pre_ripple, 6),
                "max_downstream_ripple": round(post_ripple, 5),
                "repeat_max_abs_diff": rep_diff,
                "base_top1": tok.decode([int(b_log.argmax().item())]),
                "steered_top1": tok.decode([int(s_log_1.argmax().item())]),
            }
        report["causal_ops"] = causal_results

        # Release direct model before live server integration test
        del model, tok
        release_cuda_memory()

    # 4. Live HTTP/SSE Integration + Mid-Gen Hot-Hook + Pacing Accuracy + Demo Capture
    with tempfile.TemporaryDirectory(prefix="interp_v2_test_caps_") as tmp_caps:
        server = create_server(host="127.0.0.1", port=0, captures_dir=Path(tmp_caps))
        port = int(server.server_address[1])
        base_url = f"http://127.0.0.1:{port}"
        srv_th = threading.Thread(target=server.serve_forever, kwargs={"poll_interval": 0.1}, daemon=True)
        srv_th.start()

        sse_q: queue.Queue[tuple[float, str, dict[str, Any]]] = queue.Queue()
        sse_stop = threading.Event()
        sse_th = threading.Thread(target=_sse_reader, args=("127.0.0.1", port, sse_q, sse_stop), daemon=True)
        sse_th.start()

        try:
            # Verify /api/health & /api/models
            h0 = _http_json(base_url, "GET", "/api/health")
            _check(h0["ok"] is True and h0["mode"] == "live", f"bad health: {h0}")
            models_resp = _http_json(base_url, "GET", "/api/models")
            _check(models_resp["ok"] is True and len(models_resp["models"]) == 6, "expected 6 models")

            # Load SmolLM2-360M via REST
            load_resp = _http_json(base_url, "POST", "/api/model/load", {"model_id": "smollm2-360m", "device": device})
            _check(load_resp["ok"] is True and load_resp["model_id"] == "smollm2-360m", f"load failed: {load_resp}")
            geom_resp = _http_json(base_url, "GET", "/api/geometry")
            _check(geom_resp["ok"] is True and len(geom_resp["nodes"]) == 2576, "bad geometry REST payload")

            # Set pacing to 2.0 tok/s -> target interval 0.50s (must fall in [0.45s, 0.65s])
            pace_resp = _http_json(
                base_url,
                "POST",
                "/api/pace",
                {"tok_per_sec": 2.0, "ms_per_layer": 0, "step_mode": "stream"},
            )
            _check(pace_resp["ok"] is True and pace_resp["pace"]["tok_per_sec"] == 2.0, "pace failed")

            # Drain old SSE messages
            while not sse_q.empty():
                sse_q.get_nowait()

            # Start paced generation with 0 hooks, then hot-inject strong steering hook after token 1!
            run_resp = _http_json(
                base_url,
                "POST",
                "/api/run",
                {
                    "prompt": "The capital of France is Paris, and the capital of Japan is",
                    "max_new_tokens": 6,
                    "run_baseline_diff": True,
                    "temperature": 0.0,
                },
            )
            _check(run_resp["ok"] is True, f"run failed: {run_resp}")

            token_events: list[tuple[float, dict[str, Any]]] = []
            layer_frame_count = 0
            run_done_ev: dict[str, Any] | None = None
            hot_injected = False
            deadline = time.perf_counter() + 25.0

            hot_hook_program = {
                "schema": "hook_program_v1",
                "phase": "inference",
                "ops": [
                    {
                        "id": "hot_ko",
                        "label": "L14-L18 head knockout + MLP poke",
                        "enabled": True,
                        "op": "scale",
                        "value": 0.0,
                        "target": {
                            "layer": 16,
                            "module": "attn_head",
                            "indices": [0, 1, 2, 3, 4, 5],
                            "node_ids": [f"L16:head:{h}" for h in range(6)],
                        },
                    },
                    {
                        "id": "hot_poke",
                        "label": "L18 SwiGLU poke +3.0",
                        "enabled": True,
                        "op": "clamp",
                        "value": 3.0,
                        "target": {
                            "layer": 18,
                            "module": "mlp_neuron",
                            "indices": g_smol.mlp_indices_by_layer[18][:16],
                            "node_ids": [f"L18:mlp:{m}" for m in g_smol.mlp_indices_by_layer[18][:16]],
                        },
                    },
                ],
            }

            while time.perf_counter() < deadline:
                try:
                    ts, ev_name, payload = sse_q.get(timeout=0.5)
                except queue.Empty:
                    continue
                if ev_name == "layer_frame":
                    layer_frame_count += 1
                elif ev_name == "token_emitted":
                    token_events.append((ts, payload))
                    if len(token_events) == 2 and not hot_injected:
                        hot_injected = True
                        hk_resp = _http_json(
                            base_url,
                            "POST",
                            "/api/hooks",
                            {"hook_program": hot_hook_program, "recompute_current": False},
                        )
                        _check(hk_resp["ok"] is True and hk_resp["active_hooks"] == 2, "hot hook failed")
                elif ev_name == "run_done":
                    run_done_ev = payload
                    break

            _check(run_done_ev is not None, "did not receive run_done SSE")
            _check(len(token_events) == 6, f"expected 6 token_emitted events, got {len(token_events)}")
            _check(layer_frame_count == 6 * 32, f"expected 192 layer_frames, got {layer_frame_count}")
            _check(token_events[0][1]["total_kl"] == 0.0, "pre-hook token 0 should have KL==0")
            _check(token_events[1][1]["total_kl"] == 0.0, "pre-hook token 1 should have KL==0")
            post_kls = [ev["total_kl"] for _, ev in token_events[2:]]
            _check(all(k > 0.01 for k in post_kls), f"mid-gen hot hooks did not steer tokens 2..5: {post_kls}")

            intervals = [token_events[i][0] - token_events[i - 1][0] for i in range(1, len(token_events))]
            mean_interval = sum(intervals) / len(intervals)
            _check(0.45 <= mean_interval <= 0.65, f"pacing mean interval {mean_interval:.3f}s outside [0.45, 0.65]")

            # Test Pause / Step Token / Stop interruptibility
            _http_json(base_url, "POST", "/api/pace", {"tok_per_sec": 0.5, "ms_per_layer": 0, "step_mode": "step_token"})
            while not sse_q.empty():
                sse_q.get_nowait()
            _http_json(
                base_url,
                "POST",
                "/api/run",
                {"prompt": "If x + 3 = 8 then x =", "max_new_tokens": 5, "run_baseline_diff": True},
            )
            time.sleep(0.15)
            h_paused = _http_json(base_url, "GET", "/api/health")
            _check(h_paused["state"] == "paused", f"expected paused in step_token mode, got {h_paused['state']}")
            _http_json(base_url, "POST", "/api/control", {"action": "step_token"})
            step_toks = 0
            t_wait_end = time.perf_counter() + 8.0
            while time.perf_counter() < t_wait_end:
                try:
                    _, ev_name, _ = sse_q.get(timeout=0.3)
                    if ev_name == "token_emitted":
                        step_toks += 1
                        break
                except queue.Empty:
                    continue
            _check(step_toks == 1, f"step_token emitted {step_toks} tokens")
            t_stop = time.perf_counter()
            stop_resp = _http_json(base_url, "POST", "/api/control", {"action": "stop"})
            stop_ms = (time.perf_counter() - t_stop) * 1000.0
            _check(stop_resp["ok"] is True and stop_resp["state"] == "idle", f"stop failed: {stop_resp}")

            # Generate clean steered demo run (8 tokens, max speed) and export demo_capture_smollm2.json
            _http_json(base_url, "POST", "/api/pace", {"tok_per_sec": None, "ms_per_layer": 0, "step_mode": "stream"})
            _http_json(base_url, "POST", "/api/hooks", {"hook_program": hot_hook_program, "recompute_current": False})
            while not sse_q.empty():
                sse_q.get_nowait()
            _http_json(
                base_url,
                "POST",
                "/api/run",
                {
                    "prompt": "The capital of France is Paris, and the capital of Japan is",
                    "max_new_tokens": 8,
                    "run_baseline_diff": True,
                    "temperature": 0.0,
                },
            )
            demo_done = None
            t_demo_end = time.perf_counter() + 20.0
            while time.perf_counter() < t_demo_end:
                try:
                    _, ev_name, payload = sse_q.get(timeout=0.5)
                    if ev_name == "run_done":
                        demo_done = payload
                        break
                except queue.Empty:
                    continue
            _check(demo_done is not None, "demo capture run did not complete")

            # Test patch snapshot, capture save, capture list, capture get, capture replay
            snap_resp = _http_json(
                base_url,
                "POST",
                "/api/patch/snapshot",
                {"node_ids": [f"L16:head:{h}" for h in range(4)], "label": "DemoA"},
            )
            _check(snap_resp["ok"] is True and snap_resp["dim"] > 0, f"snapshot failed: {snap_resp}")

            cap_save = _http_json(
                base_url,
                "POST",
                "/api/capture/save",
                {"label": "SmolLM2-360M Live L16 KO + L18 SwiGLU Poke", "run_deep_probes": True},
            )
            _check(cap_save["ok"] is True and cap_save["capture_id"], f"capture save failed: {cap_save}")
            cap_id = cap_save["capture_id"]

            cap_list = _http_json(base_url, "GET", "/api/captures")
            _check(any(c["id"] == cap_id for c in cap_list["captures"]), "saved capture missing from list")
            cap_full = _http_json(base_url, "GET", f"/api/captures/{cap_id}")
            _check(cap_full["ok"] is True and cap_full["schema"] == "interp_capture_v2", "bad capture payload")
            _check(len(cap_full["ripple_by_layer"]) == 32, "bad ripple length")
            _check(cap_full["deep_probes"] is not None, "missing deep_probes")

            replay_resp = _http_json(base_url, "POST", f"/api/captures/{cap_id}/replay", {})
            _check(replay_resp["ok"] is True and len(replay_resp["hook_program"]["ops"]) == 2, "replay failed")

            # Export app/data/demo_capture_smollm2.json (strip top-level 'ok' key for pure schema JSON)
            demo_cap_payload = {k: v for k, v in cap_full.items() if k != "ok"}
            demo_cap_path = SUITE_ROOT / "app" / "data" / "demo_capture_smollm2.json"
            demo_cap_path.parent.mkdir(parents=True, exist_ok=True)
            demo_cap_path.write_text(
                json.dumps(demo_cap_payload, separators=(",", ":"), ensure_ascii=True),
                encoding="utf-8",
            )
            report["demo_capture_path"] = str(demo_cap_path)
            report["demo_capture_sha256"] = _sha256_file(demo_cap_path)

            # Unload model and verify VRAM < 50 MiB
            unload_resp = _http_json(base_url, "POST", "/api/model/unload", {})
            _check(unload_resp["ok"] is True and unload_resp["loaded_model"] is None, "unload failed")
            _check(float(unload_resp["vram_mib"]) < 50.0, f"VRAM after unload >= 50 MiB: {unload_resp['vram_mib']}")

            report["http_sse_integration"] = {
                "port_tested": port,
                "layer_frames_received": layer_frame_count,
                "tokens_received": len(token_events),
                "pre_hook_kls": [token_events[0][1]["total_kl"], token_events[1][1]["total_kl"]],
                "post_hot_hook_kls": post_kls,
                "pacing_target_tps": 2.0,
                "pacing_intervals_s": [round(x, 4) for x in intervals],
                "pacing_mean_interval_s": round(mean_interval, 4),
                "stop_latency_ms": round(stop_ms, 2),
                "demo_capture_mean_kl": cap_save["mean_kl"],
                "demo_capture_max_ripple_layer": cap_save["max_ripple_layer"],
                "demo_baseline_text": demo_cap_payload["baseline_text"],
                "demo_steered_text": demo_cap_payload["generated_text"],
                "unload_vram_mib": unload_resp["vram_mib"],
            }
        finally:
            sse_stop.set()
            server.engine.sse.close()
            server.shutdown()
            server.server_close()
            srv_th.join(timeout=3.0)
            sse_th.join(timeout=3.0)

        # Verify ephemeral port cleanly closed
        with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s_chk:
            err_code = s_chk.connect_ex(("127.0.0.1", port))
            _check(err_code != 0, f"server port {port} still accepting connections after shutdown!")

    # 5. Disk integrity post-check (full SHA-256)
    fp_post = {
        "smollm2-360m": checkpoint_disk_fingerprint("smollm2-360m", full_sha256=True),
        "qwen2.5-0.5b": checkpoint_disk_fingerprint("qwen2.5-0.5b", full_sha256=True),
    }
    for mid in ("smollm2-360m", "qwen2.5-0.5b"):
        _check(fp_pre[mid]["full_sha256"] == fp_post[mid]["full_sha256"], f"disk sha changed for {mid}!")
        _check(fp_pre[mid]["mtime_ns"] == fp_post[mid]["mtime_ns"], f"disk mtime changed for {mid}!")

    final_vram = release_cuda_memory()
    _check(final_vram < 50.0, f"final VRAM {final_vram} MiB >= 50 MiB")
    report["weights_disk_unmodified"] = True
    report["checkpoint_full_sha256"] = {k: v["full_sha256"] for k, v in fp_post.items()}
    report["final_vram_mib"] = final_vram
    report["total_elapsed_s"] = round(time.perf_counter() - t0, 3)
    return report


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify LPI-303A Interp-Suite v2 backend")
    parser.add_argument("--offline-unit", action="store_true", help="Run fast offline unit tests only")
    parser.add_argument("--full", action="store_true", help="Run full real-model + HTTP/SSE suite")
    parser.add_argument("--device", default="auto", choices=["auto", "cuda", "cpu"])
    parser.add_argument("--json-out", default="", help="Optional path to write verification report JSON")
    args = parser.parse_args(argv)

    if args.offline_unit and not args.full:
        res = run_offline_unit_tests()
    else:
        res = run_full_verification(device=args.device)

    text = json.dumps(res, indent=2, sort_keys=True)
    if args.json_out:
        Path(args.json_out).write_text(text + "\n", encoding="utf-8")
    print(text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
