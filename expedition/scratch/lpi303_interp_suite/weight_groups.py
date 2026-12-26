#!/usr/bin/env python3
"""LPI-303C Persistent Saved Weight Groups & Experiment Lab Notebook (`weight_group_v1`).

Pure Python stdlib only. Thread-safe atomic JSON disk store for named weight-node
groups with canonical SHA-256 fingerprints, deterministic target parsing, geometry-
aware summaries, chronological lab notes, and JSON/Markdown atlas export.

Zero bare assert statements (R4 3-mode safe).
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import tempfile
import threading
import uuid
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

GROUP_ID_RE = re.compile(r"^[A-Za-z0-9_-]{1,80}$")
NODE_ID_RE = re.compile(r"^L(\d+):(head|mlp|resid|channel|delta):(\d+)$")

KIND_TO_MODULE = {
    "head": "attn_head",
    "mlp": "mlp_neuron",
    "resid": "resid_channel",
    "channel": "resid_channel",
    "delta": "delta_mode",
}

MUTABLE_GROUP_FIELDS = ("name", "description", "color", "pinned_overlay")


def _utc_now_iso() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _ts_tag() -> str:
    return datetime.now(timezone.utc).strftime("%Y%m%d_%H%M%S")


def compute_fingerprint(model_id: str, node_ids: list[str]) -> str:
    """Canonical SHA-256: sha256(f"{model_id}|" + ",".join(sorted(set(node_ids))))."""
    canonical = f"{model_id}|" + ",".join(sorted(set(str(n) for n in node_ids)))
    return hashlib.sha256(canonical.encode("utf-8")).hexdigest()


def build_targets(node_ids: list[str]) -> list[dict[str, Any]]:
    """Parse 'L<layer>:<kind>:<idx>' node_ids into deterministic sorted targets.

    kind mapping: head->attn_head, mlp->mlp_neuron, resid/channel->resid_channel,
    delta->delta_mode. Returns [{"layer", "module", "indices"}] sorted by
    (layer, module) with deduplicated sorted indices.
    """
    grouped: dict[tuple[int, str], set[int]] = {}
    for nid in node_ids:
        m = NODE_ID_RE.match(str(nid).strip())
        if m is None:
            raise ValueError(f"Invalid node_id {nid!r}; expected 'L<layer>:<kind>:<idx>'")
        layer = int(m.group(1))
        module = KIND_TO_MODULE[m.group(2)]
        idx = int(m.group(3))
        grouped.setdefault((layer, module), set()).add(idx)
    targets: list[dict[str, Any]] = []
    for (layer, module), indices in sorted(grouped.items()):
        targets.append({
            "layer": layer,
            "module": module,
            "indices": sorted(indices),
        })
    return targets


class WeightGroupStore:
    """Thread-safe atomic disk store for `groups/<group_id>.json` weight group records."""

    def __init__(self, groups_dir: Path, cache_dir: Path | None = None) -> None:
        self.groups_dir = Path(groups_dir)
        self.groups_dir.mkdir(parents=True, exist_ok=True)
        self.cache_dir = Path(cache_dir) if cache_dir is not None else self.groups_dir.parent / "cache"
        self._lock = threading.RLock()
        self._geom_cache: dict[str, dict[str, Any] | None] = {}

    # ------------------------------------------------------------------
    # Internal helpers
    # ------------------------------------------------------------------
    def _validate_id(self, raw_id: str) -> str:
        gid = str(raw_id).strip()
        if not GROUP_ID_RE.match(gid):
            raise ValueError(
                f"Invalid id {raw_id!r}; must match ^[A-Za-z0-9_-]{{1,80}}$ (path traversal rejected)"
            )
        return gid

    def _group_path(self, group_id: str) -> Path:
        return self.groups_dir / f"{group_id}.json"

    def _load_geometry(self, model_id: str) -> dict[str, Any] | None:
        if model_id in self._geom_cache:
            return self._geom_cache[model_id]
        geom: dict[str, Any] | None = None
        geom_path = self.cache_dir / f"geom_{model_id}.json"
        if geom_path.is_file():
            try:
                loaded = json.loads(geom_path.read_text(encoding="utf-8"))
                if isinstance(loaded, dict):
                    geom = loaded
            except Exception:
                geom = None
        self._geom_cache[model_id] = geom
        return geom

    def _compute_summary(
        self,
        model_id: str,
        node_ids: list[str],
        targets: list[dict[str, Any]],
        geometry: dict[str, Any] | None = None,
    ) -> dict[str, Any]:
        geom = geometry if geometry is not None else self._load_geometry(model_id)
        layers = sorted({int(t["layer"]) for t in targets})
        counts_by_module: dict[str, int] = {}
        for t in targets:
            mod = str(t["module"])
            counts_by_module[mod] = counts_by_module.get(mod, 0) + len(t["indices"])

        centroid_xyz = [0.0, 0.0, 0.0]
        centroid_layer_xyz = [0.0, 0.0, 0.0]

        if geom is not None:
            nodes = geom.get("nodes") or []
            node_map = {str(n.get("id")): n for n in nodes if isinstance(n, dict)}
            xs: list[float] = []
            ys: list[float] = []
            zs: list[float] = []
            lxs: list[float] = []
            lys: list[float] = []
            lzs: list[float] = []
            for nid in node_ids:
                nd = node_map.get(str(nid))
                if nd is None:
                    continue
                xyz = nd.get("xyz") or [0.0, 0.0, 0.0]
                lxyz = nd.get("layer_xyz") or [0.0, 0.0, 0.0]
                if len(xyz) >= 3:
                    xs.append(float(xyz[0]))
                    ys.append(float(xyz[1]))
                    zs.append(float(xyz[2]))
                if len(lxyz) >= 3:
                    lxs.append(float(lxyz[0]))
                    lys.append(float(lxyz[1]))
                    lzs.append(float(lxyz[2]))
            n = len(xs)
            if n > 0:
                centroid_xyz = [
                    round(sum(xs) / n, 5),
                    round(sum(ys) / n, 5),
                    round(sum(zs) / n, 5),
                ]
            nl = len(lxs)
            if nl > 0:
                centroid_layer_xyz = [
                    round(sum(lxs) / nl, 5),
                    round(sum(lys) / nl, 5),
                    round(sum(lzs) / nl, 5),
                ]

        return {
            "node_count": len(set(str(n) for n in node_ids)),
            "layers": layers,
            "counts_by_module": counts_by_module,
            "centroid_xyz": centroid_xyz,
            "centroid_layer_xyz": centroid_layer_xyz,
        }

    def _atomic_write(self, group_id: str, data: dict[str, Any]) -> None:
        path = self._group_path(group_id)
        fd, tmp_name = tempfile.mkstemp(
            dir=str(self.groups_dir), prefix=".tmp_", suffix=".json"
        )
        try:
            with os.fdopen(fd, "w", encoding="utf-8") as f:
                json.dump(data, f, separators=(",", ":"), ensure_ascii=True)
            os.replace(tmp_name, path)
        except Exception:
            try:
                os.unlink(tmp_name)
            except OSError:
                pass
            raise

    def _read_group(self, group_id: str) -> dict[str, Any]:
        path = self._group_path(group_id)
        if not path.is_file():
            raise FileNotFoundError(f"Group {group_id!r} not found")
        data = json.loads(path.read_text(encoding="utf-8"))
        if not isinstance(data, dict):
            raise ValueError(f"Group file {group_id!r} is not a JSON object")
        return data

    # ------------------------------------------------------------------
    # CRUD
    # ------------------------------------------------------------------
    def list_groups(self, model_id: str | None = None) -> list[dict[str, Any]]:
        with self._lock:
            groups: list[dict[str, Any]] = []
            for p in sorted(self.groups_dir.glob("*.json")):
                if p.name.startswith(".tmp_"):
                    continue
                try:
                    g = json.loads(p.read_text(encoding="utf-8"))
                    if not isinstance(g, dict):
                        continue
                    if model_id is not None and g.get("model_id") != model_id:
                        continue
                    groups.append(g)
                except Exception:
                    continue
            groups.sort(key=lambda g: str(g.get("updated_utc", "")), reverse=True)
            return groups

    def create_group(
        self,
        model_id: str,
        name: str,
        node_ids: list[str],
        description: str = "",
        color: str = "#f59e0b",
        pinned_overlay: bool = True,
        geometry: dict[str, Any] | None = None,
    ) -> dict[str, Any]:
        with self._lock:
            if not node_ids:
                raise ValueError("node_ids must be a non-empty list")
            clean_ids = sorted(set(str(n).strip() for n in node_ids if str(n).strip()))
            if not clean_ids:
                raise ValueError("node_ids must be a non-empty list")
            targets = build_targets(clean_ids)
            fp = compute_fingerprint(model_id, clean_ids)
            summary = self._compute_summary(model_id, clean_ids, targets, geometry=geometry)
            now = _utc_now_iso()
            group_id = f"grp_{_ts_tag()}_{uuid.uuid4().hex[:6]}"
            group: dict[str, Any] = {
                "schema": "weight_group_v1",
                "id": group_id,
                "model_id": str(model_id),
                "name": str(name),
                "description": str(description),
                "color": str(color),
                "pinned_overlay": bool(pinned_overlay),
                "created_utc": now,
                "updated_utc": now,
                "node_ids": clean_ids,
                "targets": targets,
                "fingerprint_sha256": fp,
                "summary": summary,
                "notes": [],
            }
            self._atomic_write(group_id, group)
            return group

    def get_group(self, group_id: str) -> dict[str, Any]:
        gid = self._validate_id(group_id)
        with self._lock:
            return self._read_group(gid)

    def update_group(
        self,
        group_id: str,
        patch: dict[str, Any],
        geometry: dict[str, Any] | None = None,
    ) -> dict[str, Any]:
        gid = self._validate_id(group_id)
        with self._lock:
            group = self._read_group(gid)
            for k in MUTABLE_GROUP_FIELDS:
                if k in patch:
                    group[k] = patch[k]
            if "node_ids" in patch:
                raw_ids = patch["node_ids"]
                if not isinstance(raw_ids, list) or not raw_ids:
                    raise ValueError("node_ids must be a non-empty list")
                clean_ids = sorted(set(str(n).strip() for n in raw_ids if str(n).strip()))
                if not clean_ids:
                    raise ValueError("node_ids must be a non-empty list")
                targets = build_targets(clean_ids)
                group["node_ids"] = clean_ids
                group["targets"] = targets
                group["fingerprint_sha256"] = compute_fingerprint(group["model_id"], clean_ids)
                group["summary"] = self._compute_summary(
                    group["model_id"], clean_ids, targets, geometry=geometry
                )
            group["updated_utc"] = _utc_now_iso()
            self._atomic_write(gid, group)
            return group

    def delete_group(self, group_id: str) -> str:
        gid = self._validate_id(group_id)
        with self._lock:
            path = self._group_path(gid)
            if not path.is_file():
                raise FileNotFoundError(f"Group {gid!r} not found")
            path.unlink()
            return gid

    # ------------------------------------------------------------------
    # Notes (Lab Notebook)
    # ------------------------------------------------------------------
    def add_note(
        self,
        group_id: str,
        text: str,
        tags: list[str] | None = None,
        context: dict[str, Any] | None = None,
    ) -> tuple[dict[str, Any], dict[str, Any]]:
        gid = self._validate_id(group_id)
        with self._lock:
            group = self._read_group(gid)
            now = _utc_now_iso()
            note_id = f"note_{_ts_tag()}_{uuid.uuid4().hex[:6]}"
            note: dict[str, Any] = {
                "id": note_id,
                "ts_utc": now,
                "text": str(text),
                "tags": [str(t) for t in tags] if tags else [],
                "context": dict(context) if context else {},
            }
            notes = group.get("notes")
            if not isinstance(notes, list):
                notes = []
                group["notes"] = notes
            notes.append(note)
            group["updated_utc"] = now
            self._atomic_write(gid, group)
            return note, group

    def update_note(
        self,
        group_id: str,
        note_id: str,
        text: str | None = None,
        tags: list[str] | None = None,
    ) -> dict[str, Any]:
        gid = self._validate_id(group_id)
        nid = self._validate_id(note_id)
        with self._lock:
            group = self._read_group(gid)
            notes = group.get("notes") or []
            found: dict[str, Any] | None = None
            for n in notes:
                if isinstance(n, dict) and n.get("id") == nid:
                    found = n
                    break
            if found is None:
                raise FileNotFoundError(f"Note {nid!r} not found in group {gid!r}")
            if text is not None:
                found["text"] = str(text)
            if tags is not None:
                found["tags"] = [str(t) for t in tags]
            group["updated_utc"] = _utc_now_iso()
            self._atomic_write(gid, group)
            return found

    def delete_note(self, group_id: str, note_id: str) -> str:
        gid = self._validate_id(group_id)
        nid = self._validate_id(note_id)
        with self._lock:
            group = self._read_group(gid)
            notes = group.get("notes") or []
            new_notes = [n for n in notes if not (isinstance(n, dict) and n.get("id") == nid)]
            if len(new_notes) == len(notes):
                raise FileNotFoundError(f"Note {nid!r} not found in group {gid!r}")
            group["notes"] = new_notes
            group["updated_utc"] = _utc_now_iso()
            self._atomic_write(gid, group)
            return nid

    # ------------------------------------------------------------------
    # Atlas Export
    # ------------------------------------------------------------------
    def export_atlas(self, model_id: str | None = None, fmt: str = "json") -> dict[str, Any] | str:
        groups = self.list_groups(model_id=model_id)
        fmt_clean = str(fmt).strip().lower()
        if fmt_clean == "json":
            return {
                "schema": "weight_cloud_atlas_v1",
                "exported_utc": _utc_now_iso(),
                "model_id": model_id,
                "group_count": len(groups),
                "groups": groups,
            }
        if fmt_clean == "md":
            return self._render_markdown(groups, model_id)
        raise ValueError(f"Unsupported export format {fmt!r}; expected 'json' or 'md'")

    def _render_markdown(self, groups: list[dict[str, Any]], model_id: str | None) -> str:
        lines: list[str] = []
        lines.append("# Weight Cloud Atlas & Lab Notebook")
        lines.append("")
        lines.append(f"- Exported: `{_utc_now_iso()}`")
        lines.append(f"- Model filter: `{model_id or 'all'}`")
        lines.append(f"- Groups: **{len(groups)}**")
        lines.append("")
        for g in groups:
            name = g.get("name") or g.get("id") or "unnamed"
            lines.append(f"## {name}")
            lines.append("")
            lines.append(f"- **ID:** `{g.get('id', '')}`")
            lines.append(f"- **Model:** `{g.get('model_id', '')}`")
            lines.append(f"- **Color:** `{g.get('color', '')}`")
            fp = str(g.get("fingerprint_sha256", ""))
            lines.append(f"- **Fingerprint:** `{fp[:16]}...`")
            lines.append(f"- **Created:** {g.get('created_utc', '')}")
            lines.append(f"- **Updated:** {g.get('updated_utc', '')}")
            desc = str(g.get("description") or "").strip()
            if desc:
                lines.append(f"- **Description:** {desc}")
            s = g.get("summary") or {}
            node_count = s.get("node_count", 0)
            layers = s.get("layers") or []
            lines.append(f"- **Nodes:** {node_count} across layers {layers}")
            cbm = s.get("counts_by_module") or {}
            if cbm:
                mod_str = ", ".join(f"{k}={v}" for k, v in sorted(cbm.items()))
                lines.append(f"- **Modules:** {mod_str}")
            cxyz = s.get("centroid_xyz") or [0, 0, 0]
            lines.append(f"- **Centroid (xyz):** {cxyz}")
            lines.append("")
            notes = g.get("notes") or []
            if notes:
                lines.append("### Lab Notes")
                lines.append("")
                for n in notes:
                    if not isinstance(n, dict):
                        continue
                    ts = n.get("ts_utc", "")
                    text = n.get("text", "")
                    lines.append(f"- **{ts}** — {text}")
                    tags = n.get("tags") or []
                    if tags:
                        lines.append(f"  - Tags: {', '.join(str(t) for t in tags)}")
                    ctx = n.get("context") or {}
                    if isinstance(ctx, dict) and ctx:
                        op = ctx.get("op")
                        val = ctx.get("value")
                        if op is not None:
                            lines.append(f"  - Op: `{op} {val}`")
                        if ctx.get("mean_kl") is not None:
                            lines.append(f"  - Mean KL: {ctx.get('mean_kl')}")
                        if ctx.get("max_ripple_layer") is not None:
                            lines.append(f"  - Max ripple layer: {ctx.get('max_ripple_layer')}")
                        prompt = ctx.get("prompt")
                        if prompt:
                            lines.append(f"  - Prompt: `{prompt}`")
                lines.append("")
            else:
                lines.append("_No notes yet._")
                lines.append("")
        return "\n".join(lines)
