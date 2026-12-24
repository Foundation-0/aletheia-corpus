#!/usr/bin/env python3
"""LPI-303A Surgical Forward-Hook Steering & Telemetry Engine (`hook_program_v1`).

Implements ALL 5 surgical runtime operators strictly via PyTorch forward hooks
with guaranteed `try/finally` removal and ZERO weight mutation:
  - `scale`   : multiplicative gain / knockout (`0.0..3.0`) on attn heads, MLP neurons,
                residual channels, or delta modes
  - `clamp`   : electrode clamp (`-3.0..+3.0`) forcing selected activations to `value`
  - `add_vec` : residual write-direction injection (`+value * unit_write_dir`)
  - `isolate` : solo mode muting all non-selected heads/neurons/channels in targeted layer(s)
  - `patch`   : cross-patch (`A -> B`) injecting snapshotted activations from a prior pass

Phase-agnostic `hook_program_v1` (`phase="inference"`, preserving optional training-phase
metadata slots for future backward-grad / optimizer-step sculpting).
Exact zero-hook parity (`max_abs_diff == 0.0` when `ops == []` or all disabled).
Zero bare assert statements (R4 3-mode safe).
"""
from __future__ import annotations

import math
import re
import uuid
from dataclasses import dataclass, field
from typing import Any

import torch

from geometry_extractor import EPS, GeometryBundle

VALID_OPS = frozenset({"scale", "clamp", "add_vec", "isolate", "patch"})
VALID_MODULES = frozenset({"attn_head", "mlp_neuron", "resid_channel", "delta_mode"})
VALID_PHASES = frozenset({"inference", "backward_grad", "optimizer_step"})

_NODE_ID_RE = re.compile(r"^L(\d+):(head|mlp|resid|delta):(\d+)$")
_KIND_TO_MODULE = {
    "head": "attn_head",
    "mlp": "mlp_neuron",
    "resid": "resid_channel",
    "delta": "delta_mode",
}
_MODULE_TO_KIND = {v: k for k, v in _KIND_TO_MODULE.items()}


def parse_node_id(node_id: str) -> tuple[int, str, int] | None:
    """Parse canonical node_id 'L18:head:4' -> (18, 'attn_head', 4)."""
    m = _NODE_ID_RE.match(str(node_id).strip())
    if m is None:
        return None
    return int(m.group(1)), _KIND_TO_MODULE[m.group(2)], int(m.group(3))


def make_node_id(layer: int, module: str, index: int) -> str:
    kind = _MODULE_TO_KIND.get(module)
    if kind is None:
        raise ValueError(f"Unknown module {module!r}")
    return f"L{int(layer)}:{kind}:{int(index)}"


def empty_hook_program(phase: str = "inference") -> dict[str, Any]:
    return {
        "schema": "hook_program_v1",
        "phase": phase,
        "ops": [],
        "phase_meta": {
            "training_ready": True,
            "supported_future_phases": ["backward_grad", "optimizer_step"],
        },
    }


def normalize_hook_program(raw: dict[str, Any] | None) -> dict[str, Any]:
    """Validate and normalize an incoming `hook_program_v1` payload."""
    if raw is None:
        return empty_hook_program()
    if not isinstance(raw, dict):
        raise ValueError("hook_program must be a JSON object")
    if "hook_program" in raw and isinstance(raw["hook_program"], dict) and "ops" not in raw:
        raw = raw["hook_program"]

    schema = str(raw.get("schema") or "hook_program_v1")
    if schema != "hook_program_v1":
        raise ValueError(f"Unsupported hook program schema {schema!r}; expected 'hook_program_v1'")
    phase = str(raw.get("phase") or "inference")
    if phase not in VALID_PHASES:
        raise ValueError(f"Unsupported phase {phase!r}; expected one of {sorted(VALID_PHASES)}")

    raw_ops = raw.get("ops", [])
    if not isinstance(raw_ops, list):
        raise ValueError("hook_program.ops must be a list")

    norm_ops: list[dict[str, Any]] = []
    for idx_i, item in enumerate(raw_ops):
        if not isinstance(item, dict):
            raise ValueError(f"ops[{idx_i}] must be a dict")
        op_name = str(item.get("op", "")).strip().lower()
        if op_name not in VALID_OPS:
            raise ValueError(f"ops[{idx_i}].op={op_name!r} not in {sorted(VALID_OPS)}")
        enabled = bool(item.get("enabled", True))
        raw_val = item.get("value", 1.0 if op_name in ("scale", "isolate", "patch") else 0.0)
        val = 0.0 if raw_val is None else float(raw_val)
        if not math.isfinite(val):
            raise ValueError(f"ops[{idx_i}].value must be finite, got {raw_val!r}")

        target = item.get("target")
        if not isinstance(target, dict):
            raise ValueError(f"ops[{idx_i}].target must be a dict")
        node_ids = [str(nid) for nid in (target.get("node_ids") or [])]
        indices = [int(x) for x in (target.get("indices") or [])]
        module = target.get("module")
        layer = target.get("layer")
        if module is not None:
            module = str(module).strip()
            if module not in VALID_MODULES:
                raise ValueError(f"ops[{idx_i}].target.module={module!r} invalid")
        if layer is not None:
            layer = int(layer)
        if not node_ids and (layer is None or module is None or not indices):
            raise ValueError(
                f"ops[{idx_i}].target must supply either node_ids or (layer, module, indices)"
            )
        if not node_ids and layer is not None and module is not None:
            node_ids = [make_node_id(layer, module, x) for x in indices]

        norm_op: dict[str, Any] = {
            "id": str(item.get("id") or f"hook_{idx_i + 1}"),
            "label": str(item.get("label") or f"{op_name} ({len(node_ids)} nodes)"),
            "enabled": enabled,
            "op": op_name,
            "value": val,
            "target": {
                "layer": layer,
                "module": module,
                "indices": indices,
                "node_ids": node_ids,
            },
            "patch_vector": item.get("patch_vector"),
        }
        if item.get("patch_id") is not None:
            norm_op["patch_id"] = str(item["patch_id"])
        # Preserve optional future training-phase slots + group_id transparently
        for extra_k in ("grad_mask", "optimizer_slot", "phase_meta", "group_id"):
            if extra_k in item:
                norm_op[extra_k] = item[extra_k]
        norm_ops.append(norm_op)

    out: dict[str, Any] = {
        "schema": "hook_program_v1",
        "phase": phase,
        "ops": norm_ops,
    }
    if "phase_meta" in raw and isinstance(raw["phase_meta"], dict):
        out["phase_meta"] = raw["phase_meta"]
    else:
        out["phase_meta"] = {
            "training_ready": True,
            "supported_future_phases": ["backward_grad", "optimizer_step"],
        }
    return out


def count_enabled_ops(program: dict[str, Any]) -> int:
    return sum(1 for op in program.get("ops", []) if op.get("enabled", True))


def get_model_layers(model: torch.nn.Module, kind: str) -> torch.nn.ModuleList:
    if kind == "encoder":
        return model.encoder.layer
    return model.model.layers


def get_o_proj_module(layer_mod: torch.nn.Module, kind: str) -> torch.nn.Module:
    if kind == "encoder":
        return layer_mod.attention.output.dense
    return layer_mod.self_attn.o_proj


def get_down_proj_module(layer_mod: torch.nn.Module, kind: str) -> torch.nn.Module:
    if kind == "encoder":
        return layer_mod.output.dense
    return layer_mod.mlp.down_proj


@dataclass
class ActivationSnapshot:
    """Last-token activations captured from one forward pass for instant A->B cross-patching."""
    attn_heads: dict[int, torch.Tensor] = field(default_factory=dict)  # layer -> [H, head_dim] float32 cpu
    mlp_act: dict[int, torch.Tensor] = field(default_factory=dict)     # layer -> [d_mlp] float32 cpu
    resid: dict[int, torch.Tensor] = field(default_factory=dict)       # layer -> [d_model] float32 cpu

    def extract_patch_record(
        self,
        node_ids: list[str],
        label: str,
        bundle: GeometryBundle | None = None,
    ) -> dict[str, Any]:
        """Extract exact per-node activation payload for cross-patch A->B."""
        by_node: dict[str, list[float]] = {}
        flat_vals: list[float] = []
        valid_ids: list[str] = []
        for nid in node_ids:
            parsed = parse_node_id(nid)
            if parsed is None:
                continue
            layer, mod, idx = parsed
            if mod == "attn_head":
                t = self.attn_heads.get(layer)
                if t is None or idx >= t.shape[0]:
                    continue
                vec = t[idx].tolist()
            elif mod == "mlp_neuron":
                t = self.mlp_act.get(layer)
                if t is None or idx >= t.shape[0]:
                    continue
                vec = [float(t[idx].item())]
            elif mod == "resid_channel":
                t = self.resid.get(layer)
                if t is None or idx >= t.shape[0]:
                    continue
                vec = [float(t[idx].item())]
            elif mod == "delta_mode":
                t = self.resid.get(layer)
                u = bundle.get_write_dir(nid) if bundle is not None else None
                if t is None or u is None:
                    continue
                vec = [float(torch.dot(t.float(), u.float()).item())]
            else:
                continue
            by_node[nid] = vec
            flat_vals.extend(vec)
            valid_ids.append(nid)

        if not valid_ids:
            raise ValueError("No valid captured activations matched requested node_ids")
        norm = math.sqrt(sum(x * x for x in flat_vals))
        patch_id = f"patch_{uuid.uuid4().hex[:10]}"
        return {
            "patch_id": patch_id,
            "label": label or f"Patch ({len(valid_ids)} nodes)",
            "node_ids": valid_ids,
            "by_node": by_node,
            "dim": len(flat_vals),
            "norm": round(norm, 6),
        }


class PatchStore:
    """In-memory store for A->B cross-patch activation snapshots."""

    def __init__(self, max_items: int = 32) -> None:
        self._store: dict[str, dict[str, Any]] = {}
        self._order: list[str] = []
        self._max_items = max_items

    def put(self, rec: dict[str, Any]) -> dict[str, Any]:
        pid = str(rec["patch_id"])
        self._store[pid] = rec
        if pid in self._order:
            self._order.remove(pid)
        self._order.append(pid)
        while len(self._order) > self._max_items:
            old = self._order.pop(0)
            self._store.pop(old, None)
        return rec

    def get(self, patch_id: str) -> dict[str, Any] | None:
        return self._store.get(patch_id)

    def latest(self) -> dict[str, Any] | None:
        if not self._order:
            return None
        return self._store.get(self._order[-1])

    def clear(self) -> None:
        self._store.clear()
        self._order.clear()


def _expand_op_buckets(
    op: dict[str, Any],
    n_layers: int,
) -> list[tuple[int, str, list[int], list[str]]]:
    """Expand a single op (possibly multi-layer/multi-module lasso) into (layer, module, indices, node_ids)."""
    target = op["target"]
    node_ids = target.get("node_ids") or []
    grouped: dict[tuple[int, str], list[tuple[int, str]]] = {}

    if node_ids:
        for nid in node_ids:
            parsed = parse_node_id(nid)
            if parsed is None:
                continue
            layer, mod, idx = parsed
            if 0 <= layer < n_layers:
                grouped.setdefault((layer, mod), []).append((idx, nid))
    else:
        layer = target.get("layer")
        mod = target.get("module")
        indices = target.get("indices") or []
        if layer is not None and mod is not None and 0 <= int(layer) < n_layers:
            for idx in indices:
                grouped.setdefault((int(layer), str(mod)), []).append(
                    (int(idx), make_node_id(int(layer), str(mod), int(idx)))
                )

    out: list[tuple[int, str, list[int], list[str]]] = []
    for (layer, mod), pairs in sorted(grouped.items()):
        seen: set[int] = set()
        idxs: list[int] = []
        nids: list[str] = []
        for idx, nid in pairs:
            if idx not in seen:
                seen.add(idx)
                idxs.append(idx)
                nids.append(nid)
        if idxs:
            out.append((layer, mod, idxs, nids))
    return out


class HookSession:
    """Context manager attaching surgical PyTorch forward hooks with guaranteed cleanup.

    When `hook_program` has zero enabled ops, registers ZERO hooks -> exact bit-for-bit
    parity (`max_abs_diff == 0.0`).
    """

    def __init__(
        self,
        model: torch.nn.Module,
        kind: str,
        hook_program: dict[str, Any],
        bundle: GeometryBundle | None = None,
        patch_store: PatchStore | None = None,
    ) -> None:
        self.model = model
        self.kind = kind
        self.program = normalize_hook_program(hook_program)
        self.bundle = bundle
        self.patch_store = patch_store
        self._handles: list[Any] = []
        cfg = model.config
        self.n_layers = int(cfg.num_hidden_layers)
        self.n_heads = int(cfg.num_attention_heads)
        self.d_model = int(cfg.hidden_size)
        self.head_dim = int(getattr(cfg, "head_dim", None) or (self.d_model // self.n_heads))
        self.d_mlp = int(cfg.intermediate_size)

    def _resolve_patch_vectors(
        self,
        op: dict[str, Any],
        mod: str,
        nids: list[str],
        elem_dim: int,
    ) -> list[torch.Tensor | None]:
        """Resolve per-node patch vectors from inline patch_vector or PatchStore."""
        # 1. Explicit patch_id lookup in PatchStore
        pid = op.get("patch_id")
        rec = None
        if pid and self.patch_store is not None:
            rec = self.patch_store.get(str(pid))
        # 2. Inline dict or list in op['patch_vector']
        pv = op.get("patch_vector")
        if isinstance(pv, dict):
            if "by_node" in pv and isinstance(pv["by_node"], dict):
                by_node = pv["by_node"]
                return [
                    torch.tensor(by_node[nid], dtype=torch.float32) if nid in by_node else None
                    for nid in nids
                ]
            return [
                torch.tensor(pv[nid], dtype=torch.float32) if nid in pv else None
                for nid in nids
            ]
        if isinstance(pv, list) and pv:
            # Either list-of-lists per node, or flat list split across nodes, or single scalar/vec broadcast
            if isinstance(pv[0], list):
                return [
                    torch.tensor(pv[i], dtype=torch.float32) if i < len(pv) else None
                    for i in range(len(nids))
                ]
            t_flat = torch.tensor([float(x) for x in pv], dtype=torch.float32)
            if t_flat.numel() == len(nids) * elem_dim:
                t_mat = t_flat.view(len(nids), elem_dim)
                return [t_mat[i] for i in range(len(nids))]
            if t_flat.numel() == elem_dim:
                return [t_flat.clone() for _ in nids]
            if t_flat.numel() == 1:
                return [t_flat.expand(elem_dim).clone() for _ in nids]
        if rec is not None and isinstance(rec.get("by_node"), dict):
            by_node = rec["by_node"]
            return [
                torch.tensor(by_node[nid], dtype=torch.float32) if nid in by_node else None
                for nid in nids
            ]
        # Fallback: latest snapshot in store if patch op didn't specify patch_id
        if self.patch_store is not None:
            latest = self.patch_store.latest()
            if latest is not None and isinstance(latest.get("by_node"), dict):
                by_node = latest["by_node"]
                return [
                    torch.tensor(by_node[nid], dtype=torch.float32) if nid in by_node else None
                    for nid in nids
                ]
        return [None for _ in nids]

    def _compute_write_direction_vec(
        self,
        layer: int,
        mod: str,
        idxs: list[int],
        nids: list[str],
        layer_mod: torch.nn.Module,
    ) -> torch.Tensor:
        """Compute unit combined write direction in R^{d_model} for add_vec."""
        dirs: list[torch.Tensor] = []
        if self.bundle is not None:
            for nid in nids:
                u = self.bundle.get_write_dir(nid)
                if u is not None:
                    dirs.append(u.float())
        if len(dirs) != len(nids):
            # Exact weight fallback directly from read-only layer weights
            dirs = []
            if mod == "attn_head":
                W_O = get_o_proj_module(layer_mod, self.kind).weight.detach().float()
                hd = int(W_O.shape[1] // self.n_heads)
                W_Oh = W_O.view(self.d_model, self.n_heads, hd)
                for h_idx in idxs:
                    if 0 <= h_idx < self.n_heads:
                        Wh = W_Oh[:, h_idx, :]
                        # Deterministic principal write direction via mean column or top SVD
                        u = Wh[:, 0] if hd == 1 else torch.linalg.svd(Wh.cpu(), full_matrices=False).U[:, 0]
                        dirs.append(u / u.norm().clamp_min(EPS))
            elif mod == "mlp_neuron":
                W_down = get_down_proj_module(layer_mod, self.kind).weight.detach().float()
                for n_idx in idxs:
                    if 0 <= n_idx < W_down.shape[1]:
                        col = W_down[:, n_idx].cpu()
                        dirs.append(col / col.norm().clamp_min(EPS))
            elif mod == "resid_channel":
                for c_idx in idxs:
                    if 0 <= c_idx < self.d_model:
                        e = torch.zeros(self.d_model, dtype=torch.float32)
                        e[c_idx] = 1.0
                        dirs.append(e)

        if not dirs:
            return torch.zeros(self.d_model, dtype=torch.float32)
        combined = torch.stack(dirs, dim=0).sum(dim=0)
        norm = combined.norm()
        if float(norm.item()) < EPS:
            return dirs[0]
        # Scale by sqrt(len) normalized? No: exact unit direction so +value means exact +value * unit_write_dir!
        return combined / norm

    def __enter__(self) -> HookSession:
        active_ops = [op for op in self.program["ops"] if op.get("enabled", True)]
        if not active_ops:
            # Strict zero-hook parity: register nothing!
            return self

        layers = get_model_layers(self.model, self.kind)

        # Group compiled actions per (layer, hook_point)
        o_pre_actions: dict[int, list[dict[str, Any]]] = {}
        o_post_actions: dict[int, list[dict[str, Any]]] = {}
        mlp_pre_actions: dict[int, list[dict[str, Any]]] = {}
        mlp_post_actions: dict[int, list[dict[str, Any]]] = {}
        resid_post_actions: dict[int, list[dict[str, Any]]] = {}

        for op in active_ops:
            op_name = op["op"]
            val = float(op["value"])
            for layer, mod, idxs, nids in _expand_op_buckets(op, self.n_layers):
                layer_mod = layers[layer]
                if mod == "attn_head":
                    if op_name == "add_vec":
                        u_dir = self._compute_write_direction_vec(layer, mod, idxs, nids, layer_mod)
                        o_post_actions.setdefault(layer, []).append({"op": "add_vec", "vec": u_dir * val})
                    else:
                        act: dict[str, Any] = {"op": op_name, "value": val, "indices": idxs, "node_ids": nids}
                        if op_name == "patch":
                            o_w = get_o_proj_module(layer_mod, self.kind).weight
                            hd = int(o_w.shape[1] // self.n_heads)
                            act["patch_vecs"] = self._resolve_patch_vectors(op, mod, nids, hd)
                        o_pre_actions.setdefault(layer, []).append(act)

                elif mod == "mlp_neuron":
                    if op_name == "add_vec":
                        u_dir = self._compute_write_direction_vec(layer, mod, idxs, nids, layer_mod)
                        mlp_post_actions.setdefault(layer, []).append({"op": "add_vec", "vec": u_dir * val})
                    else:
                        act = {"op": op_name, "value": val, "indices": idxs, "node_ids": nids}
                        if op_name == "patch":
                            act["patch_vecs"] = self._resolve_patch_vectors(op, mod, nids, 1)
                        mlp_pre_actions.setdefault(layer, []).append(act)

                elif mod == "resid_channel":
                    act = {"op": op_name, "value": val, "indices": idxs, "node_ids": nids, "module": mod}
                    if op_name == "patch":
                        act["patch_vecs"] = self._resolve_patch_vectors(op, mod, nids, 1)
                    resid_post_actions.setdefault(layer, []).append(act)

                elif mod == "delta_mode":
                    u_list: list[torch.Tensor] = []
                    for nid in nids:
                        u = self.bundle.get_write_dir(nid) if self.bundle is not None else None
                        if u is not None:
                            u_list.append(u.float())
                    if u_list:
                        act = {
                            "op": op_name,
                            "value": val,
                            "dirs": u_list,
                            "node_ids": nids,
                            "module": "delta_mode",
                        }
                        if op_name == "patch":
                            act["patch_vecs"] = self._resolve_patch_vectors(op, mod, nids, 1)
                        resid_post_actions.setdefault(layer, []).append(act)

        try:
            for layer, acts in o_pre_actions.items():
                o_mod = get_o_proj_module(layers[layer], self.kind)
                self._handles.append(o_mod.register_forward_pre_hook(self._make_attn_pre_hook(acts)))

            for layer, acts in o_post_actions.items():
                o_mod = get_o_proj_module(layers[layer], self.kind)
                self._handles.append(o_mod.register_forward_hook(self._make_add_vec_post_hook(acts)))

            for layer, acts in mlp_pre_actions.items():
                d_mod = get_down_proj_module(layers[layer], self.kind)
                self._handles.append(d_mod.register_forward_pre_hook(self._make_mlp_pre_hook(acts)))

            for layer, acts in mlp_post_actions.items():
                d_mod = get_down_proj_module(layers[layer], self.kind)
                self._handles.append(d_mod.register_forward_hook(self._make_add_vec_post_hook(acts)))

            for layer, acts in resid_post_actions.items():
                self._handles.append(layers[layer].register_forward_hook(self._make_resid_post_hook(acts)))
        except Exception:
            self.close()
            raise
        return self

    def close(self) -> None:
        for h in self._handles:
            try:
                h.remove()
            except Exception:
                pass
        self._handles.clear()

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.close()

    def _make_attn_pre_hook(self, acts: list[dict[str, Any]]):
        n_heads = self.n_heads

        def _hook(_mod: torch.nn.Module, args: tuple[Any, ...]):
            x_in = args[0]
            B, T, D_ctx = x_in.shape
            hd = D_ctx // n_heads
            x = x_in.clone().view(B, T, n_heads, hd)
            for act in acts:
                op = act["op"]
                val = act["value"]
                valid = [i for i in act["indices"] if 0 <= i < n_heads]
                if not valid:
                    continue
                idx_t = torch.tensor(valid, dtype=torch.long, device=x.device)
                if op == "scale":
                    x[:, :, idx_t, :] = x[:, :, idx_t, :] * val
                elif op == "clamp":
                    x[:, :, idx_t, :] = float(val)
                elif op == "isolate":
                    keep = torch.zeros(n_heads, dtype=torch.bool, device=x.device)
                    keep[idx_t] = True
                    x[:, :, ~keep, :] = 0.0
                    if val != 0.0 and val != 1.0:
                        x[:, :, keep, :] = x[:, :, keep, :] * val
                elif op == "patch":
                    pvecs = act.get("patch_vecs") or []
                    alpha = 1.0 if val == 0.0 else val
                    for h_idx, pv in zip(valid, pvecs):
                        if pv is None:
                            continue
                        pv_dev = pv.to(device=x.device, dtype=x.dtype).reshape(hd)
                        if alpha == 1.0:
                            x[:, -1, h_idx, :] = pv_dev
                        else:
                            x[:, -1, h_idx, :] = (1.0 - alpha) * x[:, -1, h_idx, :] + alpha * pv_dev
            new_x = x.reshape(B, T, D_ctx)
            if len(args) == 1:
                return (new_x,)
            return (new_x,) + args[1:]

        return _hook

    def _make_mlp_pre_hook(self, acts: list[dict[str, Any]]):
        def _hook(_mod: torch.nn.Module, args: tuple[Any, ...]):
            x_in = args[0]
            d_m = x_in.shape[-1]
            x = x_in.clone()
            for act in acts:
                op = act["op"]
                val = act["value"]
                valid = [i for i in act["indices"] if 0 <= i < d_m]
                if not valid:
                    continue
                idx_t = torch.tensor(valid, dtype=torch.long, device=x.device)
                if op == "scale":
                    x[:, :, idx_t] = x[:, :, idx_t] * val
                elif op == "clamp":
                    x[:, :, idx_t] = float(val)
                elif op == "isolate":
                    keep = torch.zeros(d_m, dtype=torch.bool, device=x.device)
                    keep[idx_t] = True
                    x[:, :, ~keep] = 0.0
                    if val != 0.0 and val != 1.0:
                        x[:, :, keep] = x[:, :, keep] * val
                elif op == "patch":
                    pvecs = act.get("patch_vecs") or []
                    alpha = 1.0 if val == 0.0 else val
                    for n_idx, pv in zip(valid, pvecs):
                        if pv is None:
                            continue
                        pv_val = float(pv.reshape(-1)[0].item())
                        if alpha == 1.0:
                            x[:, -1, n_idx] = pv_val
                        else:
                            x[:, -1, n_idx] = (1.0 - alpha) * x[:, -1, n_idx] + alpha * pv_val
            if len(args) == 1:
                return (x,)
            return (x,) + args[1:]

        return _hook

    def _make_add_vec_post_hook(self, acts: list[dict[str, Any]]):
        total_vec = torch.stack([a["vec"] for a in acts], dim=0).sum(dim=0)

        def _hook(_mod: torch.nn.Module, _args: tuple[Any, ...], output: Any):
            if isinstance(output, tuple):
                h = output[0]
                v = total_vec.to(device=h.device, dtype=h.dtype)
                return (h + v,) + output[1:]
            v = total_vec.to(device=output.device, dtype=output.dtype)
            return output + v

        return _hook

    def _make_resid_post_hook(self, acts: list[dict[str, Any]]):
        def _hook(_mod: torch.nn.Module, _args: tuple[Any, ...], output: Any):
            is_tup = isinstance(output, tuple)
            h_in = output[0] if is_tup else output
            d_m = h_in.shape[-1]
            h = h_in.clone()

            for act in acts:
                op = act["op"]
                val = act["value"]
                if act.get("module") == "delta_mode":
                    dirs = act["dirs"]
                    if op == "add_vec":
                        comb = torch.stack(dirs, dim=0).sum(dim=0)
                        comb = comb / comb.norm().clamp_min(EPS)
                        h = h + (val * comb).to(device=h.device, dtype=h.dtype)
                    elif op == "scale":
                        for u in dirs:
                            ud = u.to(device=h.device, dtype=h.dtype)
                            proj = (h * ud).sum(dim=-1, keepdim=True)
                            h = h + (val - 1.0) * proj * ud
                    elif op == "clamp":
                        for u in dirs:
                            ud = u.to(device=h.device, dtype=h.dtype)
                            proj = (h * ud).sum(dim=-1, keepdim=True)
                            h = h + (val - proj) * ud
                    elif op == "isolate":
                        U = torch.stack(dirs, dim=1).to(device=h.device, dtype=torch.float32)
                        Q, _ = torch.linalg.qr(U)
                        Qd = Q.to(dtype=h.dtype)
                        h_proj = (h @ Qd) @ Qd.T
                        h = h_proj * (val if (val != 0.0 and val != 1.0) else 1.0)
                    elif op == "patch":
                        pvecs = act.get("patch_vecs") or []
                        alpha = 1.0 if val == 0.0 else val
                        for u, pv in zip(dirs, pvecs):
                            if pv is None:
                                continue
                            ud = u.to(device=h.device, dtype=h.dtype)
                            cur_p = (h[:, -1:, :] * ud).sum(dim=-1, keepdim=True)
                            tgt_p = float(pv.reshape(-1)[0].item())
                            delta_p = alpha * (tgt_p - cur_p)
                            h[:, -1:, :] = h[:, -1:, :] + delta_p * ud
                else:
                    valid = [i for i in act["indices"] if 0 <= i < d_m]
                    if not valid:
                        continue
                    idx_t = torch.tensor(valid, dtype=torch.long, device=h.device)
                    if op == "scale":
                        h[:, :, idx_t] = h[:, :, idx_t] * val
                    elif op == "clamp":
                        h[:, :, idx_t] = float(val)
                    elif op == "add_vec":
                        h[:, :, idx_t] = h[:, :, idx_t] + float(val)
                    elif op == "isolate":
                        keep = torch.zeros(d_m, dtype=torch.bool, device=h.device)
                        keep[idx_t] = True
                        h[:, :, ~keep] = 0.0
                        if val != 0.0 and val != 1.0:
                            h[:, :, keep] = h[:, :, keep] * val
                    elif op == "patch":
                        pvecs = act.get("patch_vecs") or []
                        alpha = 1.0 if val == 0.0 else val
                        for c_idx, pv in zip(valid, pvecs):
                            if pv is None:
                                continue
                            pv_val = float(pv.reshape(-1)[0].item())
                            if alpha == 1.0:
                                h[:, -1, c_idx] = pv_val
                            else:
                                h[:, -1, c_idx] = (1.0 - alpha) * h[:, -1, c_idx] + alpha * pv_val

            if is_tup:
                return (h,) + output[1:]
            return h

        return _hook


class TelemetrySession:
    """Read-only forward hooks capturing per-layer residual states and node energies.

    NEVER modifies any tensor (returns None from every hook).
    """

    def __init__(
        self,
        model: torch.nn.Module,
        kind: str,
        bundle: GeometryBundle,
        *,
        capture_snapshot: bool = True,
    ) -> None:
        self.model = model
        self.kind = kind
        self.bundle = bundle
        self.capture_snapshot = capture_snapshot
        cfg = model.config
        self.n_layers = int(cfg.num_hidden_layers)
        self.n_heads = int(cfg.num_attention_heads)
        self._handles: list[Any] = []

        self.resid_last: list[torch.Tensor | None] = [None] * self.n_layers
        self.head_energies: list[list[float]] = [[] for _ in range(self.n_layers)]
        self.mlp_energies: list[list[tuple[int, float]]] = [[] for _ in range(self.n_layers)]
        self.snapshot = ActivationSnapshot()

        # Precompute node index lookups for fast per-layer energy emission
        self._head_node_idxs: list[list[int]] = []
        self._mlp_node_pairs: list[list[tuple[int, int]]] = []  # (neuron_idx, global_node_idx)
        self._resid_node_by_layer: dict[int, list[tuple[int, int]]] = {}
        self._delta_node_by_layer: dict[int, list[tuple[int, torch.Tensor]]] = {}

        for l_idx in range(self.n_layers):
            h_idxs = [
                bundle.node_index_map.get(f"L{l_idx}:head:{h}", -1)
                for h in range(self.n_heads)
            ]
            self._head_node_idxs.append(h_idxs)
            m_pairs: list[tuple[int, int]] = []
            for n_idx in bundle.mlp_indices_by_layer[l_idx]:
                g_idx = bundle.node_index_map.get(f"L{l_idx}:mlp:{n_idx}", -1)
                if g_idx >= 0:
                    m_pairs.append((n_idx, g_idx))
            self._mlp_node_pairs.append(m_pairs)

        for g_idx, nd in enumerate(bundle.geometry["nodes"]):
            if nd["module"] == "resid_channel":
                self._resid_node_by_layer.setdefault(int(nd["layer"]), []).append(
                    (int(nd["index"]), g_idx)
                )
            elif nd["module"] == "delta_mode":
                u = bundle.get_write_dir(nd["id"])
                if u is not None:
                    self._delta_node_by_layer.setdefault(int(nd["layer"]), []).append(
                        (g_idx, u.float())
                    )

    def __enter__(self) -> TelemetrySession:
        layers = get_model_layers(self.model, self.kind)
        try:
            for l_idx in range(self.n_layers):
                l_mod = layers[l_idx]
                o_mod = get_o_proj_module(l_mod, self.kind)
                d_mod = get_down_proj_module(l_mod, self.kind)
                self._handles.append(o_mod.register_forward_pre_hook(self._make_o_tap(l_idx)))
                self._handles.append(d_mod.register_forward_pre_hook(self._make_mlp_tap(l_idx)))
                self._handles.append(l_mod.register_forward_hook(self._make_resid_tap(l_idx)))
        except Exception:
            self.close()
            raise
        return self

    def close(self) -> None:
        for h in self._handles:
            try:
                h.remove()
            except Exception:
                pass
        self._handles.clear()

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.close()

    def _make_o_tap(self, layer: int):
        n_heads = self.n_heads

        def _tap(_mod: torch.nn.Module, args: tuple[Any, ...]) -> None:
            x = args[0]
            hd = x.shape[-1] // n_heads
            last = x[0, -1].detach().float().view(n_heads, hd)
            norms = last.pow(2).sum(dim=-1).sqrt().cpu()
            self.head_energies[layer] = [round(float(v), 4) for v in norms.tolist()]
            if self.capture_snapshot:
                self.snapshot.attn_heads[layer] = last.cpu()

        return _tap

    def _make_mlp_tap(self, layer: int):
        pairs = self._mlp_node_pairs[layer]
        sel_idxs = [p[0] for p in pairs]

        def _tap(_mod: torch.nn.Module, args: tuple[Any, ...]) -> None:
            last = args[0][0, -1].detach().float()
            if sel_idxs:
                idx_t = torch.tensor(sel_idxs, dtype=torch.long, device=last.device)
                vals = last[idx_t].abs().cpu().tolist()
                self.mlp_energies[layer] = [
                    (pairs[k][1], round(float(vals[k]), 4)) for k in range(len(pairs))
                ]
            if self.capture_snapshot:
                self.snapshot.mlp_act[layer] = last.cpu()

        return _tap

    def _make_resid_tap(self, layer: int):
        def _tap(_mod: torch.nn.Module, _args: tuple[Any, ...], output: Any) -> None:
            h = output[0] if isinstance(output, tuple) else output
            last = h[0, -1].detach().float().cpu()
            self.resid_last[layer] = last
            if self.capture_snapshot:
                self.snapshot.resid[layer] = last

        return _tap

    def layer_node_energies(self, layer: int, top_k_mlp: int = 24) -> list[list[Any]]:
        """Compact [[node_idx, energy], ...] for SSE layer_frame rendering."""
        entries: list[list[Any]] = []
        # All heads at this layer
        h_nids = self._head_node_idxs[layer]
        for h_i, e_val in enumerate(self.head_energies[layer]):
            if h_i < len(h_nids) and h_nids[h_i] >= 0:
                entries.append([h_nids[h_i], e_val])
        # Top active tracked MLP neurons at this layer
        m_items = sorted(self.mlp_energies[layer], key=lambda p: -p[1])[:top_k_mlp]
        for g_idx, e_val in m_items:
            entries.append([g_idx, e_val])
        # Residual channels anchored at this layer
        r_vec = self.resid_last[layer]
        if r_vec is not None:
            for c_idx, g_idx in self._resid_node_by_layer.get(layer, []):
                if c_idx < r_vec.shape[0]:
                    entries.append([g_idx, round(float(r_vec[c_idx].abs().item()), 4)])
            for g_idx, u_dir in self._delta_node_by_layer.get(layer, []):
                proj = abs(float(torch.dot(r_vec, u_dir).item()))
                entries.append([g_idx, round(proj, 4)])
        return entries
