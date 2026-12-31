"""Mechanical verification guards for gradient-free weight edits and clean disk merges.

Covers five invariant checks reused across every study:
  1. Static AST audit: zero backpropagation, zero optimizers, zero premature holdout reads.
  2. Checkpoint purity: config and tokenizer match base byte-for-byte with zero custom Python.
  3. Exact sparse-support norm-matched orthogonal control generation (`|cos| < 1e-5`).
  4. Compact BF16 weight delta merge, restore, and `.safetensors` serialization.
  5. Clean BF16 disk-reload parity and zero-runtime-hook verification.
"""

from __future__ import annotations

import ast
from dataclasses import dataclass
import json
import math
from pathlib import Path
import re
from typing import Any, Sequence

import numpy as np

from microscope.hooks.residuals import count_registered_hooks
from microscope.linalg.orthogonal import (
    is_sparse_row_key,
    make_sparse_row_delta,
    orthogonal_control_deltas,
)

DEFAULT_HOLDOUT_PATTERNS: tuple[re.Pattern[str], ...] = (
    re.compile(r"sealed[_-](?:holdout|eval[_-]vault|usability[_-]vault)", re.IGNORECASE),
)
_REQUIRED_METADATA_FILES = ("config.json", "tokenizer.json", "tokenizer_config.json")


@dataclass(frozen=True)
class PurityReport:
    passed: bool
    violations: list[str]

    def to_dict(self) -> dict[str, Any]:
        return {"passed": self.passed, "violations": list(self.violations)}


@dataclass(frozen=True)
class ParityReport:
    n_probe_sequences: int
    top1_parity: float
    max_abs_logit_diff: float
    mean_logit_cosine: float
    reloaded_hook_count: int
    passed: bool

    def to_dict(self) -> dict[str, Any]:
        return {
            "n_probe_sequences": self.n_probe_sequences,
            "top1_parity": round(self.top1_parity, 6),
            "max_abs_logit_diff": round(self.max_abs_logit_diff, 6),
            "mean_logit_cosine": round(self.mean_logit_cosine, 6),
            "reloaded_hook_count": self.reloaded_hook_count,
            "passed": self.passed,
        }


# ---------------------------------------------------------------------------
# 1. Static AST Gradient-Free & Holdout-Isolation Audit
# ---------------------------------------------------------------------------


def _scan_script_ast(
    script_path: Path,
    holdout_patterns: Sequence[re.Pattern[str]],
) -> list[str]:
    if not script_path.exists():
        return [f"{script_path}: file not found"]
    try:
        tree = ast.parse(script_path.read_text(encoding="utf-8"), filename=str(script_path))
    except (OSError, SyntaxError) as exc:
        return [f"{script_path}: parse error ({exc})"]

    violations: list[str] = []
    autograd_names: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name == "torch.optim" or alias.name.startswith("torch.optim."):
                    violations.append(f"{script_path}:{node.lineno}: forbidden import '{alias.name}'")
                if alias.name == "torch.autograd" or alias.name.startswith("torch.autograd."):
                    autograd_names.add(alias.asname or alias.name)
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            if mod == "torch.optim" or mod.startswith("torch.optim."):
                violations.append(f"{script_path}:{node.lineno}: forbidden import from '{mod}'")
            for alias in node.names:
                if mod == "torch" and alias.name == "optim":
                    violations.append(f"{script_path}:{node.lineno}: forbidden 'from torch import optim'")
                if mod in ("torch.autograd", "torch.autograd.functional") and alias.name in ("grad", "backward"):
                    violations.append(f"{script_path}:{node.lineno}: forbidden autograd import '{mod}.{alias.name}'")
                    autograd_names.add(alias.asname or alias.name)
        elif isinstance(node, ast.Call):
            violations.extend(_check_call_node(node, script_path, autograd_names))
        elif isinstance(node, ast.Constant) and isinstance(node.value, str):
            for pat in holdout_patterns:
                if pat.search(node.value):
                    violations.append(f"{script_path}:{node.lineno}: forbidden holdout reference '{node.value}'")
        elif isinstance(node, ast.Name):
            for pat in holdout_patterns:
                if pat.search(node.id):
                    violations.append(f"{script_path}:{node.lineno}: forbidden holdout identifier '{node.id}'")
    return violations


def _check_call_node(node: ast.Call, script_path: Path, autograd_names: set[str]) -> list[str]:
    func = node.func
    if isinstance(func, ast.Name) and func.id in autograd_names:
        return [f"{script_path}:{node.lineno}: forbidden autograd call '{func.id}()'"]
    if not isinstance(func, ast.Attribute):
        return []
    if func.attr == "backward":
        return [f"{script_path}:{node.lineno}: forbidden '.backward()' call"]
    if func.attr == "step":
        return [f"{script_path}:{node.lineno}: forbidden '.step()' optimizer call"]
    if func.attr == "grad":
        owner = (
            func.value.attr
            if isinstance(func.value, ast.Attribute)
            else (func.value.id if isinstance(func.value, ast.Name) else "")
        )
        if owner == "autograd" or owner in autograd_names:
            return [f"{script_path}:{node.lineno}: forbidden 'autograd.grad()' call"]
    return []


def audit_no_grad_scripts(
    script_paths: Sequence[str | Path],
    *,
    holdout_patterns: Sequence[re.Pattern[str]] = DEFAULT_HOLDOUT_PATTERNS,
) -> PurityReport:
    """Verify compiler scripts use zero backprop, zero optimizers, and zero premature holdout reads."""
    violations: list[str] = []
    for raw_path in script_paths:
        violations.extend(_scan_script_ast(Path(raw_path), holdout_patterns))
    return PurityReport(passed=len(violations) == 0, violations=violations)


# ---------------------------------------------------------------------------
# 2. Weights-Only Checkpoint Metadata Purity
# ---------------------------------------------------------------------------


def verify_checkpoint_purity(base_dir: str | Path, patched_dir: str | Path) -> PurityReport:
    """Verify patched checkpoint metadata matches base byte-for-byte with zero custom .py or auto_map."""
    base, patched = Path(base_dir), Path(patched_dir)
    violations: list[str] = []

    for fname in _REQUIRED_METADATA_FILES:
        if not (base / fname).is_file():
            violations.append(f"Missing required base metadata file: {fname}")
        if not (patched / fname).is_file():
            violations.append(f"Missing required patched metadata file: {fname}")

    for py_file in sorted(patched.rglob("*.py")):
        violations.append(f"Forbidden Python file in patched checkpoint: {py_file.relative_to(patched)}")

    for tok_file in ("tokenizer.json", "tokenizer_config.json"):
        bp, pp = base / tok_file, patched / tok_file
        if bp.is_file() and pp.is_file() and bp.read_bytes() != pp.read_bytes():
            violations.append(f"Modified tokenizer artifact: {tok_file}")

    b_cfg_p, p_cfg_p = base / "config.json", patched / "config.json"
    if b_cfg_p.is_file() and p_cfg_p.is_file():
        try:
            b_cfg = json.loads(b_cfg_p.read_text(encoding="utf-8"))
            p_cfg = json.loads(p_cfg_p.read_text(encoding="utf-8"))
            if "auto_map" in p_cfg:
                violations.append("Forbidden 'auto_map' entry in patched config.json")
            if b_cfg != p_cfg:
                diff = sorted(k for k in set(b_cfg) | set(p_cfg) if b_cfg.get(k) != p_cfg.get(k))
                violations.append(f"Modified structural config.json keys: {', '.join(diff)}")
        except json.JSONDecodeError as exc:
            violations.append(f"Invalid config.json: {exc}")

    return PurityReport(passed=len(violations) == 0, violations=violations)


# ---------------------------------------------------------------------------
# 3. Exact Sparse-Support Norm-Matched Orthogonal Controls
# ---------------------------------------------------------------------------


def make_orthogonal_control(
    deltas: dict[str, Any],
    *,
    seed: int = 20261228,
    max_abs_cosine: float = 1e-5,
) -> dict[str, Any]:
    """Build exact sparse-support, norm-matched orthogonal random deltas (`|cos| < 1e-5`)."""
    return orthogonal_control_deltas(deltas, seed=seed, max_abs_cosine=max_abs_cosine)


# ---------------------------------------------------------------------------
# 4. Compact BF16 Weight Delta Merge, Restore, and Serialization
# ---------------------------------------------------------------------------


def _resolve_param(model: Any, param_name: str) -> Any:
    cur = model
    for part in param_name.split("."):
        cur = getattr(cur, part)
    return cur


def apply_weight_deltas_bf16(model: Any, deltas: Mapping[str, Any]) -> tuple[dict[str, Any], dict[str, Any]]:
    """Merge dense or sparse-row weight deltas directly into BF16 parameters with zero hooks."""
    import torch

    saved: dict[str, Any] = {}
    per_tensor: dict[str, Any] = {}
    min_cos = 1.0
    total_frob_sq = 0.0

    with torch.no_grad():
        for key, dw in deltas.items():
            if is_sparse_row_key(key):
                pname = dw["param_name"]
                param = _resolve_param(model, pname)
                r_ids = dw["row_ids"].to(device=param.device)
                orig_rows = param.data[r_ids].clone()
                saved[key] = {"param_name": pname, "row_ids": r_ids.cpu(), "orig_rows": orig_rows}
                base_f = orig_rows.float()
                dw_dev = dw["row_vals"].to(device=param.device, dtype=torch.float32)
                merged = (base_f + dw_dev).to(torch.bfloat16)
                eff_dw = merged.float() - base_f
                param.data[r_ids] = merged
                dw_n, eff_n = float(dw_dev.norm().item()), float(eff_dw.norm().item())
                cos = float(torch.sum(eff_dw * dw_dev).item() / (eff_n * dw_n + 1e-12)) if dw_n > 1e-12 else 1.0
                per_tensor[pname] = {
                    "dw_frob": round(dw_n, 5),
                    "eff_bf16_frob": round(eff_n, 5),
                    "bf16_cosine": round(cos, 6),
                    "n_rows": int(r_ids.numel()),
                    "nnz": int((dw_dev.abs() > 0).sum().item()),
                }
            else:
                param = _resolve_param(model, key)
                saved[key] = param.data.clone()
                base_f = param.data.float()
                dw_dev = dw.to(device=param.device, dtype=torch.float32)
                merged = (base_f + dw_dev).to(torch.bfloat16)
                eff_dw = merged.float() - base_f
                param.data.copy_(merged)
                dw_n, eff_n = float(dw_dev.norm().item()), float(eff_dw.norm().item())
                cos = float(torch.sum(eff_dw * dw_dev).item() / (eff_n * dw_n + 1e-12)) if dw_n > 1e-12 else 1.0
                per_tensor[key] = {
                    "dw_frob": round(dw_n, 5),
                    "eff_bf16_frob": round(eff_n, 5),
                    "bf16_cosine": round(cos, 6),
                    "rel_frob": round(dw_n / (float(base_f.norm().item()) + 1e-12), 6),
                    "nnz": int((dw_dev.abs() > 0).sum().item()),
                }
            min_cos = min(min_cos, cos)
            total_frob_sq += dw_n * dw_n

    audit = {
        "n_tensors": len(deltas),
        "total_dw_frob": round(math.sqrt(total_frob_sq), 5),
        "min_bf16_cosine": round(min_cos, 6),
        "bf16_fidelity_ok": bool(min_cos >= 0.995),
        "per_tensor": per_tensor,
    }
    return saved, audit


def restore_weight_deltas(model: Any, saved: Mapping[str, Any]) -> None:
    """Restore original weights saved by `apply_weight_deltas_bf16`."""
    import torch

    with torch.no_grad():
        for key, orig in saved.items():
            if is_sparse_row_key(key):
                param = _resolve_param(model, orig["param_name"])
                r_ids = orig["row_ids"].to(device=param.device)
                param.data[r_ids] = orig["orig_rows"].to(device=param.device)
            else:
                _resolve_param(model, key).data.copy_(orig)


def save_weight_deltas(deltas: Mapping[str, Any], path: str | Path) -> Path:
    """Serialize dense and sparse-row weight deltas compactly to `.safetensors`."""
    import torch
    from safetensors.torch import save_file

    out = Path(path)
    out.parent.mkdir(parents=True, exist_ok=True)
    packed: dict[str, torch.Tensor] = {}
    for key, dw in deltas.items():
        if is_sparse_row_key(key):
            pname = dw["param_name"]
            packed[f"__srow_idx__{pname}"] = dw["row_ids"].to(torch.int64).cpu().contiguous()
            packed[f"__srow_val__{pname}"] = dw["row_vals"].to(torch.float32).cpu().contiguous()
            continue
        tensor = dw.detach().float().cpu().contiguous()
        if tensor.ndim == 2 and tensor.numel() >= 100_000_000:
            nz_rows = torch.nonzero(tensor.abs().sum(dim=1) > 0, as_tuple=False).reshape(-1)
            packed[f"__srow_idx__{key}"] = nz_rows.to(torch.int64).contiguous()
            packed[f"__srow_val__{key}"] = tensor[nz_rows].contiguous()
        else:
            packed[key] = tensor
    save_file(packed, str(out))
    return out


def load_weight_deltas(path: str | Path) -> dict[str, Any]:
    """Load compact `.safetensors` deltas saved by `save_weight_deltas`."""
    from safetensors.torch import load_file

    raw = load_file(str(path))
    deltas: dict[str, Any] = {}
    sparse_names: set[str] = set()
    for key, val in raw.items():
        if key.startswith("__srow_idx__"):
            sparse_names.add(key[len("__srow_idx__") :])
        elif not key.startswith("__srow_"):
            deltas[key] = val
    for pname in sorted(sparse_names):
        deltas[f"__srow_dict__{pname}"] = {
            "param_name": pname,
            "row_ids": raw[f"__srow_idx__{pname}"].long(),
            "row_vals": raw[f"__srow_val__{pname}"].float(),
        }
    return deltas


# ---------------------------------------------------------------------------
# 5. Clean BF16 Disk-Reload Parity & Zero-Hook Check
# ---------------------------------------------------------------------------


def verify_disk_reload_parity(
    in_memory_model: Any,
    reloaded_model: Any,
    probe_sequences: Sequence[Sequence[int]],
    *,
    device: Any | None = None,
    max_allowed_logit_diff: float = 0.0,
) -> ParityReport:
    """Confirm a disk-reloaded BF16 checkpoint matches in-memory merged weights with zero hooks."""
    import torch
    import torch.nn.functional as F

    if not probe_sequences:
        raise ValueError("probe_sequences must be non-empty.")

    target_device = device
    if target_device is None:
        try:
            target_device = next(reloaded_model.parameters()).device
        except StopIteration:
            target_device = torch.device("cpu")

    def _collect(model_obj: Any) -> tuple[list[int], torch.Tensor]:
        top1s, logits_list = [], []
        for seq in probe_sequences:
            inp = torch.tensor([list(seq)], dtype=torch.long, device=target_device)
            out = model_obj(input_ids=inp, use_cache=False, return_dict=True)
            last_logits = out.logits[0, -1, :].float().cpu()
            top1s.append(int(torch.argmax(last_logits).item()))
            logits_list.append(last_logits)
        return top1s, torch.stack(logits_list, dim=0)

    with torch.inference_mode():
        mem_top1, mem_logits = _collect(in_memory_model)
        disk_top1, disk_logits = _collect(reloaded_model)

    top1_parity = float(np.mean([a == b for a, b in zip(mem_top1, disk_top1)]))
    max_diff = float((mem_logits - disk_logits).abs().max().item())
    mean_cos = float(F.cosine_similarity(mem_logits, disk_logits, dim=-1).mean().item())
    hook_count = count_registered_hooks(reloaded_model)

    passed = (
        top1_parity == 1.0
        and max_diff <= float(max_allowed_logit_diff)
        and hook_count == 0
    )
    return ParityReport(
        n_probe_sequences=len(probe_sequences),
        top1_parity=top1_parity,
        max_abs_logit_diff=max_diff,
        mean_logit_cosine=mean_cos,
        reloaded_hook_count=hook_count,
        passed=passed,
    )


__all__ = [
    "DEFAULT_HOLDOUT_PATTERNS",
    "ParityReport",
    "PurityReport",
    "apply_weight_deltas_bf16",
    "audit_no_grad_scripts",
    "load_weight_deltas",
    "make_orthogonal_control",
    "make_sparse_row_delta",
    "restore_weight_deltas",
    "save_weight_deltas",
    "verify_checkpoint_purity",
    "verify_disk_reload_parity",
]
