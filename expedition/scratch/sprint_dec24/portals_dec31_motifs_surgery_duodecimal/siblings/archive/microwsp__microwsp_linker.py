"""Neural linker for merging multiple .wsp binaries into one flat .wsp file.

Each input module keeps its own disjoint slice of working columns (registers)
and gets prefixed internal names for tensors, lookup tables, sparse tables,
blocks, and cell-bus entries. Linked modules share one byte-grid front-end and
produce exact 0.000000 difference compared to running each module alone.
"""

from __future__ import annotations

import copy
import json
from pathlib import Path
from typing import Any

import numpy as np

from .runtime import (
    ABI_VERSION,
    DEFAULT_GRID_COLS,
    DEFAULT_TAB_WIDTH,
    _normalize_blocks,
    _read_raw_wsp,
)

_BLOCK_TENSOR_FIELDS = (
    "tok_emb", "col_emb", "pre_conv_w", "pre_conv_b", "pref1_w", "gate1_w", "gate1_b",
    "pref2_w", "fuse_w", "fuse_b", "col_sum_w", "col_sum_b", "col_max_w", "col_max_b",
    "mlp1_w", "mlp1_b", "mlp2_w", "mlp2_b",
    "lut", "table", "out_b", "key_w", "key_b", "val_w", "val_b", "gate_w", "gate_b",
    "init_state", "h_w", "h_b", "keep_w", "keep_b", "upd_w", "upd_b", "out_w",
    "wq", "wk", "wv", "wo", "b_rel", "b_sink", "attn_b",
    "ffn1_w", "ffn1_b", "ffn2_w", "ffn2_b", "line_w", "line_b",
)
_SLOT_TENSOR_FIELDS = (
    "slot_keep_w", "slot_keep_b", "slot_val_w", "slot_val_b", "slot_gate_w", "slot_gate_b",
)
_DOC_HEAD_TENSOR_FIELDS = (
    "pool_gate_w", "pool_gate_b", "doc1_w", "doc1_b", "doc2_w", "doc2_b",
)
_BUS_FIELDS = ("cell_out", "mask_bus")
_OFFSET_FIELDS = ("in_offset", "out_offset", "readout_in_offset", "compare_in_offset")


def _unique_name(base: str, used: set[str]) -> str:
    cand = base
    suffix = 1
    while cand in used:
        cand = f"{base}_{suffix}"
        suffix += 1
    used.add(cand)
    return cand


def _relocate_block(
    block: dict[str, Any],
    pfx: str,
    reg_shift: int,
    head_rename_map: dict[str, str],
    fallback_head_prefix: str,
    module_name_map: dict[str, str],
) -> dict[str, Any]:
    blk = copy.deepcopy(block)
    if "id" in blk:
        blk["id"] = f"{pfx}{blk['id']}"
    if "module" in blk and blk["module"] in module_name_map:
        blk["module"] = module_name_map[blk["module"]]

    for field in _BLOCK_TENSOR_FIELDS:
        if field in blk and blk[field] is not None:
            blk[field] = f"{pfx}{blk[field]}"
    for field in _BUS_FIELDS:
        if field in blk and blk[field] is not None:
            blk[field] = f"{pfx}{blk[field]}"
    for field in _OFFSET_FIELDS:
        if field in blk and blk[field] is not None:
            blk[field] = int(blk[field]) + reg_shift

    for bank in blk.get("conv_banks", ()):
        if "w" in bank:
            bank["w"] = f"{pfx}{bank['w']}"
        if "b" in bank and bank["b"] is not None:
            bank["b"] = f"{pfx}{bank['b']}"

    slots = blk.get("slots")
    if isinstance(slots, dict):
        for field in _SLOT_TENSOR_FIELDS:
            if field in slots and slots[field] is not None:
                slots[field] = f"{pfx}{slots[field]}"

    if "head_names" in blk:
        blk["head_names"] = [
            head_rename_map.get(h, f"{fallback_head_prefix}{h}")
            for h in blk["head_names"]
        ]

    for dh in blk.get("doc_heads", ()):
        old_name = dh["name"]
        dh["name"] = head_rename_map.get(old_name, f"{fallback_head_prefix}{old_name}")
        for field in _DOC_HEAD_TENSOR_FIELDS:
            if field in dh and dh[field] is not None:
                dh[field] = f"{pfx}{dh[field]}"

    return blk


def _verify_unique_outputs(linked_blocks: list[dict[str, Any]]) -> None:
    seen_out_names: set[str] = set()
    for blk in linked_blocks:
        if blk.get("type") != "banded_attn_readout":
            continue
        for hn in blk.get("head_names", ()):
            if hn in seen_out_names:
                raise ValueError(f"Linker head collision detected: '{hn}'")
            seen_out_names.add(hn)
        for dh in blk.get("doc_heads", ()):
            dn = dh["name"]
            if dn in seen_out_names:
                raise ValueError(f"Linker doc_head collision detected: '{dn}'")
            seen_out_names.add(dn)


def link(
    wsp_paths: list[str | Path],
    out_path: str | Path,
    module_names: list[str] | None = None,
) -> dict[str, Any]:
    """Link 2 or more .wsp files into one flat .wsp binary with zero interference."""
    if len(wsp_paths) < 2:
        raise ValueError("link requires at least 2 input .wsp files")
    if module_names is not None and len(module_names) != len(wsp_paths):
        raise ValueError("module_names length must match wsp_paths length")

    loaded = [_read_raw_wsp(p) for p in wsp_paths]
    tab_widths = {int(m.get("tab_width", DEFAULT_TAB_WIDTH)) for m, _, _ in loaded}
    if len(tab_widths) != 1:
        raise ValueError(f"Cannot link modules with mismatched tab_width: {sorted(tab_widths)}")
    tab_width = next(iter(tab_widths))
    linked_grid_cols = max(int(m.get("grid_cols", DEFAULT_GRID_COLS)) for m, _, _ in loaded)

    used_mod_names: set[str] = set()
    used_prefixes: set[str] = set()

    linked_modules_meta: list[dict[str, Any]] = []
    linked_blocks: list[dict[str, Any]] = []
    linked_trits_meta: list[dict[str, Any]] = []
    linked_vecs_meta: list[dict[str, Any]] = []
    linked_luts_meta: list[dict[str, Any]] = []
    linked_sp_meta: list[dict[str, Any]] = []

    chunks: dict[str, list[np.ndarray]] = {
        "trits": [],
        "vecs": [],
        "luts": [],
        "sp_keys": [],
        "sp_indptr": [],
        "sp_cols": [],
        "sp_vals": [],
    }
    offsets = {k: 0 for k in chunks}
    sp_offset_fields = (
        ("keys_offset", "sp_keys"),
        ("indptr_offset", "sp_indptr"),
        ("cols_offset", "sp_cols"),
        ("vals_offset", "sp_vals"),
    )
    reg_cursor = 0

    for idx, (manifest, raw, _) in enumerate(loaded):
        in_mods = manifest.get("modules", [])
        override = module_names[idx] if module_names is not None else None

        if len(in_mods) == 1:
            base_name = override or str(in_mods[0]["name"])
            unique_name = _unique_name(base_name, used_mod_names)
            mod_name_map = {str(in_mods[0]["name"]): unique_name}
            fallback_head_prefix = f"{unique_name}."
            pfx_base = unique_name
        else:
            mod_name_map = {}
            for mi in in_mods:
                old_n = str(mi["name"])
                cand_base = f"{override}_{old_n}" if override else old_n
                mod_name_map[old_n] = _unique_name(cand_base, used_mod_names)
            fallback_head_prefix = f"{override}." if override else ""
            pfx_base = override or f"bundle{idx}"

        pfx = f"{_unique_name(pfx_base, used_prefixes)}__"

        reg_shift = reg_cursor
        reg_cursor += int(manifest["num_regs"])

        head_rename_map: dict[str, str] = {}
        for mi in in_mods:
            new_m_name = mod_name_map[str(mi["name"])]
            old_heads = list(mi.get("heads", ()))
            local_heads = list(mi.get("local_heads", old_heads))
            old_docs = list(mi.get("doc_scores", ()))
            local_docs = list(mi.get("local_doc_scores", old_docs))

            new_heads: list[str] = []
            for old_h, loc_h in zip(old_heads, local_heads, strict=True):
                nh = f"{new_m_name}.{loc_h}"
                head_rename_map[old_h] = nh
                new_heads.append(nh)

            new_docs: list[str] = []
            for old_d, loc_d in zip(old_docs, local_docs, strict=True):
                nd = f"{new_m_name}.{loc_d}"
                head_rename_map[old_d] = nd
                new_docs.append(nd)

            linked_modules_meta.append({
                "name": new_m_name,
                "reg_offset": int(mi["reg_offset"]) + reg_shift,
                "reg_dim": int(mi["reg_dim"]),
                "heads": new_heads,
                "local_heads": local_heads,
                "doc_scores": new_docs,
                "local_doc_scores": local_docs,
            })

        t_meta = manifest["tensors"]
        for te in t_meta.get("trits", ()):
            e = copy.deepcopy(te)
            e["name"] = f"{pfx}{e['name']}"
            e["byte_offset"] = int(e["byte_offset"]) + offsets["trits"]
            if "scale" in e and e["scale"] is not None:
                e["scale"] = f"{pfx}{e['scale']}"
            linked_trits_meta.append(e)

        for ve in t_meta.get("vecs", ()):
            e = copy.deepcopy(ve)
            e["name"] = f"{pfx}{e['name']}"
            e["offset"] = int(e["offset"]) + offsets["vecs"]
            linked_vecs_meta.append(e)

        for le in t_meta.get("luts", ()):
            e = copy.deepcopy(le)
            e["name"] = f"{pfx}{e['name']}"
            e["offset"] = int(e["offset"]) + offsets["luts"]
            linked_luts_meta.append(e)

        for se in t_meta.get("sparse_tables", ()):
            e = copy.deepcopy(se)
            e["name"] = f"{pfx}{e['name']}"
            for field, buf_key in sp_offset_fields:
                e[field] = int(e[field]) + offsets[buf_key]
            if "scale" in e and e["scale"] is not None:
                e["scale"] = f"{pfx}{e['scale']}"
            linked_sp_meta.append(e)

        for key in chunks:
            chunks[key].append(raw[key])
            offsets[key] += int(len(raw[key]))

        orig_cols = int(manifest.get("grid_cols", DEFAULT_GRID_COLS))
        norm_blocks = copy.deepcopy(manifest["blocks"])
        _normalize_blocks(norm_blocks, orig_cols)
        for blk in norm_blocks:
            rel_blk = _relocate_block(
                blk, pfx, reg_shift, head_rename_map, fallback_head_prefix, mod_name_map
            )
            linked_blocks.append(rel_blk)

    _verify_unique_outputs(linked_blocks)

    linked_manifest = {
        "abi_version": ABI_VERSION,
        "grid_cols": linked_grid_cols,
        "tab_width": tab_width,
        "num_regs": reg_cursor,
        "modules": linked_modules_meta,
        "tensors": {
            "trits": linked_trits_meta,
            "vecs": linked_vecs_meta,
            "luts": linked_luts_meta,
            "sparse_tables": linked_sp_meta,
        },
        "blocks": linked_blocks,
    }

    manifest_bytes = np.frombuffer(
        json.dumps(linked_manifest, separators=(",", ":"), sort_keys=False).encode("utf-8"),
        dtype=np.uint8,
    )
    dtypes = {
        "trits": np.uint8,
        "vecs": np.float32,
        "luts": np.uint8,
        "sp_keys": np.uint32,
        "sp_indptr": np.int32,
        "sp_cols": np.uint16,
        "sp_vals": np.int8,
    }
    merged_arrays = {
        k: (np.concatenate(chunks[k]) if chunks[k] else np.zeros((0,), dtype=dt))
        for k, dt in dtypes.items()
    }
    out_file = Path(out_path)
    out_file.parent.mkdir(parents=True, exist_ok=True)
    with open(out_file, "wb") as fh:
        np.savez_compressed(fh, manifest=manifest_bytes, **merged_arrays)

    size_bytes = out_file.stat().st_size
    return {
        "path": str(out_file),
        "size_bytes": size_bytes,
        "size_kib": round(size_bytes / 1024.0, 3),
        "num_modules": len(linked_modules_meta),
        "modules": [m["name"] for m in linked_modules_meta],
        "num_regs": reg_cursor,
        "num_blocks": len(linked_blocks),
    }
