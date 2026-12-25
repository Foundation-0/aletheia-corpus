"""Binary-only Apple silicon Metal runtime bridge (`libfermion_n2.dylib`, SHA-256 verified)."""
from __future__ import annotations

import ctypes
import hashlib
import os
import platform
from pathlib import Path
from typing import Optional

import numpy as np

from .brand import BRAND_NAME, DYLIB_PATH, METALLIB_PATH, MODEL_NAME, NATIVE_DIR, SHA256SUMS_PATH
from .profiles import kv_display_label

VOCAB_SIZE = 200058


METALLIB_M32_NAME = "fermion_n2_m32.metallib"


def select_metallib() -> Path:
    """Metal 4 library on macOS 26+; the Metal 3.2 library (same decode kernels; chunked prefill on simdgroup_matrix;
    no tensor ops) on macOS 15, or when FERMION_METAL32=1. Falls back to the Metal 4 library when the 3.2 one is absent."""
    m32 = METALLIB_PATH.with_name(METALLIB_M32_NAME)
    want32 = os.environ.get("FERMION_METAL32", "").strip().lower() in ("1", "true", "yes")
    if not want32:
        try:
            from .platform_check import macos_version
            v = macos_version()
            want32 = bool(v) and v[0] < 26
        except Exception:
            want32 = False
    return m32 if (want32 and m32.is_file()) else METALLIB_PATH


class GpuStallError(RuntimeError):
    """A Metal command buffer did not complete within FV51_CB_TIMEOUT_S: the native context refuses further GPU work
    until ColliderNativeEngine.try_recover() succeeds."""


def device_budget_bytes(dylib_path: Optional[Path] = None) -> int:
    """Metal's recommendedMaxWorkingSetSize for the default GPU (0 when unknown), without loading the model."""
    try:
        lib = ctypes.CDLL(str(dylib_path or DYLIB_PATH))
        fn = getattr(lib, "fv51_device_budget", None)
        if fn is None:
            return 0
        fn.argtypes = []
        fn.restype = ctypes.c_uint64
        return int(fn())
    except Exception:
        return 0


def platform_ok() -> bool:
    return platform.system() == "Darwin" and platform.machine().lower() == "arm64"


def _sha256_pins() -> dict[str, str]:
    pins: dict[str, str] = {}
    if SHA256SUMS_PATH.is_file():
        for line in SHA256SUMS_PATH.read_text(encoding="utf-8").splitlines():
            parts = line.split()
            if len(parts) == 2:
                pins[parts[1]] = parts[0]
    return pins


def verify_native_asset(path: Path) -> tuple[bool, str]:
    """Verify bundled native binary against SHA256SUMS.txt."""
    if not path.is_file():
        return False, f"missing: {path.name}"
    pins = _sha256_pins()
    expected = pins.get(path.name)
    if not expected:
        return True, f"{path.name} ({path.stat().st_size / (1024 * 1024):.2f} MB)"
    got = hashlib.sha256(path.read_bytes()).hexdigest()
    if got != expected:
        return False, f"sha256 mismatch for {path.name}; reinstall fermion-research"
    size_str = (
        f"{path.stat().st_size / (1024 * 1024):.2f} MB"
        if path.stat().st_size >= 1024 * 1024
        else f"{path.stat().st_size // 1024} KB"
    )
    return True, f"{path.name} ({size_str}, sha256 verified)"


def _checked_native_paths(dylib_path: Path, metallib_path: Path) -> tuple[Path, Path]:
    if not platform_ok():
        raise RuntimeError(
            f"Neutrino-2's Metal runtime requires macOS on Apple Silicon (arm64); "
            f"detected {platform.system()} {platform.machine()}."
        )
    if not os.environ.get("FERMION_SKIP_NATIVE_SHA"):
        for p in (dylib_path, metallib_path):
            if p.parent == NATIVE_DIR:
                ok, detail = verify_native_asset(p)
                if not ok:
                    raise RuntimeError(detail)
    return dylib_path, metallib_path


class ColliderNativeEngine:
    """Thin ctypes interface to the compiled Fermion Metal native runtime (Metal 4, or Metal 3.2 on macOS 15)."""

    def __init__(
        self,
        model_path: Path,
        metallib_path: Optional[Path] = None,
        dylib_path: Optional[Path] = None,
        max_seq: int = 32768,
        spec_path: Optional[Path] = None,
        kv_mode: str = "k4v2",
        kv_blk_skip: bool = False,
        quiet: bool = False,
    ):
        self.max_seq = int(max_seq)
        self.model_path = Path(model_path)
        dylib_path = Path(dylib_path) if dylib_path is not None else DYLIB_PATH
        if metallib_path is None:
            metallib_path = select_metallib()
        metallib_path = Path(metallib_path)
        dylib_path, metallib_path = _checked_native_paths(dylib_path, metallib_path)
        self._dylib_path = dylib_path
        self._metallib_path = metallib_path
        # Prefill short prompts (<384 new tokens) in one chunk instead of 128-token chunks: each chunk re-reads every
        # expert for all 48 passes, so tool outputs / chat turns of 150-380 tokens prefill 20-38% faster (M5 A/B).
        os.environ.setdefault("FV51_PREFILL_CHUNK", "512")
        self._lib = ctypes.CDLL(str(dylib_path))
        self._bind_abi()

        self._ctx = self._lib.fv51_create_ex(
            str(self.model_path).encode("utf-8"),
            str(metallib_path).encode("utf-8"),
            ctypes.c_uint32(self.max_seq),
            str(kv_mode).encode("utf-8"),
            ctypes.c_int(1 if kv_blk_skip else 0),
        )
        if not self._ctx:
            raise RuntimeError(f"Failed to initialize the Metal engine from {self.model_path}")

        self.kv_mode = self._lib.fv51_get_kv_mode(self._ctx).decode("utf-8")
        self.kv_blk_skip = bool(self._lib.fv51_get_kv_blk_skip(self._ctx))
        self.kv_bytes = int(self._lib.fv51_kv_bytes(self._ctx))
        self.kv_mb = float(self.kv_bytes) / (1024.0 * 1024.0)

        self.spec_loaded = False
        if spec_path is not None and Path(spec_path).exists():
            self.load_spec(Path(spec_path))

        # Pre-allocated scratch buffers (zero per-step Python allocations)
        self._logits_buf = np.zeros(VOCAB_SIZE, dtype=np.float32)
        self._logits_ptr = self._logits_buf.ctypes.data_as(ctypes.POINTER(ctypes.c_float))
        self._batch_logits_buf = np.zeros((16, VOCAB_SIZE), dtype=np.float32)
        self._batch_logits_ptr = self._batch_logits_buf.ctypes.data_as(ctypes.POINTER(ctypes.c_float))
        self._batch_argmax_buf = np.zeros(16, dtype=np.uint32)
        self._batch_argmax_ptr = self._batch_argmax_buf.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32))
        self._batch_margins_buf = np.zeros(16, dtype=np.float32)
        self._batch_margins_ptr = self._batch_margins_buf.ctypes.data_as(ctypes.POINTER(ctypes.c_float))

        self._draft_ids_buf = np.zeros(8, dtype=np.uint32)
        self._draft_confs_buf = np.zeros(8, dtype=np.float32)
        self._draft_sl_ids_buf = np.zeros((8, 128), dtype=np.uint32)
        self._draft_sl_probs_buf = np.zeros((8, 128), dtype=np.float32)
        self._draft_sl_logits_buf = np.zeros((8, 128), dtype=np.float32)
        self._draft_urand_buf = np.zeros(8, dtype=np.float32)

        self._e3_topk_ids_buf = np.zeros((4, 8), dtype=np.uint32)
        self._e3_topk_probs_buf = np.zeros((4, 8), dtype=np.float32)
        self._e3_confs_buf = np.zeros(4, dtype=np.float32)
        self._e3_sampled_buf = np.zeros(4, dtype=np.uint32)
        self._e3_new_hid_buf = np.zeros(4, dtype=np.uint32)
        self._e3_tok_in_buf = np.zeros(4, dtype=np.uint32)
        self._e3_phid_in_buf = np.zeros(4, dtype=np.uint32)
        self._e3_anc_in_buf = np.zeros(4, dtype=np.uint32)

        self._e3_cb_tver = np.zeros(8, dtype=np.float32)
        self._e3_cb_cala = np.ones(8, dtype=np.float32)
        self._e3_cb_calb = np.zeros(8, dtype=np.float32)
        self._e3_cb_ur32 = np.full(32, 0.5, dtype=np.float32)
        self._e3_cb_ub16 = np.full(16, 0.5, dtype=np.float32)
        self._e3_cb_toks = np.zeros(8, dtype=np.uint32)
        self._e3_cb_par = np.zeros(8, dtype=np.int32)
        self._e3_cb_dep = np.zeros(8, dtype=np.uint32)
        self._e3_cb_t1 = np.full(8, -1, dtype=np.int32)
        self._e3_cb_rc = np.full(8, -1.0, dtype=np.float32)
        self._e3_cb_sl = np.full(8, -1, dtype=np.int32)
        self._e3_cb_sl_ids = np.zeros((16, 128), dtype=np.uint32)
        self._e3_cb_sl_p = np.zeros((16, 128), dtype=np.float32)

        self._e3_cb16_tver = np.zeros(16, dtype=np.float32)
        self._e3_cb16_cala = np.ones(16, dtype=np.float32)
        self._e3_cb16_calb = np.zeros(16, dtype=np.float32)
        self._e3_cb16_ur64 = np.full(64, 0.5, dtype=np.float32)
        self._e3_cb16_ub32 = np.full(32, 0.5, dtype=np.float32)
        self._e3_cb16_toks = np.zeros(16, dtype=np.uint32)
        self._e3_cb16_par = np.zeros(16, dtype=np.int32)
        self._e3_cb16_dep = np.zeros(16, dtype=np.uint32)
        self._e3_cb16_t1 = np.full(16, -1, dtype=np.int32)
        self._e3_cb16_rc = np.full(16, -1.0, dtype=np.float32)
        self._e3_cb16_sl = np.full(16, -1, dtype=np.int32)
        self._e3_cb16_sl_ids = np.zeros((32, 128), dtype=np.uint32)
        self._e3_cb16_sl_p = np.zeros((32, 128), dtype=np.float32)

        self.load_time_s = float(self._lib.fv51_load_time_s(self._ctx))
        self.resident_gb = float(self._lib.fv51_resident_bytes(self._ctx)) / 1e9
        if not quiet:
            kind_tag = "speculative decoding" if self.spec_kind() == 2 else ("Speculative" if self.spec_kind() == 1 else "")
            spec_note = f" + {kind_tag}" if self.spec_loaded and kind_tag else ""
            print(
                f"[{BRAND_NAME}] Loaded {MODEL_NAME}{spec_note} "
                f"(phys={self.phys_footprint_gb():.2f} GB, res={self.resident_gb:.2f} GB, "
                f"KV={self.kv_label()} {self.kv_mb:.1f} MB, ctx={self.max_seq}) in {self.load_time_s:.2f}s",
                flush=True,
            )

    def _bind_abi(self):
        L = self._lib
        L.fv51_create_ex.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_uint32, ctypes.c_char_p, ctypes.c_int]
        L.fv51_create_ex.restype = ctypes.c_void_p
        L.fv51_destroy.argtypes = [ctypes.c_void_p]
        L.fv51_destroy.restype = None
        L.fv51_reset_cache.argtypes = [ctypes.c_void_p]
        L.fv51_reset_cache.restype = None
        L.fv51_get_pos.argtypes = [ctypes.c_void_p]
        L.fv51_get_pos.restype = ctypes.c_uint32
        L.fv51_kv_bytes.argtypes = [ctypes.c_void_p]
        L.fv51_kv_bytes.restype = ctypes.c_uint64
        L.fv51_get_kv_mode.argtypes = [ctypes.c_void_p]
        L.fv51_get_kv_mode.restype = ctypes.c_char_p
        L.fv51_get_kv_blk_skip.argtypes = [ctypes.c_void_p]
        L.fv51_get_kv_blk_skip.restype = ctypes.c_int
        L.fv51_set_kv_blk_skip.argtypes = [ctypes.c_void_p, ctypes.c_int]
        L.fv51_set_kv_blk_skip.restype = None
        L.fv51_phys_footprint.argtypes = []
        L.fv51_phys_footprint.restype = ctypes.c_uint64
        L.fv51_step_token.argtypes = [ctypes.c_void_p, ctypes.c_uint32, ctypes.POINTER(ctypes.c_float)]
        L.fv51_step_token.restype = ctypes.c_int
        L.fv51_prefill_tokens.argtypes = [
            ctypes.c_void_p, ctypes.POINTER(ctypes.c_uint32), ctypes.c_uint32, ctypes.POINTER(ctypes.c_float)
        ]
        L.fv51_prefill_tokens.restype = ctypes.c_int
        L.fv51_last_gpu_ms.argtypes = [ctypes.c_void_p]
        L.fv51_last_gpu_ms.restype = ctypes.c_double
        L.fv51_last_margin.argtypes = [ctypes.c_void_p]
        L.fv51_last_margin.restype = ctypes.c_double
        L.fv51_last_verify_margins.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_float), ctypes.c_uint32]
        L.fv51_last_verify_margins.restype = None
        L.fv51_load_time_s.argtypes = [ctypes.c_void_p]
        L.fv51_load_time_s.restype = ctypes.c_double
        L.fv51_resident_bytes.argtypes = [ctypes.c_void_p]
        L.fv51_resident_bytes.restype = ctypes.c_uint64
        L.fv51_load_spec.argtypes = [ctypes.c_void_p, ctypes.c_char_p]
        L.fv51_load_spec.restype = ctypes.c_int
        L.fv51_set_spec_enabled.argtypes = [ctypes.c_void_p, ctypes.c_int]
        L.fv51_set_spec_enabled.restype = None
        L.fv51_has_spec.argtypes = [ctypes.c_void_p]
        L.fv51_has_spec.restype = ctypes.c_int
        L.fv51_spec_kind.argtypes = [ctypes.c_void_p]
        L.fv51_spec_kind.restype = ctypes.c_int
        L.fv51_verify_tree.argtypes = [
            ctypes.c_void_p,
            ctypes.POINTER(ctypes.c_uint32),
            ctypes.POINTER(ctypes.c_int32),
            ctypes.c_uint32,
            ctypes.POINTER(ctypes.c_uint32),
            ctypes.POINTER(ctypes.c_float),
        ]
        L.fv51_verify_tree.restype = ctypes.c_int
        L.fv51_commit_tree_path.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_uint32), ctypes.c_uint32]
        L.fv51_commit_tree_path.restype = ctypes.c_int
        L.fv51_eagle3_begin.argtypes = [
            ctypes.c_void_p, ctypes.c_uint32, ctypes.c_float, ctypes.c_float, ctypes.c_int, ctypes.c_uint32,
            ctypes.c_float, ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_float),
            ctypes.POINTER(ctypes.c_float), ctypes.POINTER(ctypes.c_uint32),
            ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_float),
        ]
        L.fv51_eagle3_begin.restype = ctypes.c_int
        L.fv51_eagle3_expand.argtypes = [
            ctypes.c_void_p, ctypes.c_uint32, ctypes.c_uint32,
            ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_uint32),
            ctypes.c_float, ctypes.c_float, ctypes.c_int, ctypes.c_uint32, ctypes.POINTER(ctypes.c_float),
            ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_float),
            ctypes.POINTER(ctypes.c_float), ctypes.POINTER(ctypes.c_uint32),
            ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_float),
        ]
        L.fv51_eagle3_expand.restype = ctypes.c_int
        _e3_tree_argtypes = [
            ctypes.c_void_p,
            ctypes.c_uint32,
            ctypes.c_uint32,
            ctypes.c_uint32,
            ctypes.c_int,
            ctypes.c_float,
            ctypes.c_float,
            ctypes.c_int,
            ctypes.POINTER(ctypes.c_float),
            ctypes.POINTER(ctypes.c_float),
            ctypes.POINTER(ctypes.c_float),
            ctypes.c_float,
            ctypes.c_float,
            ctypes.c_float,
            ctypes.c_float,
            ctypes.POINTER(ctypes.c_float),
            ctypes.POINTER(ctypes.c_float),
            ctypes.POINTER(ctypes.c_uint32),
            ctypes.POINTER(ctypes.c_uint32),
            ctypes.POINTER(ctypes.c_float),
            ctypes.POINTER(ctypes.c_float),
            ctypes.POINTER(ctypes.c_uint32),
            ctypes.POINTER(ctypes.c_int32),
            ctypes.POINTER(ctypes.c_uint32),
            ctypes.POINTER(ctypes.c_int32),
            ctypes.POINTER(ctypes.c_float),
            ctypes.POINTER(ctypes.c_int32),
            ctypes.POINTER(ctypes.c_uint32),
            ctypes.POINTER(ctypes.c_float),
        ]
        if hasattr(L, "fv51_eagle3_draft_tree"):
            L.fv51_eagle3_draft_tree.argtypes = _e3_tree_argtypes
            L.fv51_eagle3_draft_tree.restype = ctypes.c_int
        if hasattr(L, "fv51_eagle3_draft_tree16"):
            L.fv51_eagle3_draft_tree16.argtypes = _e3_tree_argtypes
            L.fv51_eagle3_draft_tree16.restype = ctypes.c_int
        if hasattr(L, "fv51_load_kvbridge"):
            L.fv51_load_kvbridge.argtypes = [ctypes.c_void_p, ctypes.c_char_p]
            L.fv51_load_kvbridge.restype = ctypes.c_int
            L.fv51_unload_kvbridge.argtypes = [ctypes.c_void_p]
            L.fv51_unload_kvbridge.restype = ctypes.c_int
            L.fv51_has_kvbridge.argtypes = [ctypes.c_void_p]
            L.fv51_has_kvbridge.restype = ctypes.c_int
            L.fv51_set_turbo_mode.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.c_float]
            L.fv51_set_turbo_mode.restype = ctypes.c_int
            L.fv51_turbo_stats.argtypes = [
                ctypes.c_void_p,
                ctypes.POINTER(ctypes.c_uint64),
                ctypes.POINTER(ctypes.c_uint64),
            ]
            L.fv51_turbo_stats.restype = None
        L.fv51_spec_draft.argtypes = [
            ctypes.c_void_p, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_float, ctypes.c_float, ctypes.c_int,
            ctypes.POINTER(ctypes.c_float), ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_float),
            ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_float), ctypes.POINTER(ctypes.c_float),
        ]
        L.fv51_spec_draft.restype = ctypes.c_int
        L.fv51_last_draft_ms.argtypes = [ctypes.c_void_p]
        L.fv51_last_draft_ms.restype = ctypes.c_double
        L.fv51_last_verify_ms.argtypes = [ctypes.c_void_p]
        L.fv51_last_verify_ms.restype = ctypes.c_double
        L.fv51_last_verify_avg_unique_experts.argtypes = [ctypes.c_void_p]
        L.fv51_last_verify_avg_unique_experts.restype = ctypes.c_double
        L.fv51_is_tier1_token.argtypes = [ctypes.c_void_p, ctypes.c_uint32]
        L.fv51_is_tier1_token.restype = ctypes.c_int
        if hasattr(L, "fv51_load_adapter"):
            L.fv51_load_adapter.argtypes = [ctypes.c_void_p, ctypes.c_char_p]
            L.fv51_load_adapter.restype = ctypes.c_int
            L.fv51_unload_adapter.argtypes = [ctypes.c_void_p]
            L.fv51_unload_adapter.restype = ctypes.c_int
            L.fv51_has_adapter.argtypes = [ctypes.c_void_p]
            L.fv51_has_adapter.restype = ctypes.c_int
            L.fv51_adapter_info.argtypes = [ctypes.c_void_p]
            L.fv51_adapter_info.restype = ctypes.c_char_p
        if hasattr(L, "fv51_snapshot_save"):
            L.fv51_snapshot_save.argtypes = [ctypes.c_void_p, ctypes.c_uint32, ctypes.c_int]
            L.fv51_snapshot_save.restype = ctypes.c_int
            L.fv51_snapshot_restore.argtypes = [ctypes.c_void_p, ctypes.c_uint32]
            L.fv51_snapshot_restore.restype = ctypes.c_int
            L.fv51_snapshot_clear.argtypes = [ctypes.c_void_p, ctypes.c_int]
            L.fv51_snapshot_clear.restype = None
            L.fv51_snapshot_pos.argtypes = [ctypes.c_void_p, ctypes.c_uint32]
            L.fv51_snapshot_pos.restype = ctypes.c_uint32
            L.fv51_snapshot_bytes.argtypes = [ctypes.c_void_p, ctypes.c_uint32]
            L.fv51_snapshot_bytes.restype = ctypes.c_uint64
        if hasattr(L, "fv51_snapshot_save_file"):
            L.fv51_snapshot_save_file.argtypes = [ctypes.c_void_p, ctypes.c_uint32, ctypes.c_char_p]
            L.fv51_snapshot_save_file.restype = ctypes.c_int
            L.fv51_snapshot_load_file.argtypes = [ctypes.c_void_p, ctypes.c_uint32, ctypes.c_char_p]
            L.fv51_snapshot_load_file.restype = ctypes.c_int
        if hasattr(L, "fv51_snapshot_save_file_ex"):
            L.fv51_snapshot_save_file_ex.argtypes = [
                ctypes.c_void_p, ctypes.c_uint32, ctypes.c_char_p,
                ctypes.c_char_p, ctypes.POINTER(ctypes.c_uint32), ctypes.c_uint32,
            ]
            L.fv51_snapshot_save_file_ex.restype = ctypes.c_int
            L.fv51_snapshot_load_file_ex.argtypes = [
                ctypes.c_void_p, ctypes.c_uint32, ctypes.c_char_p,
                ctypes.c_char_p, ctypes.POINTER(ctypes.c_uint32), ctypes.c_uint32,
                ctypes.POINTER(ctypes.c_uint32),
            ]
            L.fv51_snapshot_load_file_ex.restype = ctypes.c_int

        if hasattr(L, "fv51_is_poisoned"):
            L.fv51_is_poisoned.argtypes = [ctypes.c_void_p]
            L.fv51_is_poisoned.restype = ctypes.c_int
            L.fv51_last_error.argtypes = [ctypes.c_void_p]
            L.fv51_last_error.restype = ctypes.c_char_p
            L.fv51_gpu_mem.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint64)]
            L.fv51_gpu_mem.restype = None
        if hasattr(L, "fv51_try_recover"):
            L.fv51_try_recover.argtypes = [ctypes.c_void_p, ctypes.c_double]
            L.fv51_try_recover.restype = ctypes.c_int

    # ---- GPU health (bounded waits in the native library: a stalled command buffer poisons the context) ----
    def is_poisoned(self) -> bool:
        return bool(self._ctx and hasattr(self._lib, "fv51_is_poisoned") and self._lib.fv51_is_poisoned(self._ctx))

    def last_error(self) -> str:
        if not (self._ctx and hasattr(self._lib, "fv51_last_error")):
            return ""
        v = self._lib.fv51_last_error(self._ctx)
        return v.decode("utf-8", "replace") if v else ""

    def gpu_mem(self) -> Optional[tuple[int, int]]:
        """(allocated bytes, Metal budget bytes) or None on older native libraries."""
        if not (self._ctx and hasattr(self._lib, "fv51_gpu_mem")):
            return None
        a, b = ctypes.c_uint64(0), ctypes.c_uint64(0)
        self._lib.fv51_gpu_mem(self._ctx, ctypes.byref(a), ctypes.byref(b))
        return int(a.value), int(b.value)

    def try_recover(self, timeout_s: float = 30.0) -> bool:
        """Free KV snapshots and wait for a stalled GPU queue to drain; True when the engine is usable again."""
        if not self.is_poisoned():
            return True
        if not hasattr(self._lib, "fv51_try_recover"):
            return False
        return int(self._lib.fv51_try_recover(self._ctx, ctypes.c_double(float(timeout_s)))) == 0

    def _native_fail(self, what: str):
        err = self.last_error()
        msg = f"{what}: {err}" if err else what
        if self.is_poisoned():
            raise GpuStallError(msg)
        raise RuntimeError(msg)

    def kv_label(self) -> str:
        return kv_display_label(self.kv_mode, self.kv_blk_skip)

    def set_kv_blk_skip(self, enabled: bool) -> bool:
        if self._ctx:
            self._lib.fv51_set_kv_blk_skip(self._ctx, ctypes.c_int(1 if enabled else 0))
            self.kv_blk_skip = bool(self._lib.fv51_get_kv_blk_skip(self._ctx))
        return self.kv_blk_skip

    def phys_footprint_gb(self) -> float:
        return float(self._lib.fv51_phys_footprint()) / (1024.0 ** 3)

    def load_spec(self, spec_path: Path):
        rc = int(self._lib.fv51_load_spec(self._ctx, str(spec_path).encode("utf-8")))
        if rc != 0:
            raise RuntimeError(f"draft head load failed for {spec_path}")
        self.spec_loaded = True
        self.resident_gb = float(self._lib.fv51_resident_bytes(self._ctx)) / 1e9

    def load_adapter(self, fadapt_path: Path) -> dict:
        import json as _json
        if not hasattr(self._lib, "fv51_load_adapter"):
            raise RuntimeError("Native runtime does not support .fadapt LoRA adapters")
        rc = int(self._lib.fv51_load_adapter(self._ctx, str(fadapt_path).encode("utf-8")))
        if rc != 0:
            raise RuntimeError(f"adapter load failed (rc={rc}) for {fadapt_path}")
        raw = self._lib.fv51_adapter_info(self._ctx)
        return _json.loads(raw.decode("utf-8")) if raw else {}

    def unload_adapter(self) -> None:
        if self._ctx and hasattr(self._lib, "fv51_unload_adapter"):
            self._lib.fv51_unload_adapter(self._ctx)

    def has_adapter(self) -> bool:
        return bool(self._ctx and hasattr(self._lib, "fv51_has_adapter") and self._lib.fv51_has_adapter(self._ctx))

    def adapter_info(self) -> Optional[dict]:
        import json as _json
        if not self.has_adapter():
            return None
        raw = self._lib.fv51_adapter_info(self._ctx)
        return _json.loads(raw.decode("utf-8")) if raw else None

    def has_spec(self) -> bool:
        return bool(self.spec_loaded)

    def spec_kind(self) -> int:
        return int(self._lib.fv51_spec_kind(self._ctx)) if self._ctx else 0

    def set_spec_enabled(self, enabled: bool):
        if self._ctx:
            self._lib.fv51_set_spec_enabled(self._ctx, 1 if enabled else 0)

    def reset_cache(self):
        if self._ctx:
            self._lib.fv51_reset_cache(self._ctx)

    def has_snapshots(self) -> bool:
        return bool(self._ctx and hasattr(self._lib, "fv51_snapshot_save"))

    def snapshot_save(self, slot: int, full_global: bool = False) -> bool:
        if not self.has_snapshots():
            return False
        return int(self._lib.fv51_snapshot_save(self._ctx, ctypes.c_uint32(slot), 1 if full_global else 0)) == 0

    def snapshot_restore(self, slot: int) -> bool:
        if not self.has_snapshots():
            return False
        return int(self._lib.fv51_snapshot_restore(self._ctx, ctypes.c_uint32(slot))) == 0

    def snapshot_clear(self, slot: int = -1):
        if self.has_snapshots():
            self._lib.fv51_snapshot_clear(self._ctx, ctypes.c_int(slot))

    def snapshot_pos(self, slot: int) -> int:
        if not self.has_snapshots():
            return 0
        return int(self._lib.fv51_snapshot_pos(self._ctx, ctypes.c_uint32(slot)))

    def snapshot_bytes(self, slot: int) -> int:
        if not self.has_snapshots():
            return 0
        return int(self._lib.fv51_snapshot_bytes(self._ctx, ctypes.c_uint32(slot)))

    def has_disk_snapshots(self) -> bool:
        return bool(self._ctx and hasattr(self._lib, "fv51_snapshot_save_file_ex"))

    def snapshot_save_file(
        self,
        slot: int,
        path: Path,
        key_hash: Optional[bytes] = None,
        token_ids: Optional[list[int]] = None,
    ) -> bool:
        if not self.has_disk_snapshots():
            return False
        p_bytes = str(path).encode("utf-8")
        kh = key_hash if (key_hash is not None and len(key_hash) == 32) else None
        if token_ids:
            n = len(token_ids)
            arr = (ctypes.c_uint32 * n)(*[int(x) for x in token_ids])
            rc = int(self._lib.fv51_snapshot_save_file_ex(self._ctx, ctypes.c_uint32(slot), p_bytes, kh, arr, ctypes.c_uint32(n)))
        else:
            rc = int(self._lib.fv51_snapshot_save_file_ex(self._ctx, ctypes.c_uint32(slot), p_bytes, kh, None, ctypes.c_uint32(0)))
        return rc == 0

    def snapshot_load_file(
        self,
        slot: int,
        path: Path,
        expected_key_hash: Optional[bytes] = None,
    ) -> tuple[bool, list[int]]:
        if not self.has_disk_snapshots() or not Path(path).exists():
            return False, []
        p_bytes = str(path).encode("utf-8")
        kh = expected_key_hash if (expected_key_hash is not None and len(expected_key_hash) == 32) else None
        max_tok = max(1, int(self.max_seq))
        out_arr = (ctypes.c_uint32 * max_tok)()
        out_n = ctypes.c_uint32(0)
        rc = int(self._lib.fv51_snapshot_load_file_ex(
            self._ctx, ctypes.c_uint32(slot), p_bytes, kh,
            out_arr, ctypes.c_uint32(max_tok), ctypes.byref(out_n),
        ))
        if rc != 0:
            return False, []
        n = int(out_n.value)
        return True, [int(out_arr[i]) for i in range(n)]

    def get_pos(self) -> int:
        return int(self._lib.fv51_get_pos(self._ctx)) if self._ctx else 0

    def last_gpu_ms(self) -> float:
        return float(self._lib.fv51_last_gpu_ms(self._ctx)) if self._ctx else 0.0

    def last_margin(self) -> float:
        return float(self._lib.fv51_last_margin(self._ctx)) if self._ctx else 0.0

    def last_verify_margins(self, m: int) -> list[float]:
        if not self._ctx or m < 1 or m > 16:
            return [0.0] * max(0, m)
        self._lib.fv51_last_verify_margins(self._ctx, self._batch_margins_ptr, ctypes.c_uint32(m))
        return [float(self._batch_margins_buf[i]) for i in range(m)]

    def last_draft_ms(self) -> float:
        return float(self._lib.fv51_last_draft_ms(self._ctx)) if self._ctx else 0.0

    def last_verify_ms(self) -> float:
        return float(self._lib.fv51_last_verify_ms(self._ctx)) if self._ctx else 0.0

    def last_verify_avg_unique_experts(self) -> float:
        return float(self._lib.fv51_last_verify_avg_unique_experts(self._ctx)) if self._ctx else 8.0

    def is_tier1_token(self, token_id: int) -> bool:
        return bool(self._lib.fv51_is_tier1_token(self._ctx, int(token_id))) if self._ctx else True

    def prefill_tokens(self, token_ids: list[int], need_logits: bool = True) -> tuple[int, Optional[np.ndarray]]:
        n = len(token_ids)
        arr = (ctypes.c_uint32 * n)(*token_ids)
        ptr = self._logits_ptr if need_logits else None
        tok = int(self._lib.fv51_prefill_tokens(self._ctx, arr, n, ptr))
        if tok < 0:
            self._native_fail(f"prefill failed (pos={self.get_pos()}, n={n}, max_seq={self.max_seq})")
        return tok, (self._logits_buf if need_logits else None)

    def step_token(self, token_id: int, need_logits: bool = True) -> tuple[int, Optional[np.ndarray]]:
        ptr = self._logits_ptr if need_logits else None
        tok = int(self._lib.fv51_step_token(self._ctx, int(token_id), ptr))
        if tok < 0:
            self._native_fail(f"step failed (pos={self.get_pos()}, max_seq={self.max_seq})")
        return tok, (self._logits_buf if need_logits else None)

    def verify_tree(
        self, token_ids: list[int], parent_idx: Optional[list[int]] = None, need_logits: bool = False
    ) -> tuple[list[int], Optional[np.ndarray]]:
        m = len(token_ids)
        if m < 1 or m > 16:
            raise ValueError(f"verify_tree requires 1 <= M <= 16, got {m}")
        arr = (ctypes.c_uint32 * m)(*token_ids)
        par = (ctypes.c_int32 * m)(*parent_idx) if parent_idx is not None else None
        lptr = self._batch_logits_ptr if need_logits else None
        rc = int(self._lib.fv51_verify_tree(self._ctx, arr, par, m, self._batch_argmax_ptr, lptr))
        if rc != 0:
            self._native_fail(f"verify_tree failed (pos={self.get_pos()}, M={m}, max_seq={self.max_seq})")
        return [int(self._batch_argmax_buf[i]) for i in range(m)], (self._batch_logits_buf[:m] if need_logits else None)

    def commit_tree_path(self, path_indices: list[int]):
        plen = len(path_indices)
        arr = (ctypes.c_uint32 * plen)(*[int(x) for x in path_indices])
        rc = int(self._lib.fv51_commit_tree_path(self._ctx, arr, ctypes.c_uint32(plen)))
        if rc != 0:
            self._native_fail(f"commit_tree_path failed (path={path_indices})")

    def draft_begin(
        self,
        anchor_token: int,
        temperature: float = 0.0,
        top_p: float = 0.95,
        use_full_vocab: bool = False,
        top_k_out: int = 4,
        need_shortlist: bool = False,
        rng: Optional[np.random.Generator] = None,
    ) -> dict:
        u = float(rng.random()) if (temperature > 1e-5 and rng is not None) else (
            float(np.random.random()) if temperature > 1e-5 else 0.5
        )
        sl_ids_ptr = self._draft_sl_ids_buf.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)) if need_shortlist else None
        sl_p_ptr = self._draft_sl_probs_buf.ctypes.data_as(ctypes.POINTER(ctypes.c_float)) if need_shortlist else None
        k_out = min(max(1, int(top_k_out)), 8)
        rc = int(
            self._lib.fv51_eagle3_begin(
                self._ctx,
                ctypes.c_uint32(int(anchor_token)),
                ctypes.c_float(float(temperature)),
                ctypes.c_float(float(top_p)),
                1 if use_full_vocab else 0,
                ctypes.c_uint32(k_out),
                ctypes.c_float(u),
                self._e3_topk_ids_buf.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
                self._e3_topk_probs_buf.ctypes.data_as(ctypes.POINTER(ctypes.c_float)),
                self._e3_confs_buf.ctypes.data_as(ctypes.POINTER(ctypes.c_float)),
                self._e3_sampled_buf.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
                sl_ids_ptr,
                sl_p_ptr,
            )
        )
        if rc != 0:
            self._native_fail(f"draft_begin failed (pos={self.get_pos()})")
        out = {
            "hid_idx": 0,
            "topk_ids": [int(self._e3_topk_ids_buf[0, j]) for j in range(k_out)],
            "topk_probs": [float(self._e3_topk_probs_buf[0, j]) for j in range(k_out)],
            "conf": float(self._e3_confs_buf[0]),
            "sampled_id": int(self._e3_sampled_buf[0]),
            "draft_ms": self.last_draft_ms(),
        }
        if need_shortlist:
            out["sl_ids"] = self._draft_sl_ids_buf[0].copy()
            out["sl_probs"] = self._draft_sl_probs_buf[0].copy()
        return out

    def draft_expand(
        self,
        depth: int,
        token_ids: list[int],
        parent_hid_idx: list[int],
        self_anc_mask: list[int],
        temperature: float = 0.0,
        top_p: float = 0.95,
        use_full_vocab: bool = False,
        top_k_out: int = 4,
        need_shortlist: bool = False,
        rng: Optional[np.random.Generator] = None,
    ) -> dict:
        w = len(token_ids)
        if w < 1 or w > 4:
            raise ValueError(f"draft_expand requires 1 <= W <= 4, got {w}")
        for i in range(w):
            self._e3_tok_in_buf[i] = int(token_ids[i])
            self._e3_phid_in_buf[i] = int(parent_hid_idx[i])
            self._e3_anc_in_buf[i] = int(self_anc_mask[i])
        if temperature > 1e-5:
            self._draft_urand_buf[:w] = rng.random(w, dtype=np.float32) if rng is not None else np.random.random(w).astype(np.float32)
            ur_ptr = self._draft_urand_buf.ctypes.data_as(ctypes.POINTER(ctypes.c_float))
        else:
            ur_ptr = None
        sl_ids_ptr = self._draft_sl_ids_buf.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)) if need_shortlist else None
        sl_p_ptr = self._draft_sl_probs_buf.ctypes.data_as(ctypes.POINTER(ctypes.c_float)) if need_shortlist else None
        k_out = min(max(1, int(top_k_out)), 8)
        rc = int(
            self._lib.fv51_eagle3_expand(
                self._ctx,
                ctypes.c_uint32(w),
                ctypes.c_uint32(int(depth)),
                self._e3_tok_in_buf.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
                self._e3_phid_in_buf.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
                self._e3_anc_in_buf.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
                ctypes.c_float(float(temperature)),
                ctypes.c_float(float(top_p)),
                1 if use_full_vocab else 0,
                ctypes.c_uint32(k_out),
                ur_ptr,
                self._e3_new_hid_buf.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
                self._e3_topk_ids_buf.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
                self._e3_topk_probs_buf.ctypes.data_as(ctypes.POINTER(ctypes.c_float)),
                self._e3_confs_buf.ctypes.data_as(ctypes.POINTER(ctypes.c_float)),
                self._e3_sampled_buf.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
                sl_ids_ptr,
                sl_p_ptr,
            )
        )
        if rc != 0:
            self._native_fail(f"draft_expand failed (pos={self.get_pos()}, W={w}, depth={depth})")
        out = {
            "new_hid_idx": [int(self._e3_new_hid_buf[i]) for i in range(w)],
            "topk_ids": [[int(self._e3_topk_ids_buf[i, j]) for j in range(k_out)] for i in range(w)],
            "topk_probs": [[float(self._e3_topk_probs_buf[i, j]) for j in range(k_out)] for i in range(w)],
            "confs": [float(self._e3_confs_buf[i]) for i in range(w)],
            "sampled_ids": [int(self._e3_sampled_buf[i]) for i in range(w)],
            "draft_ms": self.last_draft_ms(),
        }
        if need_shortlist:
            out["sl_ids"] = self._draft_sl_ids_buf[:w].copy()
            out["sl_probs"] = self._draft_sl_probs_buf[:w].copy()
        return out

    def spec_draft(
        self,
        anchor_token: int,
        k: int = 7,
        temperature: float = 0.0,
        top_p: float = 0.95,
        use_full_vocab: bool = False,
        need_shortlist: bool = False,
        rng: Optional[np.random.Generator] = None,
    ) -> dict:
        if k < 1 or k > 7:
            raise ValueError(f"spec_draft requires 1 <= k <= 7, got {k}")
        if temperature > 1e-5:
            self._draft_urand_buf[:k] = rng.random(k, dtype=np.float32) if rng is not None else np.random.random(k).astype(np.float32)
            ur_ptr = self._draft_urand_buf.ctypes.data_as(ctypes.POINTER(ctypes.c_float))
        else:
            ur_ptr = None
        sl_ids_ptr = self._draft_sl_ids_buf.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)) if need_shortlist else None
        sl_p_ptr = self._draft_sl_probs_buf.ctypes.data_as(ctypes.POINTER(ctypes.c_float)) if need_shortlist else None
        rc = int(
            self._lib.fv51_spec_draft(
                self._ctx, int(anchor_token), int(k), ctypes.c_float(temperature), ctypes.c_float(top_p),
                1 if use_full_vocab else 0, ur_ptr,
                self._draft_ids_buf.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
                self._draft_confs_buf.ctypes.data_as(ctypes.POINTER(ctypes.c_float)),
                sl_ids_ptr, sl_p_ptr, None,
            )
        )
        if rc != 0:
            self._native_fail(f"spec_draft failed (pos={self.get_pos()}, k={k})")
        out = {
            "draft_ids": [int(self._draft_ids_buf[i]) for i in range(k)],
            "confs": [float(self._draft_confs_buf[i]) for i in range(k)],
            "draft_ms": self.last_draft_ms(),
        }
        if need_shortlist:
            out["sl_ids"] = self._draft_sl_ids_buf[:k].copy()
            out["sl_probs"] = self._draft_sl_probs_buf[:k].copy()
        return out

    def has_1cb_draft(self) -> bool:
        return bool(self._ctx and hasattr(self._lib, "fv51_eagle3_draft_tree"))

    def has_mpp(self) -> bool:
        """True when the loaded metallib has the Metal 4 tensor-op kernels (verify of 9..16 drafted tokens)."""
        if not (self._ctx and hasattr(self._lib, "fv51_has_mpp")):
            return True
        v = getattr(self, "_has_mpp_cached", None)
        if v is None:
            self._lib.fv51_has_mpp.argtypes = [ctypes.c_void_p]
            self._lib.fv51_has_mpp.restype = ctypes.c_int
            v = bool(self._lib.fv51_has_mpp(self._ctx))
            self._has_mpp_cached = v
        return v

    def has_1cb_draft_16(self) -> bool:
        return bool(self._ctx and hasattr(self._lib, "fv51_eagle3_draft_tree16") and self.has_mpp())

    def draft_tree(
        self,
        anchor_token: int,
        max_depth: int,
        k_cap: int,
        allow_branch: bool,
        temperature: float,
        top_p: float,
        need_shortlist: bool,
        t_ver_ms_8,
        cal_a_8,
        cal_b_8,
        step1_cost_ms: float,
        step2_cost_ms: float,
        min_steady_gain: float = 1.025,
        min_steady_k1: float = 1.04,
        rng: Optional[np.random.Generator] = None,
    ) -> dict:
        use16 = self.has_1cb_draft_16() and len(t_ver_ms_8) >= 16
        if use16:
            cb_tver = self._e3_cb16_tver
            cb_cala = self._e3_cb16_cala
            cb_calb = self._e3_cb16_calb
            cb_ur = self._e3_cb16_ur64
            cb_ub = self._e3_cb16_ub32
            cb_toks = self._e3_cb16_toks
            cb_par = self._e3_cb16_par
            cb_dep = self._e3_cb16_dep
            cb_t1 = self._e3_cb16_t1
            cb_rc = self._e3_cb16_rc
            cb_sl = self._e3_cb16_sl
            cb_sl_ids = self._e3_cb16_sl_ids
            cb_sl_p = self._e3_cb16_sl_p
            m_cap, sl_cap = 16, 32
            fn = self._lib.fv51_eagle3_draft_tree16
        else:
            cb_tver = self._e3_cb_tver
            cb_cala = self._e3_cb_cala
            cb_calb = self._e3_cb_calb
            cb_ur = self._e3_cb_ur32
            cb_ub = self._e3_cb_ub16
            cb_toks = self._e3_cb_toks
            cb_par = self._e3_cb_par
            cb_dep = self._e3_cb_dep
            cb_t1 = self._e3_cb_t1
            cb_rc = self._e3_cb_rc
            cb_sl = self._e3_cb_sl
            cb_sl_ids = self._e3_cb_sl_ids
            cb_sl_p = self._e3_cb_sl_p
            m_cap, sl_cap = 8, 16
            fn = self._lib.fv51_eagle3_draft_tree

        cb_tver[:] = np.asarray(t_ver_ms_8[:m_cap], dtype=np.float32)
        cb_cala[:] = np.asarray(cal_a_8[:m_cap], dtype=np.float32)
        cb_calb[:] = np.asarray(cal_b_8[:m_cap], dtype=np.float32)
        need_sl = bool(need_shortlist or temperature > 1e-5)
        if temperature > 1e-5:
            if rng is not None:
                cb_ur[:] = rng.random(len(cb_ur), dtype=np.float32)
                cb_ub[:] = rng.random(len(cb_ub), dtype=np.float32)
            else:
                cb_ur[:] = np.random.random(len(cb_ur)).astype(np.float32)
                cb_ub[:] = np.random.random(len(cb_ub)).astype(np.float32)
            ur_ptr = cb_ur.ctypes.data_as(ctypes.POINTER(ctypes.c_float))
            ub_ptr = cb_ub.ctypes.data_as(ctypes.POINTER(ctypes.c_float))
        else:
            ur_ptr = None
            ub_ptr = None

        out_m = ctypes.c_uint32(0)
        out_steps = ctypes.c_uint32(1)
        out_s0_conf = ctypes.c_float(0.0)
        out_exp_tps = ctypes.c_float(0.0)
        sl_ids_ptr = cb_sl_ids.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)) if need_sl else None
        sl_p_ptr = cb_sl_p.ctypes.data_as(ctypes.POINTER(ctypes.c_float)) if need_sl else None

        rc = int(
            fn(
                self._ctx,
                ctypes.c_uint32(int(anchor_token)),
                ctypes.c_uint32(min(max(1, int(max_depth)), m_cap - 1)),
                ctypes.c_uint32(min(max(1, int(k_cap)), m_cap - 1)),
                1 if allow_branch else 0,
                ctypes.c_float(float(temperature)),
                ctypes.c_float(float(top_p)),
                1 if need_sl else 0,
                cb_tver.ctypes.data_as(ctypes.POINTER(ctypes.c_float)),
                cb_cala.ctypes.data_as(ctypes.POINTER(ctypes.c_float)),
                cb_calb.ctypes.data_as(ctypes.POINTER(ctypes.c_float)),
                ctypes.c_float(float(step1_cost_ms)),
                ctypes.c_float(float(step2_cost_ms)),
                ctypes.c_float(float(min_steady_gain)),
                ctypes.c_float(float(min_steady_k1)),
                ur_ptr,
                ub_ptr,
                ctypes.byref(out_m),
                ctypes.byref(out_steps),
                ctypes.byref(out_s0_conf),
                ctypes.byref(out_exp_tps),
                cb_toks.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
                cb_par.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
                cb_dep.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
                cb_t1.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
                cb_rc.ctypes.data_as(ctypes.POINTER(ctypes.c_float)),
                cb_sl.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
                sl_ids_ptr,
                sl_p_ptr,
            )
        )
        if rc != 0:
            self._native_fail(f"draft_tree failed (pos={self.get_pos()}, rc={rc})")

        draft_ms = self.last_draft_ms()
        n_steps = max(1, int(out_steps.value))
        m_tree = int(out_m.value)
        if m_tree <= 1:
            return {
                "tree_toks": [],
                "tree_parents": [],
                "node_q_maps": [],
                "node_raw_confs": [],
                "node_top1_child": [],
                "node_depths": [],
                "draft_ms": draft_ms,
                "step0_ms": draft_ms / float(n_steps),
                "step0_conf": float(out_s0_conf.value),
                "expected_tps": float(out_exp_tps.value),
                "n_draft_steps": n_steps,
            }

        node_q_maps: list[Optional[dict[int, float]]] = []
        if need_sl:
            for i in range(m_tree):
                slot = int(cb_sl[i])
                if 0 <= slot < sl_cap:
                    row_p = cb_sl_p[slot]
                    nz = np.flatnonzero(row_p > 0.0)
                    row_i = cb_sl_ids[slot]
                    node_q_maps.append({int(row_i[j]): float(row_p[j]) for j in nz})
                else:
                    node_q_maps.append(None)
        else:
            node_q_maps = [None] * m_tree

        return {
            "tree_toks": [int(cb_toks[i]) for i in range(m_tree)],
            "tree_parents": [int(cb_par[i]) for i in range(m_tree)],
            "node_q_maps": node_q_maps,
            "node_raw_confs": [float(cb_rc[i]) if float(cb_rc[i]) >= 0.0 else None for i in range(m_tree)],
            "node_top1_child": [int(cb_t1[i]) for i in range(m_tree)],
            "node_depths": [int(cb_dep[i]) for i in range(m_tree)],
            "draft_ms": draft_ms,
            "step0_ms": draft_ms / float(n_steps),
            "step0_conf": float(out_s0_conf.value),
            "expected_tps": float(out_exp_tps.value),
            "n_draft_steps": n_steps,
        }

    def load_kvbridge(self, fkvb_path: Path) -> None:
        if not hasattr(self._lib, "fv51_load_kvbridge"):
            raise RuntimeError("Native runtime does not support .fkvb KVBridge turbo")
        rc = int(self._lib.fv51_load_kvbridge(self._ctx, str(fkvb_path).encode("utf-8")))
        if rc != 0:
            raise RuntimeError(f"KV bridge load failed (rc={rc}) for {fkvb_path}")

    def unload_kvbridge(self) -> None:
        if self._ctx and hasattr(self._lib, "fv51_unload_kvbridge"):
            self._lib.fv51_unload_kvbridge(self._ctx)

    def has_kvbridge(self) -> bool:
        return bool(self._ctx and hasattr(self._lib, "fv51_has_kvbridge") and self._lib.fv51_has_kvbridge(self._ctx))

    def set_turbo_mode(self, enabled: bool, exit_thresh: float = 0.5) -> bool:
        if not self._ctx or not hasattr(self._lib, "fv51_set_turbo_mode"):
            return False
        rc = int(self._lib.fv51_set_turbo_mode(self._ctx, 1 if enabled else 0, ctypes.c_float(float(exit_thresh))))
        return rc == 0

    def turbo_stats(self) -> tuple[int, int]:
        if not self._ctx or not hasattr(self._lib, "fv51_turbo_stats"):
            return 0, 0
        ex = ctypes.c_uint64(0)
        tot = ctypes.c_uint64(0)
        self._lib.fv51_turbo_stats(self._ctx, ctypes.byref(ex), ctypes.byref(tot))
        return int(ex.value), int(tot.value)

    def close(self):
        if self._ctx:
            self._lib.fv51_destroy(self._ctx)
            self._ctx = None

    def __del__(self):
        self.close()
