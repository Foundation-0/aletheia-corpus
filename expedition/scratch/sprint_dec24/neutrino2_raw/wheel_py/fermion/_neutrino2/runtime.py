"""Self-contained Neutrino-2 tokenizer, sampler, and local runtime."""
from __future__ import annotations

import array
import hashlib
import json
import os
import re
import threading
import time
import uuid
from pathlib import Path
from typing import Optional

import jinja2
import numpy as np
from tokenizers import Tokenizer

from .brand import BRAND_NAME, MODEL_ID, PREFIX_CACHE_DIR, TOKENIZER_DIR
from .engine import ColliderNativeEngine, GpuStallError
from .profiles import SPEC_AUTO_DISABLE_MAX_SEQ, resolve_spec_path
from .scheduler import (
    AdaSparkConfig,
    AdaSparkScheduler,
    SuffixAutomatonDrafter,
    sample_logits_with_certainty,
    sample_without_replacement_from_shortlist,
    verify_greedy_lossless,
    verify_probabilistic_lossless,
    verify_tree_greedy_lossless,
    verify_tree_probabilistic_lossless,
)


_EFFORT_NUMERIC = {
    "none": 0.0,
    "minimal": 0.1,
    "low": 0.2,
    "medium": 0.45,
    "high": 0.8,
    "xhigh": 0.95,
    "max": 0.95,
}


def _effort_to_float(reasoning_effort: Optional[object]) -> float:
    if reasoning_effort is None:
        return 0.45  # default "medium"
    if isinstance(reasoning_effort, (int, float)):
        return float(reasoning_effort)
    key = str(reasoning_effort).strip().lower()
    if key in _EFFORT_NUMERIC:
        return _EFFORT_NUMERIC[key]
    try:
        return float(key)
    except ValueError:
        return 0.45


def default_thinking_budget(
    max_tokens: int,
    reasoning_effort: Optional[object] = None,
    enable_thinking: Optional[bool] = None,
) -> int:
    """Compute effort-scaled thinking_budget so reasoning never starves the visible answer."""
    if enable_thinking is False:
        return 0
    eff = _effort_to_float(reasoning_effort)
    if eff <= 0.0:
        return 0
    mt = max(0, int(max_tokens))
    if mt < 768:
        return max(0, mt // 2)
    if eff <= 0.25:
        return min(2048, max(512, mt - 1024))
    if eff <= 0.6:
        return min(4096, max(1024, mt - 2048))
    if eff >= 0.9:
        return max(2048, mt - 2048)
    return min(12288, max(2048, mt - 2048))


def detect_thinking_loop(think_ids: list[int], think_text_tail: str = "") -> bool:
    """Circuit breaker for runaway thinking loops (8-gram >=4x in last 128 tokens or 32+ char >=4x consecutive)."""
    if len(think_ids) >= 32:
        win = think_ids[-128:]
        counts: dict[tuple[int, ...], int] = {}
        for i in range(len(win) - 7):
            ng = tuple(win[i : i + 8])
            c = counts.get(ng, 0) + 1
            if c >= 4:
                return True
            counts[ng] = c
    t = think_text_tail[-512:] if len(think_text_tail) > 512 else think_text_tail
    tl = len(t)
    if tl >= 128:
        max_p = min(128, tl // 4)
        for p in range(32, max_p + 1):
            if t.endswith(t[tl - p :] * 4):
                return True
    return False


_SENT_SPLIT = re.compile(r"(?<=[.!?:])\s+|\n+")


class ThinkingRepeatWatch:
    """Reasoning that goes round in circles: whole passages or sentences of the thinking coming back again and again,
    longer than the window of detect_thinking_loop. Reads the thinking text only (it never changes a token); checked
    every EVERY thinking tokens. Ordinary reasoning, code included, stays well clear of all three rules."""

    EVERY = 48
    KEEP = 24000          # characters of the current thinking that are kept
    MIN_UNIT = 48         # exact repeats: a passage of 48..4000 characters back to back 3 times at the end
    MAX_UNIT = 4000
    SENT_MIN = 40         # recurring sentences: one sentence of 40+ characters 4 times in the thinking
    SENT_TIMES = 4
    NG, NG_WORDS, NG_RATIO = 8, 480, 0.45  # near-repeats: in the last 480 words, under 45% of the 8-word runs are new

    def __init__(self):
        self.parts: list[str] = []
        self.n_chars = 0
        self.n_tok = 0
        self._next = self.EVERY

    def feed(self, text: str) -> None:
        self.n_tok += 1
        if text:
            self.parts.append(text)
            self.n_chars += len(text)
            if self.n_chars > 2 * self.KEEP:
                s = "".join(self.parts)[-self.KEEP:]
                self.parts, self.n_chars = [s], len(s)

    def looping(self) -> bool:
        if self.n_tok < self._next:
            return False
        self._next = self.n_tok + self.EVERY
        t = "".join(self.parts)[-self.KEEP:]
        self.parts, self.n_chars = [t], len(t)
        return self.check(t)

    @classmethod
    def check(cls, t: str) -> bool:
        tl = len(t)
        # 1) exact: the end of the thinking is one passage repeated back to back (candidate periods come from the
        #    earlier places where the last MIN_UNIT characters occur)
        if tl >= 3 * cls.MIN_UNIT:
            key = t[-cls.MIN_UNIT:]
            pos = tl - cls.MIN_UNIT
            seen = 0
            while seen < 64:
                pos = t.rfind(key, max(0, tl - 3 * cls.MAX_UNIT), pos + cls.MIN_UNIT - 1)
                if pos < 0:
                    break
                seen += 1
                p = tl - cls.MIN_UNIT - pos
                if p < cls.MIN_UNIT:
                    continue
                if 3 * p > tl or p > cls.MAX_UNIT:
                    break
                if t[tl - 2 * p:tl - p] == t[tl - p:] and t[tl - 3 * p:tl - 2 * p] == t[tl - p:] and t[tl - p:].strip():
                    return True
        # 2) the same sentence again and again
        counts: dict[str, int] = {}
        for s in _SENT_SPLIT.split(t):
            s = " ".join(s.split()).lower()
            if len(s) >= cls.SENT_MIN:
                c = counts.get(s, 0) + 1
                if c >= cls.SENT_TIMES:
                    return True
                counts[s] = c
        # 3) near-repeats: passages that come back with small changes
        w = t[-12 * cls.NG_WORDS:].split()[-cls.NG_WORDS:]
        if len(w) >= cls.NG_WORDS:
            grams = {tuple(w[i:i + cls.NG]) for i in range(len(w) - cls.NG + 1)}
            if len(grams) < cls.NG_RATIO * (len(w) - cls.NG + 1):
                return True
        return False


from .platform_check import IS_APPLE_SILICON as IS_APPLE_SILICON_RT


class ServerBusy(RuntimeError):
    """Another request held the engine for longer than FERMION_REQUEST_WAIT_S."""


class GpuMemoryError(RuntimeError):
    """The GPU ran out of memory for this request; the server stays up and answers with an error."""


def _set_attention_budget(scale: float = 1.0) -> None:
    """Bound the long-prompt attention chunks by the GPU memory that is free right now.

    Each attention score costs about 24 bytes of temporaries (fp32 scores, bias, softmax, masks); the engine
    reads N2_ATTN_ELEMS before every chunked attention call.
    """
    if os.environ.get("N2_ATTN_ELEMS_FIXED"):
        return
    try:
        import torch

        free_b, _tot = torch.cuda.mem_get_info()
        free_b += max(0, torch.cuda.memory_reserved() - torch.cuda.memory_allocated())
        elems = int(free_b * 0.45 * scale / 24)
        os.environ["N2_ATTN_ELEMS"] = str(max(1_000_000, min(160_000_000, elems)))
    except Exception:
        pass


def _free_gpu_for_retry(engine) -> None:
    try:
        pc = getattr(getattr(engine, "model", None), "prefix_cache", None)
        if pc is not None:
            for k in list(getattr(pc, "_entries", {}).keys()):
                pc._entries.pop(k, None)
            pc.cur_bytes = 0
    except Exception:
        pass
    _free_cuda_memory()


def _is_cuda_oom(exc: BaseException) -> bool:
    name = type(exc).__name__
    msg = str(exc).lower()
    # cuBLAS reports a failed workspace allocation as CUBLAS_STATUS_ALLOC_FAILED
    return name == "OutOfMemoryError" or "out of memory" in msg or "alloc_failed" in msg


def _free_cuda_memory() -> None:
    try:
        import gc

        import torch

        gc.collect()
        torch.cuda.empty_cache()
    except Exception:
        pass


class NeutrinoTokenizer:
    def __init__(self, tok_dir: Path = TOKENIZER_DIR):
        tok_dir = Path(tok_dir)
        self.tok = Tokenizer.from_file(str(tok_dir / "tokenizer.json"))
        tmpl_src = (tok_dir / "chat_template.jinja").read_text(encoding="utf-8")
        tmpl_src = re.sub(r"\{%-?\s*(?:end)?generation\s*-?%\}", "", tmpl_src)
        self.env = jinja2.Environment(trim_blocks=True, lstrip_blocks=True)
        self.env.globals["raise_exception"] = self._raise_exc
        self.env.filters["tojson"] = lambda v, **kw: json.dumps(
            v,
            ensure_ascii=False,
            sort_keys=bool(kw.get("sort_keys", False)),
            separators=kw.get("separators", None),
        )
        self.tmpl = self.env.from_string(tmpl_src)
        self._tool_tmpl = self.env.from_string(
            '{%- if tools -%}'
            '{%- set tool_state = namespace(specs=[]) -%}'
            '{%- for tool in tools -%}'
            '{%- set fn = tool.function if tool.function is defined else tool -%}'
            '{%- set spec = {"description": (fn.description if fn.description is defined and fn.description else ""), '
            '"name": fn.name, "parameters": (fn.parameters if fn.parameters is defined and fn.parameters else {}), '
            '"type": (tool.type if tool.type is defined and tool.type else "function")} -%}'
            '{%- set tool_state.specs = tool_state.specs + [spec] -%}'
            '{%- endfor -%}'
            '{{- "<|message_system|>tool_declare<|content_xml|>" -}}'
            '{{- tool_state.specs | tojson(sort_keys=true, separators=(",", ":")) -}}'
            '{{- "<|end_message|>" -}}'
            '{%- endif -%}'
        )
        self.eos_ids = {200006, 200011}  # <|end_turn|>, <|content_model_end_sampling|>
        cfg_p = tok_dir / "config.json"
        if cfg_p.exists():
            c = json.loads(cfg_p.read_text(encoding="utf-8"))
            if c.get("eos_token_id") is not None:
                self.eos_ids.add(int(c["eos_token_id"]))

    @staticmethod
    def _raise_exc(msg):
        raise ValueError(msg)

    DEFAULT_IDENTITY_LINE = "You are Neutrino-2, a model by Fermion Research."
    HERMES_DEFAULT_ID_PREFIX = "You are Hermes Agent, an intelligent AI assistant created by Nous Research."

    @classmethod
    def _normalize_messages(cls, messages: list[dict]) -> list[dict]:
        norm = []
        injected_sys_id = False
        for m in messages:
            d = dict(m)
            if d.get("role") == "developer":
                d["role"] = "system"
            if d.get("role") == "system" and not injected_sys_id and isinstance(d.get("content"), str):
                c = d["content"]
                cl = c.lower()
                if "neutrino-2" not in cl and "fermion research" not in cl:
                    cs = c.lstrip()
                    if cs.startswith(cls.HERMES_DEFAULT_ID_PREFIX):
                        rest = cs[len(cls.HERMES_DEFAULT_ID_PREFIX):]
                        d["content"] = cls.DEFAULT_IDENTITY_LINE + rest
                    elif cs and not re.match(r"^you\s+are\b", cs, re.I):
                        d["content"] = cls.DEFAULT_IDENTITY_LINE + "\n\n" + c
                injected_sys_id = True
            if d.get("role") == "assistant" and d.get("tool_calls"):
                new_tcs = []
                for tc in d["tool_calls"]:
                    tcd = dict(tc)
                    fn = dict(tcd.get("function") or {})
                    a = fn.get("arguments", {})
                    if isinstance(a, str):
                        try:
                            a = json.loads(a) if a.strip() else {}
                        except Exception:
                            a = {"raw": a}
                    if not isinstance(a, dict):
                        a = {"value": a}
                    fn["arguments"] = a
                    tcd["function"] = fn
                    new_tcs.append(tcd)
                d["tool_calls"] = new_tcs
            if d.get("content") is None:
                d["content"] = ""
            norm.append(d)
        return norm

    def encode_messages_with_prefix(
        self,
        messages: list[dict],
        reasoning_effort: str = "medium",
        tools: Optional[list[dict]] = None,
        enable_thinking: Optional[bool] = None,
    ) -> tuple[list[int], int]:
        eff = reasoning_effort
        if enable_thinking is False:
            eff = "none"
        elif isinstance(eff, str) and eff not in ("none", "minimal", "low", "medium", "high", "xhigh", "max"):
            eff = "medium"
        norm_msgs = self._normalize_messages(messages)
        render_kw = dict(
            messages=norm_msgs,
            add_generation_prompt=True,
            reasoning_effort=eff,
            tools=tools or None,
        )
        if enable_thinking is not None:
            render_kw["enable_thinking"] = bool(enable_thinking)
        rendered = self.tmpl.render(**render_kw)
        ids = list(self.tok.encode(rendered, add_special_tokens=False).ids)
        if tools and len(ids) >= 2 and ids[-1] == 200004 and ids[-2] == 200001:
            # Thinking off with tools: end the prompt at the model's turn opener instead of forcing a text
            # answer, so the model can still choose to call a tool.
            ids = ids[:-1]

        sys_prefix_len = 0
        has_sys = bool(norm_msgs and norm_msgs[0].get("role") == "system")
        if tools or has_sys:
            if tools:
                tool_rendered = self._tool_tmpl.render(tools=tools)
                if tool_rendered:
                    t_ids = list(self.tok.encode(tool_rendered, add_special_tokens=False).ids)
                    if 0 < len(t_ids) < len(ids) and ids[: len(t_ids)] == t_ids:
                        sys_prefix_len = len(t_ids)
            # Extend static prefix to include invariant system prompt up to session-dynamic metadata.
            # Without tools, a long system prompt alone is still a reusable prefix (chat clients).
            if (sys_prefix_len > 0 or not tools) and has_sys:
                    sc = norm_msgs[0].get("content")
                    if isinstance(sc, str) and len(sc) >= 64:
                        dyn_markers = (
                            "\nHost:",
                            "\nCurrent working directory:",
                            "\nConversation started:",
                            "\nSession ID:",
                            "\n# Memory",
                        )
                        cut_pos = len(sc)
                        for mk in dyn_markers:
                            idx = sc.find(mk)
                            if idx != -1 and idx < cut_pos:
                                cut_pos = idx
                        static_sys = sc[:cut_pos]
                        if static_sys:
                            # Render through the exact chat template so every control token matches byte-for-byte
                            cand_msgs = [{"role": "system", "content": static_sys}, {"role": "user", "content": "\x00"}]
                            cand_rendered = self.tmpl.render(
                                messages=cand_msgs,
                                add_generation_prompt=False,
                                reasoning_effort=eff,
                                tools=tools or None,
                            )
                            cand_ids = list(self.tok.encode(cand_rendered, add_special_tokens=False).ids)
                            # Exact longest common prefix guarantees zero BPE boundary mismatch
                            lim = min(len(cand_ids), len(ids) - 1)
                            lcp = 0
                            while lcp < lim and ids[lcp] == cand_ids[lcp]:
                                lcp += 1
                            if lcp > sys_prefix_len:
                                if tools:
                                    sys_prefix_len = lcp
                                else:
                                    # System-prompt-only prefix: cache it from the 2nd conversation that reuses it,
                                    # so per-request dynamic system prompts never pay a snapshot/disk write.
                                    key = hashlib.sha256(array.array("I", ids[:lcp]).tobytes()).digest()[:16]
                                    seen = self.__dict__.setdefault("_seen_sys_prefixes", {})
                                    if key in seen:
                                        sys_prefix_len = lcp
                                    else:
                                        seen[key] = True
                                        if len(seen) > 256:
                                            seen.pop(next(iter(seen)))
        return ids, sys_prefix_len

    def encode_messages(
        self,
        messages: list[dict],
        reasoning_effort: str = "medium",
        tools: Optional[list[dict]] = None,
    ) -> list[int]:
        ids, _ = self.encode_messages_with_prefix(messages, reasoning_effort=reasoning_effort, tools=tools)
        return ids

    def decode(self, ids: list[int], skip_special: bool = False) -> str:
        return self.tok.decode(ids, skip_special_tokens=skip_special)


class LogitsShortlist:
    """The part of a logits row that sample_logits reads at temperature t: the row's max and, in ascending index
    order, the indices and float32 values of every logit >= float32(max - 18 * t) (computed on the GPU)."""
    __slots__ = ("idx", "val", "mx", "t")

    def __init__(self, idx: np.ndarray, val: np.ndarray, mx: float, t: float):
        self.idx, self.val, self.mx, self.t = idx, val, mx, t


class Presampled:
    """The next token, already sampled with this conversation's sampler (same function, RandomState and order) by the
    NVIDIA multi-conversation scheduler; sample_logits returns it without drawing again."""
    __slots__ = ("tok", "t", "top_p")

    def __init__(self, tok: int, t: float, top_p: float):
        self.tok, self.t, self.top_p = int(tok), float(t), float(top_p)


def sample_logits(logits_np, temperature: float = 0.0, top_p: float = 0.95, rs=None) -> int:
    """Exact threshold-filtered top-p sampler (~0.09 ms/tok on 200,058 vocab). `rs`: a RandomState (default the global one).
    `logits_np` may be a LogitsShortlist made for this temperature (same result, same random draws)."""
    if isinstance(logits_np, Presampled):
        if float(temperature) != logits_np.t or float(top_p) != logits_np.top_p:
            raise ValueError("token sampled with other settings")
        return logits_np.tok
    if rs is None:
        rs = np.random
    if isinstance(logits_np, LogitsShortlist):
        sl = logits_np
        if temperature <= 1e-5 or float(temperature) != sl.t:
            raise ValueError("shortlist made for another temperature")
        t = float(temperature)
        mx = sl.mx
        cand = sl.idx
        if cand.size == 1:
            return int(cand[0])
        x = (sl.val.astype(np.float64) - mx) / t
    else:
        if temperature <= 1e-5:
            return int(np.argmax(logits_np))
        t = float(temperature)
        mx = float(np.max(logits_np))
        cand = np.flatnonzero(logits_np >= (mx - 18.0 * t))
        if cand.size == 1:
            return int(cand[0])
        x = (logits_np[cand].astype(np.float64) - mx) / t
    probs = np.exp(x)
    probs /= np.sum(probs)
    if top_p < 1.0 and cand.size > 1:
        order = np.argsort(-probs)
        sp = probs[order]
        cut = int(np.searchsorted(np.cumsum(sp), top_p)) + 1
        keep_ord = order[: max(1, cut)]
        kp = probs[keep_ord]
        kp /= kp.sum()
        return int(cand[rs.choice(keep_ord, p=kp)])
    return int(rs.choice(cand, p=probs))


def assistant_msg_for_history(raw: str) -> dict:
    """Parse model output into OpenAI-compatible assistant message (reasoning + content + tool_calls)."""
    thinking_parts = []
    answer_parts = []
    tool_calls = []

    for seg in raw.split("<|message_model|>"):
        if not seg:
            continue
        clean_seg = seg
        for tok in ("<|end_message|>", "<|content_model_end_sampling|>", "<|end_turn|>"):
            clean_seg = clean_seg.replace(tok, "")
        if "<|content_invoke_tool_json|>" in clean_seg:
            hdr_name, payload = clean_seg.split("<|content_invoke_tool_json|>", 1)
            payload = payload.strip()
            try:
                obj = json.loads(payload)
                fn_name = str(obj.get("name") or hdr_name.strip())
                if "args" in obj:
                    fn_args = obj["args"]
                elif "arguments" in obj:
                    fn_args = obj["arguments"]
                else:
                    fn_args = {k: v for k, v in obj.items() if k != "name"}
                if not isinstance(fn_args, str):
                    fn_args = json.dumps(fn_args, ensure_ascii=False)
                tool_calls.append({
                    "id": f"call_{uuid.uuid4().hex[:12]}",
                    "type": "function",
                    "function": {"name": fn_name, "arguments": fn_args},
                })
            except Exception:
                answer_parts.append(payload)
        elif "<|content_thinking|>" in clean_seg:
            after_th = clean_seg.split("<|content_thinking|>", 1)[1]
            if "<|content_text|>" in after_th:
                th_p, tx_p = after_th.split("<|content_text|>", 1)
                thinking_parts.append(th_p)
                answer_parts.append(tx_p)
            else:
                thinking_parts.append(after_th)
        elif "<|content_text|>" in clean_seg:
            answer_parts.append(clean_seg.split("<|content_text|>", 1)[1])
        else:
            answer_parts.append(clean_seg)

    thinking = "".join(thinking_parts)
    answer = "".join(answer_parts)
    msg: dict = {"role": "assistant", "content": answer if (answer or not tool_calls) else None}
    if thinking:
        msg["reasoning_content"] = thinking
    if tool_calls:
        msg["tool_calls"] = tool_calls
    return msg


class ColliderRuntime:
    """Thread-safe local Neutrino-2 runtime (Apple silicon or NVIDIA GPU)."""

    def __init__(
        self,
        model_path: Path,
        tok_dir: Path = TOKENIZER_DIR,
        max_seq: int = 32768,
        spec_path: Optional[Path] = None,
        enable_spec: bool = True,
        force_spec: bool = False,
        spec_mode: str = "tree",
        kv_mode: str = "k4v2",
        kv_blk_skip: bool = False,
        adapter_path: Optional[Path] = None,
        quiet: bool = False,
    ):
        self.tok = NeutrinoTokenizer(tok_dir)
        self.max_seq = int(max_seq)
        self.kv_mode = str(kv_mode)
        self.kv_blk_skip = bool(kv_blk_skip)
        self.spec_enabled = False
        self.spec_auto_disabled = False
        self.spec_path: Optional[Path] = None
        self.spec_mode = spec_mode if spec_mode in ("auto", "tree", "chain") else "tree"
        self.adapter_path: Optional[Path] = None
        self.adapter_info: Optional[dict] = None
        self._adapter_sig: str = ""

        effective_enable_spec = bool(enable_spec)
        if (
            effective_enable_spec
            and spec_path is not None
            and Path(spec_path).exists()
            and self.max_seq > SPEC_AUTO_DISABLE_MAX_SEQ
            and IS_APPLE_SILICON_RT
            and not force_spec
        ):
            effective_enable_spec = False
            self.spec_auto_disabled = True
            if not quiet:
                print(
                    f"[{BRAND_NAME}] Auto-disabling speculative decoding above {SPEC_AUTO_DISABLE_MAX_SEQ} tok ctx "
                    f"(max_seq={self.max_seq}); pass --force-spec to override.",
                    flush=True,
                )

        load_sp = spec_path if (effective_enable_spec and spec_path is not None and Path(spec_path).exists()) else None
        from .platform_check import IS_APPLE_SILICON
        if not IS_APPLE_SILICON:
            from .platform_check import gpu_memory_preflight
            gpu_memory_preflight(self.max_seq)
            from ._gpu.backend import GpuNativeEngine
            # The NVIDIA engine drafts and verifies inside step_token (output unchanged) and switches the draft
            # head off by itself when it does not pay; the runtime's own speculative loop stays off.
            effective_enable_spec = False
            load_sp = spec_path if (enable_spec and spec_path is not None and Path(spec_path).exists()) else None
            _engine_cls = GpuNativeEngine
        else:
            _engine_cls = ColliderNativeEngine
        try:
            self.engine = _engine_cls(
                model_path,
                max_seq=self.max_seq,
                spec_path=load_sp,
                kv_mode=self.kv_mode,
                kv_blk_skip=self.kv_blk_skip,
                quiet=quiet,
            )
        except Exception as exc:
            if not IS_APPLE_SILICON and (_is_cuda_oom(exc) or "n2_set_layer" in str(exc) or isinstance(exc, AssertionError)):
                from .platform_check import gpu_busy_message
                _free_cuda_memory()
                raise SystemExit(gpu_busy_message()) from None
            if IS_APPLE_SILICON and not os.environ.get("FERMION_DEBUG_ENGINE"):
                from .platform_check import macos_version_problem
                problem = macos_version_problem()
                raise SystemExit(problem or (
                    f"[{BRAND_NAME}] The Neutrino-2 Metal engine did not start ({type(exc).__name__}: {exc}; the line above "
                    f"from the native library says why). `fermion doctor` checks this Mac.")) from None
            raise
        self.kv_mode = self.engine.kv_mode
        self.kv_blk_skip = self.engine.kv_blk_skip
        self.watch = None
        if IS_APPLE_SILICON and float(os.environ.get("FERMION_NATIVE_TIMEOUT_S", "120") or 120) > 0:
            # a native call that never returns must not hang the server silently (see watchdog.py)
            from .watchdog import NativeWatch, WatchedEngine
            try:
                kv_lbl = str(self.engine.kv_label())
            except Exception:
                kv_lbl = str(self.kv_mode)
            self.watch = NativeWatch(kv_lbl)
            self.engine = WatchedEngine(self.engine, self.watch)
        # the NVIDIA engine may hold a shorter context than asked when GPU memory is small
        self.max_seq = min(self.max_seq, int(getattr(self.engine, "max_seq", self.max_seq)))
        if load_sp is not None and self.engine.has_spec():
            self.spec_enabled = True
            self.spec_path = Path(load_sp)
        elif spec_path is not None and Path(spec_path).exists():
            self.spec_path = Path(spec_path)

        if adapter_path is not None:
            ap = Path(adapter_path).expanduser().resolve()
            try:
                info = self.engine.load_adapter(ap)
            except RuntimeError as exc:
                if not IS_APPLE_SILICON:
                    raise SystemExit(f"[{BRAND_NAME}] {exc}.") from None
                raise
            info["mb"] = round(float(info.get("nbytes", 0)) / (1024.0 * 1024.0), 2)
            self.adapter_path = ap
            self.adapter_info = info
            self._adapter_sig = self._compute_adapter_sig(ap)
            if not quiet:
                print(
                    f"[{BRAND_NAME}] Loaded .fadapt LoRA: {info.get('name', ap.name)} "
                    f"(r={info.get('rank')}, alpha={info.get('alpha')}, {info['mb']:.2f} MB, "
                    f"{info.get('n_pairs', 0)} pairs, {info.get('dtype', 'float16')})",
                    flush=True,
                )

        self._lock = threading.Lock()
        _mm = self.tok.tok.token_to_id("<|message_model|>")
        _ct = self.tok.tok.token_to_id("<|content_text|>")
        self._gen_opener: list[int] = [int(_mm), int(_ct)] if (_mm is not None and _ct is not None) else []
        self._cached_ids: list[int] = []
        self._snap_sys_ids: list[int] = []   # Native slot 0: full_global=True (immune to reset/stray calls!)
        self._snap_turn_ids: list[int] = []  # Native slot 1: full_global=False (~97 MB fast same-epoch turn rewind!)
        # Per-conversation snapshots (native slots 2..3, full_global): when several clients share one server
        # (Collider plus a Studio tab, say), each conversation keeps its own cache instead of evicting the other.
        self._conv_slots: tuple[int, ...] = tuple(
            int(x) for x in os.environ.get("FERMION_CONV_CACHE_SLOTS", "2,3").split(",") if x.strip().isdigit()
        )
        self._conv_snaps: dict[int, dict] = {}   # slot -> {"ids": [...], "used": float}
        self._conv_cur_slot: Optional[int] = None  # conversation slot the live cache belongs to
        self._conv_max_tokens = int(os.environ.get("FERMION_CONV_CACHE_MAX_TOKENS", "49152"))
        self.suffix_drafter = SuffixAutomatonDrafter(max_ngram=8, min_ngram=2)
        scfg = AdaSparkConfig()
        if self.engine.has_spec() and self.engine.spec_kind() == 2:
            scfg.prior_t_draft_ms = 1.55
            scfg.min_steady_gain_k1 = 1.035
        self.scheduler = AdaSparkScheduler(scfg)
        self._rng = np.random.default_rng()
        self._rs = None  # seeded request: its own RandomState (requests served at once never share a seeded stream)
        self.model_name = MODEL_ID
        self.prefix_cache_dir = Path(os.environ.get("COLLIDER_PREFIX_CACHE_DIR", str(PREFIX_CACHE_DIR))).expanduser()
        self.prefix_cache_enabled = (os.environ.get("COLLIDER_NO_PREFIX_CACHE", "").strip().lower() not in ("1", "true", "yes"))
        self._last_disk_cache_file: Optional[str] = None
        if self.prefix_cache_enabled and self.engine.has_disk_snapshots():
            self._preload_disk_prefix_cache(quiet=quiet)

    @staticmethod
    def _compute_adapter_sig(path: Path) -> str:
        try:
            st = path.stat()
            with path.open("rb") as f:
                head = f.read(65536)
            h = hashlib.sha256(head).hexdigest()[:16]
            return f"{path.name}:{st.st_size}:{h}"
        except OSError:
            return path.name

    def _prefix_cache_key(self, prefix_ids: list[int]) -> tuple[str, bytes]:
        mp = self.engine.model_path
        m_name = mp.name
        m_size = mp.stat().st_size if mp.exists() else 0
        sp = self.spec_path if (self.spec_enabled and self.engine.has_spec()) else None
        s_name = sp.name if (sp is not None and sp.exists()) else ""
        s_size = sp.stat().st_size if (sp is not None and sp.exists()) else 0
        h = hashlib.sha256()
        adp_tag = f"|adp:{self._adapter_sig}" if self._adapter_sig else ""
        meta = f"fkvsnap1|{m_name}|{m_size}|{self.kv_mode}|{int(self.kv_blk_skip)}|{self.engine.spec_kind()}|{s_name}|{s_size}|{len(prefix_ids)}{adp_tag}|"
        h.update(meta.encode("utf-8"))
        arr = array.array("I", (int(x) for x in prefix_ids))
        h.update(arr.tobytes())
        dig = h.digest()
        return dig.hex()[:24], dig

    def _prune_disk_prefix_cache(self, max_files: int = 4):
        try:
            if not self.prefix_cache_dir.exists():
                return
            files = sorted(
                self.prefix_cache_dir.glob("*.fkvsnap"),
                key=lambda p: p.stat().st_mtime,
                reverse=True,
            )
            for old in files[max_files:]:
                old.unlink(missing_ok=True)
        except OSError:
            pass

    def _preload_disk_prefix_cache(self, quiet: bool = False):
        if not self.prefix_cache_dir.exists():
            return
        try:
            files = sorted(
                self.prefix_cache_dir.glob("*.fkvsnap"),
                key=lambda p: p.stat().st_mtime,
                reverse=True,
            )
        except OSError:
            return
        for fp in files:
            t0 = time.perf_counter()
            ok, toks = self.engine.snapshot_load_file(0, fp)
            if ok and toks and self.engine.snapshot_pos(0) == len(toks):
                # Recompute expected key hash to guarantee 100% cache key match
                exp_hex, _ = self._prefix_cache_key(toks)
                if fp.stem != exp_hex:
                    self.engine.snapshot_clear(0)
                    continue
                self._snap_sys_ids = toks
                self.suffix_drafter.set_static_prefix(toks)
                self._last_disk_cache_file = fp.name
                dt_ms = (time.perf_counter() - t0) * 1000.0
                mb = fp.stat().st_size / (1024.0 * 1024.0)
                if not quiet:
                    print(
                        f"[{BRAND_NAME}] Preloaded persistent prefix cache: {len(toks)} tok "
                        f"({mb:.1f} MB, {fp.name}) in {dt_ms:.1f} ms",
                        flush=True,
                    )
                return

    def _try_load_disk_prefix_for(self, prefix_ids: list[int]) -> tuple[bool, float]:
        if not self.prefix_cache_enabled or not self.engine.has_disk_snapshots():
            return False, 0.0
        key_hex, key_dig = self._prefix_cache_key(prefix_ids)
        fp = self.prefix_cache_dir / f"{key_hex}.fkvsnap"
        if not fp.exists():
            return False, 0.0
        t0 = time.perf_counter()
        ok, toks = self.engine.snapshot_load_file(0, fp, expected_key_hash=key_dig)
        dt_ms = (time.perf_counter() - t0) * 1000.0
        if ok and toks == prefix_ids and self.engine.snapshot_pos(0) == len(prefix_ids):
            self._snap_sys_ids = toks
            self.suffix_drafter.set_static_prefix(toks)
            self._last_disk_cache_file = fp.name
            try:
                os.utime(fp, None)
            except OSError:
                pass
            return True, dt_ms
        return False, 0.0

    def _sys_slot_should_take(self, prefix_ids: list[int]) -> bool:
        """Slot 0 holds one system/tools prefix. When it already holds another conversation's prefix that was used in
        the last FERMION_SYS_SLOT_HOLD_S (default 600 s), a prefix seen for the first time does not evict it (side
        requests such as title generation would otherwise thrash slot 0 and rewrite the disk cache every turn); the
        second request with the same prefix does."""
        if not self._snap_sys_ids:
            return True
        key = hashlib.sha256(array.array("I", prefix_ids[:4096]).tobytes() + len(prefix_ids).to_bytes(4, "little")).digest()[:12]
        seen = self.__dict__.setdefault("_sys_prefix_seen", {})
        cnt = seen.get(key, 0) + 1
        seen[key] = cnt
        if len(seen) > 256:
            seen.pop(next(iter(seen)))
        hold = float(os.environ.get("FERMION_SYS_SLOT_HOLD_S", "600") or 600)
        recent = (time.monotonic() - float(getattr(self, "_snap_sys_used", 0.0))) < hold
        return cnt >= 2 or not recent

    def _save_disk_prefix_cache(self, prefix_ids: list[int]):
        if not self.prefix_cache_enabled or not self.engine.has_disk_snapshots():
            return
        try:
            self.prefix_cache_dir.mkdir(parents=True, exist_ok=True)
            key_hex, key_dig = self._prefix_cache_key(prefix_ids)
            fp = self.prefix_cache_dir / f"{key_hex}.fkvsnap"
            if fp.exists() and fp.stat().st_size > 0:
                # same key = same tokens and same model/cache settings: the file already holds this snapshot
                try:
                    os.utime(fp, None)
                except OSError:
                    pass
                self._last_disk_cache_file = fp.name
                return
            t0 = time.perf_counter()
            if self.engine.snapshot_save_file(0, fp, key_hash=key_dig, token_ids=prefix_ids):
                self._last_disk_cache_file = fp.name
                dt_ms = (time.perf_counter() - t0) * 1000.0
                mb = fp.stat().st_size / (1024.0 * 1024.0)
                print(
                    f"[{BRAND_NAME}] Saved persistent prefix cache: {len(prefix_ids)} tok "
                    f"({mb:.1f} MB, {fp.name}) in {dt_ms:.1f} ms",
                    flush=True,
                )
                self._prune_disk_prefix_cache(max_files=4)
        except Exception as exc:
            print(f"[{BRAND_NAME}] Warning: failed to persist prefix cache: {exc}", flush=True)

    def active_spec_label(self) -> str:
        if getattr(self.engine, "_draft", None) is not None:
            return "draft-chain"  # NVIDIA engine: the draft head runs inside the engine
        if not self.spec_enabled or not self.engine.has_spec():
            return "off"
        if self.engine.spec_kind() == 2:
            eff = "tree" if self.spec_mode in ("auto", "tree") else "chain"
            return f"draft-{eff}"
        return "dspark"

    def set_spec_mode(self, mode: str) -> str:
        with self._lock:
            m = mode.lower()
            if m in ("auto", "tree", "chain"):
                self.spec_mode = m
            return self.active_spec_label()

    def set_kv_blk_skip(self, enabled: bool) -> bool:
        with self._lock:
            self.kv_blk_skip = self.engine.set_kv_blk_skip(bool(enabled))
            return self.kv_blk_skip

    def nvidia_draft_active(self) -> bool:
        """NVIDIA engine: the draft head runs inside the engine (the runtime's own speculative loop stays off)."""
        return getattr(self.engine, "_draft", None) is not None

    def _generation_lock(self):
        """The engine runs one generation at a time. On Apple silicon a request waits for it at most
        FERMION_REQUEST_WAIT_S (default 600 s), so one stuck request cannot hold every later one forever."""
        import contextlib

        if getattr(self, "watch", None) is None:
            return self._lock
        wait = float(os.environ.get("FERMION_REQUEST_WAIT_S", "600") or 600)
        lock = self._lock

        @contextlib.contextmanager
        def held():
            if not lock.acquire(timeout=wait if wait > 0 else -1):
                stuck = self.watch.check() if self.watch is not None else None
                raise ServerBusy(stuck or f"the engine has been busy with another request for over {wait:.0f} s; try again later")
            try:
                yield
            finally:
                lock.release()

        return held()

    def set_spec_enabled(self, enabled: bool) -> bool:
        with self._lock:
            if hasattr(self.engine, "_draft") and (self.engine._draft is not None or getattr(self.engine, "_draft_off", None) is not None):
                # NVIDIA: park or restore the engine's draft head (output is the same either way)
                if enabled and self.engine._draft is None:
                    self.engine._draft, self.engine._draft_off = self.engine._draft_off, None
                elif not enabled and self.engine._draft is not None:
                    self.engine._draft_off, self.engine._draft = self.engine._draft, None
                return self.engine._draft is not None
            if enabled:
                if not self.engine.has_spec():
                    sp = self.spec_path or resolve_spec_path()
                    if sp is None or not Path(sp).exists():
                        self.spec_enabled = False
                        return False
                    if self.engine.get_pos() > 0 or self._snap_sys_ids:
                        self._reset_cache_unlocked(clear_sys_snap=True)
                    self.engine.load_spec(sp)
                    self.spec_path = Path(sp)
                    if self.engine.spec_kind() == 2:
                        self.scheduler.cfg.prior_t_draft_ms = 1.41
                        self.scheduler.t_draft_ema = 1.41
                        self.scheduler.r_draft_ema = 1.41 / max(self.scheduler.t1_ema, 1.0)
                self.engine.set_spec_enabled(True)
                self.spec_enabled = True
                return True
            if self.engine.has_spec():
                self.engine.set_spec_enabled(False)
            self.spec_enabled = False
            return False

    def reset_cache(self, clear_sys_snap: bool = False):
        with self._lock:
            self._reset_cache_unlocked(clear_sys_snap=clear_sys_snap)

    def _reset_cache_unlocked(self, clear_sys_snap: bool = False):
        self.engine.reset_cache()
        self._cached_ids.clear()
        self._snap_turn_ids.clear()
        self._conv_cur_slot = None
        if clear_sys_snap:
            self._snap_sys_ids.clear()
            self.engine.snapshot_clear(0)
            for sl in list(self._conv_snaps):
                self.engine.snapshot_clear(sl)
            self._conv_snaps.clear()
        self.suffix_drafter.reset(clear_static=clear_sys_snap)
        self.scheduler.reset_turn_calibration()

    def _should_use_full_vocab_draft(self) -> bool:
        window = self._cached_ids[-32:]
        if not window:
            return False
        non_t1 = sum(0 if self.engine.is_tier1_token(t) else 1 for t in window)
        return (non_t1 / float(len(window))) > 0.45

    @staticmethod
    def _shortlist_to_qmap(sl_ids: np.ndarray, sl_probs: np.ndarray) -> dict[int, float]:
        nz = np.flatnonzero(sl_probs > 0.0)
        return {int(sl_ids[j]): float(sl_probs[j]) for j in nz}

    def _draft_neural(
        self,
        anchor_tok: int,
        k_cap: int,
        ctx_len: int,
        temperature: float,
        top_p: float,
        need_logits: bool,
        use_tree: bool,
        is_backoff_probe: bool,
    ) -> dict:
        use_full = self._should_use_full_vocab_draft()
        plain_tps = 1000.0 / self.scheduler.predict_verify_ms(1, ctx_len)
        use_16 = (not use_full) and hasattr(self.engine, "has_1cb_draft_16") and self.engine.has_1cb_draft_16()
        max_k_e3 = 15 if use_16 else 7
        max_depth = min(k_cap, 2 if is_backoff_probe else max_k_e3)
        allow_branch = use_tree and (not is_backoff_probe) and (k_cap >= 3) and (temperature > 1e-5)

        if (not use_full) and hasattr(self.engine, "has_1cb_draft") and self.engine.has_1cb_draft():
            m_slots = 16 if use_16 else 8
            t_ver_ms = [self.scheduler.predict_verify_ms(m, ctx_len) for m in range(1, m_slots + 1)]
            return self.engine.draft_tree(
                anchor_tok,
                max_depth=max_depth,
                k_cap=k_cap,
                allow_branch=allow_branch,
                temperature=temperature,
                top_p=top_p,
                need_shortlist=need_logits,
                t_ver_ms_8=t_ver_ms,
                cal_a_8=self.scheduler.cal_a_neural[:m_slots],
                cal_b_8=self.scheduler.cal_b_neural[:m_slots],
                step1_cost_ms=self.scheduler.draft_step_cost_ms(1),
                step2_cost_ms=self.scheduler.draft_step_cost_ms(2),
                min_steady_gain=self.scheduler.cfg.min_steady_gain,
                min_steady_k1=self.scheduler.cfg.min_steady_gain_k1,
                rng=self._rng,
            )

        r0 = self.engine.draft_begin(
            anchor_tok,
            temperature=temperature,
            top_p=top_p,
            use_full_vocab=use_full,
            top_k_out=4,
            need_shortlist=need_logits,
            rng=self._rng,
        )
        t_spent = float(r0["draft_ms"])
        step0_ms = t_spent
        raw_c0 = float(r0["conf"])
        p0_cal = self.scheduler.calibrate_probs([raw_c0], source="neural")[0]
        root_q_map = self._shortlist_to_qmap(r0["sl_ids"], r0["sl_probs"]) if need_logits else None

        c0_tok = int(r0["sampled_id"])
        pool: list[dict] = [{
            "tok": c0_tok, "par_pool": 0, "depth": 1, "path_prob": p0_cal,
            "is_top1": True, "hid_idx": -1, "anc_mask": 1, "raw_conf": None, "q_map": None,
        }]

        c1_prob = 0.0
        if allow_branch and p0_cal < 0.72:
            if not need_logits:
                c1_tok = int(r0["topk_ids"][1])
                q0, q1 = float(r0["topk_probs"][0]), float(r0["topk_probs"][1])
                est_p1 = min(1.0 - p0_cal, p0_cal * (q1 / max(q0, 1e-4))) * 0.90
            else:
                c1_tok, _ = sample_without_replacement_from_shortlist(
                    r0["sl_ids"], r0["sl_probs"], {c0_tok}, rng=self._rng
                )
                if c1_tok is not None and root_q_map is not None:
                    q0_c0 = root_q_map.get(c0_tok, 0.0)
                    q0_c1 = root_q_map.get(c1_tok, 0.0)
                    est_p1 = min(1.0 - p0_cal, (1.0 - p0_cal) * min(0.85, q0_c1 / max(1.0 - q0_c0, 1e-4) * 1.15))
                else:
                    est_p1 = 0.0
            if c1_tok is not None and c1_tok != c0_tok and est_p1 >= 0.22:
                c1_prob = est_p1
                pool.append({
                    "tok": int(c1_tok), "par_pool": 0, "depth": 1, "path_prob": est_p1,
                    "is_top1": False, "hid_idx": -1, "anc_mask": 1, "raw_conf": None, "q_map": None,
                })

        if p0_cal < 0.45 and (p0_cal + c1_prob) < 0.66:
            return {
                "tree_toks": [], "tree_parents": [], "node_q_maps": [],
                "node_raw_confs": [], "node_top1_child": [], "node_depths": [],
                "draft_ms": t_spent, "step0_ms": step0_ms, "step0_conf": raw_c0,
                "expected_tps": plain_tps, "n_draft_steps": 1,
            }

        for d in range(1, max_depth):
            frontier = [
                (pi, pool[pi - 1])
                for pi in range(1, len(pool) + 1)
                if pool[pi - 1]["depth"] == d and pool[pi - 1]["hid_idx"] < 0
            ]
            if not frontier:
                break
            frontier.sort(key=lambda it: -it[1]["path_prob"])
            if frontier[0][1]["path_prob"] < 0.22:
                break

            chosen_f = [frontier[0]]
            if allow_branch and len(frontier) >= 2 and frontier[1][1]["path_prob"] >= 0.22:
                chosen_f.append(frontier[1])
            W = len(chosen_f)

            _, best_tps_now, _ = self.scheduler.select_best_tree_subset(pool, t_spent, ctx_len, k_cap, source="neural")
            step_est = self.scheduler.draft_step_cost_ms(W)
            hyp = [{"path_prob": nd["path_prob"], "depth": nd["depth"]} for nd in pool]
            for _, fnd in chosen_f:
                hyp.append({"path_prob": fnd["path_prob"] * 0.90, "depth": d + 1})
            t_hyp = t_spent + step_est
            if d + 1 < max_depth and chosen_f[0][1]["path_prob"] >= 0.55:
                hyp.append({"path_prob": chosen_f[0][1]["path_prob"] * 0.80, "depth": d + 2})
                t_hyp += self.scheduler.draft_step_cost_ms(1)
            _, hyp_tps, _ = self.scheduler.select_best_tree_subset(hyp, t_hyp, ctx_len, k_cap, source="neural")
            if hyp_tps <= max(best_tps_now, plain_tps * 1.03) * 1.002:
                break

            toks_w = [fnd["tok"] for _, fnd in chosen_f]
            phids_w = [0 if fnd["par_pool"] == 0 else pool[fnd["par_pool"] - 1]["hid_idx"] for _, fnd in chosen_f]
            pancs_w = [1 if fnd["par_pool"] == 0 else pool[fnd["par_pool"] - 1]["anc_mask"] for _, fnd in chosen_f]
            rd = self.engine.draft_expand(
                d, toks_w, phids_w, pancs_w,
                temperature=temperature, top_p=top_p, use_full_vocab=use_full,
                top_k_out=4, need_shortlist=need_logits, rng=self._rng,
            )
            t_spent += float(rd["draft_ms"])
            for wi, (fpi, fnd) in enumerate(chosen_f):
                nhid = int(rd["new_hid_idx"][wi])
                fnd["hid_idx"] = nhid
                fnd["anc_mask"] = pancs_w[wi] | (1 << nhid)
                rcf = float(rd["confs"][wi])
                fnd["raw_conf"] = rcf
                fqm = self._shortlist_to_qmap(rd["sl_ids"][wi], rd["sl_probs"][wi]) if need_logits else None
                fnd["q_map"] = fqm
                p_edge = self.scheduler.calibrate_probs([0.5] * d + [rcf], source="neural")[d]
                ch0 = int(rd["sampled_ids"][wi])
                pool.append({
                    "tok": ch0, "par_pool": fpi, "depth": d + 1,
                    "path_prob": fnd["path_prob"] * p_edge, "is_top1": True,
                    "hid_idx": -1, "anc_mask": fnd["anc_mask"], "raw_conf": None, "q_map": None,
                })
                if allow_branch and d <= 2 and p_edge < 0.72:
                    if not need_logits:
                        ch1 = int(rd["topk_ids"][wi][1])
                        q0, q1 = float(rd["topk_probs"][wi][0]), float(rd["topk_probs"][wi][1])
                        ep1 = min(1.0 - p_edge, p_edge * (q1 / max(q0, 1e-4))) * 0.90
                    else:
                        ch1, _ = sample_without_replacement_from_shortlist(
                            rd["sl_ids"][wi], rd["sl_probs"][wi], {ch0}, rng=self._rng
                        )
                        if ch1 is not None and fqm is not None:
                            q0_0, q0_1 = fqm.get(ch0, 0.0), fqm.get(ch1, 0.0)
                            ep1 = min(1.0 - p_edge, (1.0 - p_edge) * min(0.85, q0_1 / max(1.0 - q0_0, 1e-4) * 1.15))
                        else:
                            ep1 = 0.0
                    if ch1 is not None and ch1 != ch0 and (fnd["path_prob"] * ep1) >= 0.22:
                        pool.append({
                            "tok": int(ch1), "par_pool": fpi, "depth": d + 1,
                            "path_prob": fnd["path_prob"] * ep1, "is_top1": False,
                            "hid_idx": -1, "anc_mask": fnd["anc_mask"], "raw_conf": None, "q_map": None,
                        })

        chosen_pis, best_tps, _ = self.scheduler.select_best_tree_subset(pool, t_spent, ctx_len, k_cap, source="neural")
        if not chosen_pis:
            return {
                "tree_toks": [], "tree_parents": [], "node_q_maps": [],
                "node_raw_confs": [], "node_top1_child": [], "node_depths": [],
                "draft_ms": t_spent, "step0_ms": step0_ms, "step0_conf": raw_c0,
                "expected_tps": plain_tps,
                "n_draft_steps": max(1, len({pool[pi - 1]["depth"] for pi in range(1, len(pool) + 1)})),
            }

        pool_to_ver = {0: 0}
        for vi, pi in enumerate(chosen_pis, start=1):
            pool_to_ver[pi] = vi
        M = 1 + len(chosen_pis)
        tree_toks = [int(anchor_tok)] + [int(pool[pi - 1]["tok"]) for pi in chosen_pis]
        tree_parents = [-1] + [pool_to_ver[pool[pi - 1]["par_pool"]] for pi in chosen_pis]
        node_q_maps = [root_q_map] + [pool[pi - 1]["q_map"] for pi in chosen_pis]
        node_raw_confs = [raw_c0] + [pool[pi - 1]["raw_conf"] for pi in chosen_pis]
        node_depths = [0] + [int(pool[pi - 1]["depth"]) for pi in chosen_pis]
        node_top1_child = [-1] * M
        for vi, pi in enumerate(chosen_pis, start=1):
            if pool[pi - 1]["is_top1"]:
                pver = tree_parents[vi]
                if node_top1_child[pver] == -1:
                    node_top1_child[pver] = vi

        return {
            "tree_toks": tree_toks, "tree_parents": tree_parents, "node_q_maps": node_q_maps,
            "node_raw_confs": node_raw_confs, "node_top1_child": node_top1_child,
            "node_depths": node_depths, "draft_ms": t_spent, "step0_ms": step0_ms,
            "step0_conf": raw_c0, "expected_tps": best_tps, "n_draft_steps": max(node_depths),
        }

    def _engine_prefill(self, tokens: list, need_logits: bool):
        """Prefill on the engine. On NVIDIA, size the attention chunks to the free GPU memory, and turn an
        out-of-memory into GpuMemoryError after one retry with smaller chunks and an emptied prompt cache."""
        if IS_APPLE_SILICON_RT:
            return self.engine.prefill_tokens(tokens, need_logits=need_logits)
        _set_attention_budget()
        try:
            return self.engine.prefill_tokens(tokens, need_logits=need_logits)
        except Exception as exc:
            if not _is_cuda_oom(exc):
                raise
        _free_gpu_for_retry(self.engine)
        _set_attention_budget(scale=0.25)
        try:
            return self.engine.prefill_tokens(tokens, need_logits=need_logits)
        except Exception as exc:
            if not _is_cuda_oom(exc):
                raise
            _free_cuda_memory()
            n = len(self._cached_ids) + len(tokens)
            self._reset_cache_unlocked(clear_sys_snap=False)
            raise GpuMemoryError(
                f"not enough free GPU memory to read a {n:,}-token prompt on this GPU; "
                "send a shorter prompt, or restart the server with a smaller --ctx to leave more memory free"
            ) from None

    def _save_conv_snapshot(self) -> None:
        """Keep a full snapshot of this conversation's history in its own slot (LRU over the conv slots)."""
        if not self._conv_slots or not self.engine.has_snapshots():
            return
        n = len(self._cached_ids)
        if n < 64 or n > self._conv_max_tokens:
            return
        slot = self._conv_cur_slot
        if slot is None or slot not in self._conv_slots:
            free = [sl for sl in self._conv_slots if sl not in self._conv_snaps]
            slot = free[0] if free else min(self._conv_snaps, key=lambda k: self._conv_snaps[k]["used"])
        if not self._snapshot_fits(slot, n):
            # over the GPU memory budget: drop the least recently used other conversation, then try once more
            others = [sl for sl in self._conv_snaps if sl != slot]
            if others:
                victim = min(others, key=lambda k: self._conv_snaps[k]["used"])
                self.engine.snapshot_clear(victim)
                self._conv_snaps.pop(victim, None)
            if not self._snapshot_fits(slot, n):
                self.engine.snapshot_clear(slot)
                self._conv_snaps.pop(slot, None)
                if self._conv_cur_slot == slot:
                    self._conv_cur_slot = None
                return
        try:
            ok = self.engine.snapshot_save(slot, full_global=True)
        except Exception:
            ok = False
        if ok:
            self._conv_snaps[slot] = {"ids": list(self._cached_ids), "used": time.monotonic()}
            self._conv_cur_slot = slot
        else:
            self._conv_snaps.pop(slot, None)
            if slot in self._conv_slots and not self._conv_snaps and self._conv_cur_slot is None:
                # the engine has no such slot: stop trying
                self._conv_slots = tuple(sl for sl in self._conv_slots if sl != slot)

    # KV bytes per cached token by cache mode (measured on M5, used until a real snapshot size is known)
    _KV_BYTES_PER_TOKEN = {"fp16": 32768, "k4v2": 7040, "k3v2": 5840}

    def _snapshot_fits(self, slot: int, n_tokens: int) -> bool:
        """True when a full snapshot of `n_tokens` in `slot` keeps the GPU working set under
        FERMION_GPU_BUDGET_FRAC (default 0.85) of Metal's recommendedMaxWorkingSetSize."""
        gm = getattr(self.engine, "gpu_mem", None)
        mem = gm() if callable(gm) else None
        if not mem or mem[1] <= 0:
            return True
        alloc, budget = mem
        bpt = 0.0
        for sl in range(4):
            try:
                pos, nb = int(self.engine.snapshot_pos(sl)), int(self.engine.snapshot_bytes(sl))
            except Exception:
                continue
            if pos > 2048 and nb > 0:
                bpt = max(bpt, nb / float(pos))
        if bpt <= 0.0:
            bpt = float(self._KV_BYTES_PER_TOKEN.get(str(self.kv_mode), 32768))
        need = int(bpt * n_tokens) + (64 << 20)
        try:
            need -= int(self.engine.snapshot_bytes(slot))  # that slot's current slab is reused
        except Exception:
            pass
        frac = float(os.environ.get("FERMION_GPU_BUDGET_FRAC", "0.85") or 0.85)
        return alloc + max(0, need) <= frac * budget

    def _save_turn_snapshots(self) -> None:
        if not self.engine.has_snapshots() or len(self._cached_ids) < 8:
            return
        if self.engine.snapshot_save(1, full_global=False):
            self._snap_turn_ids = list(self._cached_ids)
        self._save_conv_snapshot()

    def _prefill_with_turn_snapshot(self, tokens: list[int], need_logits: bool):
        """Prefill `tokens` and save the turn snapshot (slot 1) at the end of the conversation history.

        With thinking off the prompt ends with a forced `<|message_model|><|content_text|>` opener. The
        next request re-renders this turn's reply from the history, which may not start with that opener
        (a tool call never does), so the snapshot is taken just before it and the opener is prefilled after.
        """
        cut = len(tokens)
        if (
            self.engine.has_snapshots()
            and len(tokens) >= 3
            and self._gen_opener
            and [int(t) for t in tokens[-len(self._gen_opener):]] == self._gen_opener
        ):
            cut = len(tokens) - len(self._gen_opener)
        if cut < len(tokens):
            head, tail = tokens[:cut], tokens[cut:]
            self._engine_prefill(head, need_logits=False)
            self._cached_ids.extend(head)
            self._save_turn_snapshots()
            argmax_tok, logits_np = self._engine_prefill(tail, need_logits=need_logits)
            self._cached_ids.extend(tail)
            return argmax_tok, logits_np
        argmax_tok, logits_np = self._engine_prefill(tokens, need_logits=need_logits)
        self._cached_ids.extend(tokens)
        self._save_turn_snapshots()
        return argmax_tok, logits_np

    def generate_stream(
        self,
        prompt_ids: list[int],
        max_tokens: int = 16384,
        temperature: float = 0.6,
        top_p: float = 0.95,
        thinking_budget: Optional[int] = None,
        sys_prefix_len: int = 0,
        seed: Optional[int] = None,
        tools_present: bool = False,
    ):
        try:
            yield from self._generate_stream_impl(
                prompt_ids, max_tokens=max_tokens, temperature=temperature, top_p=top_p,
                thinking_budget=thinking_budget, sys_prefix_len=sys_prefix_len, seed=seed, tools_present=tools_present,
            )
        except GpuStallError as exc:
            raise RuntimeError(self._recover_from_gpu_stall(str(exc))) from None

    def _recover_from_gpu_stall(self, why: str) -> str:
        """Primary recovery path for a Metal command buffer that never completed (the native library now times out
        instead of waiting forever): free the KV snapshots, let the GPU queue drain, reset the cache and keep serving.
        If the GPU is still stuck, hand over to the watchdog (server unhealthy, then exit so it can be restarted)."""
        timeout = float(os.environ.get("FERMION_GPU_RECOVER_S", "30") or 30)
        with self._lock:
            ok = False
            try:
                ok = bool(self.engine.try_recover(timeout))
            except Exception:
                ok = False
            self._conv_snaps.clear()
            self._conv_cur_slot = None
            if ok:
                try:
                    self._reset_cache_unlocked(clear_sys_snap=True)
                except Exception:
                    pass
        if ok:
            msg = (f"the Mac GPU stalled on this request ({why}); the engine recovered and cleared its caches, "
                   f"please retry (a smaller --ctx or `--kv compact` leaves more GPU memory)")
            print(f"[{BRAND_NAME}] {msg}", flush=True)
            return msg
        msg = f"the Mac GPU is stuck ({why}) and did not recover within {timeout:.0f} s"
        w = getattr(self, "watch", None)
        if w is not None:
            w.stuck = f"the Neutrino-2 engine is stuck: {msg}"
        print(f"[{BRAND_NAME}] {msg}", flush=True)
        return msg

    def _generate_stream_impl(
        self,
        prompt_ids: list[int],
        max_tokens: int = 16384,
        temperature: float = 0.6,
        top_p: float = 0.95,
        thinking_budget: Optional[int] = None,
        sys_prefix_len: int = 0,
        seed: Optional[int] = None,
        tools_present: bool = False,
    ):
        with self._generation_lock():
            if seed is not None:
                # same seed, same prompt, same settings: same sampled output
                self._rs = np.random.RandomState(int(seed) % (2 ** 32))  # same draws as np.random.seed(seed)
                self._rng = np.random.default_rng(int(seed) % (2 ** 63))
                self._seeded = True
            elif getattr(self, "_seeded", False):
                self._rs = None
                self._rng = np.random.default_rng()
                self._seeded = False
            p_len = len(prompt_ids)
            best_len = 0
            best_kind = "cold"  # "live" | "snap_turn" | "snap_sys" | "cold"

            # Candidate A: exact prefix on live active KV
            cached_len = len(self._cached_ids)
            if (
                0 < cached_len < p_len
                and p_len < self.max_seq
                and self.engine.get_pos() == cached_len
                and prompt_ids[:cached_len] == self._cached_ids
            ):
                best_len = cached_len
                best_kind = "live"

            # Candidate B: SNAP_TURN (slot 1 - pre-thinking turn checkpoint, < 1 ms restore!)
            t_len = len(self._snap_turn_ids)
            if (
                t_len > best_len
                and t_len < p_len
                and p_len < self.max_seq
                and self.engine.snapshot_pos(1) == t_len
                and prompt_ids[:t_len] == self._snap_turn_ids
            ):
                best_len = t_len
                best_kind = "snap_turn"

            # Candidate C: SNAP_SYS (slot 0 - full_global tool/system prefix, immune to resets!)
            s_len = len(self._snap_sys_ids)
            if s_len and s_len < p_len and prompt_ids[:s_len] == self._snap_sys_ids:
                self._snap_sys_used = time.monotonic()  # this conversation still uses the slot-0 prefix
            if (
                s_len > best_len
                and s_len < p_len
                and p_len < self.max_seq
                and self.engine.snapshot_pos(0) == s_len
                and prompt_ids[:s_len] == self._snap_sys_ids
            ):
                best_len = s_len
                best_kind = "snap_sys"

            # Candidate D: On-disk persistent `.fkvsnap` prefix cache (~50-150 ms SSD load!)
            disk_load_ms = 0.0
            if (
                best_len < sys_prefix_len
                and 512 <= sys_prefix_len <= 28672
                and sys_prefix_len < p_len
                and p_len < self.max_seq
            ):
                ok_disk, disk_load_ms = self._try_load_disk_prefix_for(prompt_ids[:sys_prefix_len])
                if ok_disk:
                    best_len = sys_prefix_len
                    best_kind = "snap_disk"

            # Try the longest usable cache first; if restoring it fails, fall back to the next one
            # (a failed turn-snapshot restore must not throw away a good system-prefix snapshot).
            cands = []
            if best_kind == "live":
                cands.append(("live", best_len))
            if t_len < p_len and p_len < self.max_seq and 0 < t_len == self.engine.snapshot_pos(1) \
                    and prompt_ids[:t_len] == self._snap_turn_ids:
                cands.append(("snap_turn", t_len))
            if best_kind == "snap_disk":
                cands.append(("snap_disk", best_len))
            elif s_len < p_len and p_len < self.max_seq and 0 < s_len == self.engine.snapshot_pos(0) \
                    and prompt_ids[:s_len] == self._snap_sys_ids:
                cands.append(("snap_sys", s_len))
            for c_slot, c_rec in list(self._conv_snaps.items()):
                c_ids = c_rec["ids"]
                c_len = len(c_ids)
                if 0 < c_len < p_len and p_len < self.max_seq and prompt_ids[:c_len] == c_ids:
                    if self.engine.snapshot_pos(c_slot) == c_len:
                        cands.append((f"conv:{c_slot}", c_len))
                    else:
                        self._conv_snaps.pop(c_slot, None)
            # longest first; on a tie prefer the live cache, then the cheap turn snapshot
            _pref = {"live": 0, "snap_turn": 1}
            cands.sort(key=lambda kv: (-kv[1], _pref.get(kv[0], 2)))
            prev_conv_slot = self._conv_cur_slot
            restore_ms = 0.0
            best_kind = "cold"
            cached_hit = 0
            new_tokens = prompt_ids
            for kind, _ln in cands:
                if kind == "live":
                    best_kind = "live"
                    cached_hit = len(self._cached_ids)
                    new_tokens = prompt_ids[cached_hit:]
                    break
                if kind.startswith("conv:"):
                    slot = int(kind.split(":", 1)[1])
                    snap_ids = self._conv_snaps[slot]["ids"]
                else:
                    slot = 1 if kind == "snap_turn" else 0
                    snap_ids = self._snap_turn_ids if slot == 1 else self._snap_sys_ids
                tr0 = time.perf_counter()
                ok_rest = self.engine.snapshot_restore(slot)
                restore_ms += (disk_load_ms if kind == "snap_disk" else 0.0) + (time.perf_counter() - tr0) * 1000.0
                if ok_rest and self.engine.get_pos() == len(snap_ids):
                    best_kind = kind
                    if kind.startswith("conv:"):
                        best_kind = "conv"
                        self._conv_cur_slot = slot
                        self._conv_snaps[slot]["used"] = time.monotonic()
                    elif kind in ("snap_sys", "snap_disk"):
                        self._conv_cur_slot = None  # a new conversation on a cached system prompt
                    else:
                        self._conv_cur_slot = prev_conv_slot
                    self._cached_ids = list(snap_ids)
                    sys_cut = len(self._snap_sys_ids)
                    if sys_cut > 0:
                        self.suffix_drafter.set_static_prefix(self._snap_sys_ids)
                    conv_slice = self._cached_ids[sys_cut:][-16384:] if sys_cut > 0 else self._cached_ids[-8192:]
                    self.suffix_drafter.reset(conv_slice)
                    cached_hit = len(snap_ids)
                    new_tokens = prompt_ids[cached_hit:]
                    break
            if best_kind == "live":
                self._conv_cur_slot = prev_conv_slot
            if best_kind == "cold":
                self._reset_cache_unlocked(clear_sys_snap=False)
                self.scheduler.reset_turn_calibration(temperature=temperature)
                cached_hit = 0
                new_tokens = prompt_ids

            need_logits = (temperature > 1e-5)
            # effort none with tools, right after a tool result: after the cut of the thinking message, the model's next
            # message header may be a tool call or the answer, never a new thinking message (the thinking token is masked
            # out at that one token, so the choice between a call and the answer stays the model's). Before the first
            # tool result the model is left its reopened thinking: without it, it announces the call in text instead
            # of making it.
            header_ban = [False]
            last_role = next((int(t) for t in reversed(prompt_ids[:-1]) if int(t) in (200000, 200001, 200002, 200003)), -1)
            after_tool_result = (last_role == 200003)
            new_tokens_done = False
            if hasattr(self.engine, "prefix_hint"):
                # engines with their own prompt-prefix cache (NVIDIA) keep the system/tools prefix as an entry
                self.engine.prefix_hint = int(sys_prefix_len) if 0 < sys_prefix_len < p_len else 0
            t0 = time.perf_counter()

            # Save SNAP_SYS (full_global, slot 0) cleanly at the static tool_declare + sys boundary
            if (
                self.engine.has_snapshots()
                and 512 <= sys_prefix_len <= 28672
                and sys_prefix_len < p_len
                and cached_hit < sys_prefix_len
            ):
                cut = sys_prefix_len - cached_hit
                part_a = new_tokens[:cut]
                part_b = new_tokens[cut:]
                if self._sys_slot_should_take(prompt_ids[:sys_prefix_len]):
                    self._engine_prefill(part_a, need_logits=False)
                    self._cached_ids.extend(part_a)
                    if self._snapshot_fits(0, sys_prefix_len) and self.engine.snapshot_save(0, full_global=True):
                        self._snap_sys_used = time.monotonic()
                        self._snap_sys_ids = list(self._cached_ids)
                        self.suffix_drafter.set_static_prefix(self._snap_sys_ids)
                        self._save_disk_prefix_cache(self._snap_sys_ids)
                    argmax_tok, logits_np = self._prefill_with_turn_snapshot(part_b, need_logits)
                else:
                    argmax_tok, logits_np = self._prefill_with_turn_snapshot(new_tokens, need_logits)
                new_tokens_done = True
            else:
                argmax_tok, logits_np = self._prefill_with_turn_snapshot(new_tokens, need_logits)
                new_tokens_done = True

            # Save SNAP_TURN (lightweight delta, slot 1) right before generating `<|content_thinking|>`!
            if not new_tokens_done:
                self._save_turn_snapshots()

            eng_cached = getattr(self.engine, "last_prefill_cached", None)
            if isinstance(eng_cached, int) and not self.engine.has_snapshots():
                # The NVIDIA engine re-prefills from its own prefix cache: report what it really reused.
                if eng_cached != cached_hit:
                    best_kind = "prefix" if eng_cached > 0 else "cold"
                cached_hit = eng_cached

            # Index static tool/system schemas in secondary low-priority table (never evicts live conv/tool outputs!)
            sys_cut = len(self._snap_sys_ids)
            if sys_cut > 0:
                self.suffix_drafter.set_static_prefix(self._snap_sys_ids)
            elif sys_prefix_len > 0 and sys_prefix_len < p_len:
                self.suffix_drafter.set_static_prefix(prompt_ids[:sys_prefix_len])
            if sys_cut > 0 and cached_hit < sys_cut:
                suffix_new = new_tokens[sys_cut - cached_hit :][-16384:]
            else:
                suffix_new = new_tokens[-16384:]
            if suffix_new:
                self.suffix_drafter.extend(suffix_new)
            t_prefill = time.perf_counter() - t0

            t_dec0 = time.perf_counter()
            gen_ids: list[int] = []
            dec_anchor = 0
            prev_win_text = ""
            seen_think_open = False
            seen_text_open = bool(prompt_ids and int(prompt_ids[-1]) == 200004)
            text_open_from_prompt = seen_text_open  # the prompt ended with the answer's text header (effort none)
            think_ids: list[int] = []
            think_text_tail = ""
            think_watch = ThinkingRepeatWatch()
            forced_queue: list[int] = []
            forced_already = False
            think_done = False      # the thinking message has ended (a tool call or the answer follows)
            forced_hidden = 0       # forced wrap-up tokens whose text is not shown

            spec_steps = 0
            spec_emitted_toks = 0
            spec_k_sum = 0
            spec_u_sum = 0.0
            spec_u_cnt = 0
            spec_suffix_wins = 0
            spec_used = False

            def decode_next_delta() -> str:
                """O(1) exact incremental token decoder (verified bit-identical to full tok.decode)."""
                nonlocal dec_anchor, prev_win_text, seen_think_open, seen_text_open, think_text_tail, think_done
                win_ids = gen_ids[dec_anchor:]
                win_text = self.tok.decode(win_ids, skip_special=False)
                delta = win_text[len(prev_win_text):]
                prev_win_text = win_text
                if not seen_think_open and "<|content_thinking|>" in win_text:
                    seen_think_open = True
                    if text_open_from_prompt and "<|content_text|>" not in win_text:
                        # the model opened a thinking message after the prefilled text header (for example after a
                        # tool result at effort none): the thinking budget applies to it
                        seen_text_open = False
                if not seen_text_open and "<|content_text|>" in win_text:
                    seen_text_open = True
                if seen_think_open and not think_done and "<|end_message|>" in delta:
                    think_done = True
                if seen_think_open and not seen_text_open and gen_ids:
                    last_id = int(gen_ids[-1])
                    if last_id < 200000:
                        think_ids.append(last_id)
                        if len(think_ids) > 256:
                            del think_ids[:-128]
                    clean_d = delta.replace("<|content_thinking|>", "")
                    if clean_d:
                        think_text_tail = (think_text_tail + clean_d)[-640:]
                    if not think_done:
                        think_watch.feed(clean_d)
                if len(win_ids) >= 32 and "\ufffd" not in win_text[-4:]:
                    mid = len(win_ids) - 16
                    head_t = self.tok.decode(win_ids[:mid], skip_special=False)
                    tail_t = self.tok.decode(win_ids[mid:], skip_special=False)
                    if head_t + tail_t == win_text:
                        dec_anchor += mid
                        prev_win_text = tail_t
                return delta

            _ss = getattr(self.engine, "spec_stats", None) if self.nvidia_draft_active() else None
            _ss0 = dict(_ss) if isinstance(_ss, dict) else None

            def make_stats() -> dict:
                dt = max(time.perf_counter() - t_dec0, 1e-6)
                st = {
                    "prompt_tokens": len(prompt_ids),
                    "prefill_new_tokens": len(new_tokens),
                    "cached_tokens": cached_hit,
                    "cache_source": best_kind,
                    "restore_ms": round(restore_ms, 2),
                    "completion_tokens": len(gen_ids),
                    "prefill_s": round(t_prefill, 3),
                    "decode_tok_s": round(len(gen_ids) / dt, 2),
                    "spec_active": spec_used,
                    "spec_mode": self.active_spec_label(),
                }
                if _ss0 is not None:
                    nb = int(_ss.get("blocks", 0)) - int(_ss0.get("blocks", 0))
                    if nb > 0:  # NVIDIA draft head: tokens per verify step (accepted drafts + the model's own token)
                        na = int(_ss.get("accepted", 0)) - int(_ss0.get("accepted", 0))
                        st["spec_active"] = True
                        st["spec_tau"] = round((na + nb) / float(nb), 2)
                if spec_steps > 0:
                    st["spec_tau"] = round(spec_emitted_toks / float(spec_steps), 2)
                    st["spec_k_eff"] = round(spec_k_sum / float(spec_steps), 2)
                    st["spec_u_emp"] = round(spec_u_sum / float(spec_u_cnt), 2) if spec_u_cnt > 0 else 8.0
                    st["spec_suffix_wins"] = spec_suffix_wins
                    st["spec_steps"] = spec_steps
                return st

            reopen_cuts = [0]

            def pick_header(lg_any, fallback: int) -> int:
                """The next token with the thinking header (200008) masked out (header_ban)."""
                header_ban[0] = False
                try:
                    lg = np.array(lg_any, dtype=np.float32).reshape(-1)
                except Exception:
                    return int(fallback)
                if lg.size <= 200008:
                    return int(fallback)
                lg[200008] = -np.inf
                if not need_logits:
                    return int(np.argmax(lg))
                return int(sample_logits(lg, temperature, top_p, rs=self._rs))

            # a thinking message the model opens again after a cut has no budget left: it gets the loop checks
            reopen_th = {"open": False, "ids": [], "tail": "", "watch": None, "cuts": 0}

            def watch_reopened_thinking() -> bool:
                """True when it cut a reopened thinking message that loops (with tools the model then calls or answers,
                without tools it answers; after 3 such cuts the answer is forced)."""
                nonlocal forced_queue, forced_hidden
                t = int(gen_ids[-1])
                if t == 200008:
                    reopen_th.update(open=True, ids=[], tail="", watch=ThinkingRepeatWatch())
                    return False
                if not reopen_th["open"]:
                    return False
                if t == 200010 or t == 200001:
                    reopen_th["open"] = False
                    return False
                if t >= 200000:
                    return False
                d = self.tok.decode([t], skip_special=False)
                reopen_th["ids"].append(t)
                if len(reopen_th["ids"]) > 256:
                    del reopen_th["ids"][:-128]
                reopen_th["tail"] = (reopen_th["tail"] + d)[-640:]
                reopen_th["watch"].feed(d)
                if not (detect_thinking_loop(reopen_th["ids"], reopen_th["tail"]) or reopen_th["watch"].looping()):
                    return False
                reopen_th["open"] = False
                reopen_th["cuts"] += 1
                nudge = list(self.tok.tok.encode("\n\nTime to summarize and give the final answer.", add_special_tokens=False).ids)
                if tools_present and reopen_th["cuts"] < 3:
                    forced_queue = nudge + [200010, 200001]
                    header_ban[0] = True
                else:
                    forced_queue = nudge + [200010, 200001, 200004]
                forced_hidden = len(nudge)
                return True

            def check_thinking_budget():
                nonlocal forced_already, forced_queue, forced_hidden
                if forced_already and not forced_queue and gen_ids and watch_reopened_thinking():
                    return
                # no thinking allowed (budget 0, effort none): if the model opens a new thinking message right after the
                # cut (it may, with tools, where the cut leaves it the choice of a tool call or an answer), end that one
                # too and start the answer
                if (forced_already and not forced_queue and thinking_budget is not None and thinking_budget <= 0
                        and gen_ids and int(gen_ids[-1]) == 200008 and reopen_cuts[0] < 2):
                    reopen_cuts[0] += 1
                    # with tools the model must keep the choice between a tool call and an answer (as the first cut)
                    forced_queue = [200010, 200001] if tools_present else [200010, 200001, 200004]
                    return
                # the budget is for thinking only: never cut into a tool call or the answer
                if forced_already or not (seen_think_open and not seen_text_open and not think_done):
                    return
                hit_budget = (thinking_budget is not None and len(gen_ids) >= thinking_budget)
                hit_loop = detect_thinking_loop(think_ids, think_text_tail) or think_watch.looping()
                if hit_budget or hit_loop:
                    forced_already = True
                    # end the thinking; with tools the model then chooses between an answer and a tool call
                    close = [200010, 200001] if tools_present else [200010, 200001, 200004]
                    if hit_budget and thinking_budget is not None and thinking_budget <= 0:
                        forced_queue = list(close)
                        header_ban[0] = bool(tools_present and after_tool_result)
                    else:
                        nudge = list(self.tok.tok.encode("\n\nTime to summarize and give the final answer.", add_special_tokens=False).ids)
                        forced_queue = nudge + close
                        forced_hidden = len(nudge)  # the model reads the nudge; the user does not see it
                        # a looping thinking cut with tools: the next message is the tool call or the answer, not a
                        # new thinking message (a reopened one would have no budget and no loop check left)
                        header_ban[0] = bool(tools_present and hit_loop and not hit_budget)

            use_spec = (self.spec_enabled and self.engine.has_spec())
            if not use_spec:
                for step in range(max_tokens):
                    hide = False
                    if forced_queue:
                        nxt = forced_queue.pop(0)
                        if forced_hidden > 0:
                            forced_hidden -= 1
                            hide = True
                    elif header_ban[0] and logits_np is not None:
                        nxt = pick_header(logits_np, argmax_tok)
                    elif not need_logits:
                        nxt = argmax_tok
                    else:
                        nxt = sample_logits(logits_np, temperature, top_p, rs=self._rs)
                    if nxt in self.tok.eos_ids:
                        break
                    gen_ids.append(nxt)
                    delta = decode_next_delta()
                    if hide:
                        delta = ""
                    check_thinking_budget()
                    yield nxt, delta, make_stats()
                    if step + 1 < max_tokens and header_ban[0] and not forced_queue:
                        if len(self._cached_ids) >= self.max_seq:
                            break
                        argmax_tok, logits_np = self.engine.step_token(nxt, need_logits=True)
                        self._cached_ids.append(int(nxt))
                    elif step + 1 < max_tokens:
                        if len(self._cached_ids) >= self.max_seq:
                            break
                        kw = {}
                        if need_logits and getattr(self.engine, "supports_shortlist", False):
                            kw["sample_t"] = float(temperature)
                        # several conversations at once: the scheduler may continue this one on its own whenever
                        # check_thinking_budget cannot force a token (outside an open thinking message, or after the
                        # cut); every change of that state comes with a special token, where the scheduler hands
                        # control back. It samples exactly like this loop (see _batch.AutoSpec).
                        # (not in a thinking message reopened after a cut either: its loop check may force tokens)
                        if (getattr(self.engine, "supports_auto", False) and not forced_queue and forced_hidden == 0
                                and not reopen_th["open"]
                                and (forced_already or not (seen_think_open and not seen_text_open and not think_done))):
                            from ._gpu._batch import AutoSpec
                            kw["auto"] = AutoSpec(float(temperature), float(top_p), self._rs if need_logits else None,
                                                  199998, frozenset(self.tok.eos_ids), max_tokens - step - 2)
                        argmax_tok, logits_np = self.engine.step_token(nxt, need_logits=need_logits, **kw)
                        self._cached_ids.append(int(nxt))
                return

            # Ensure suffix index is synced if previous turn ran with spec OFF
            if len(self.suffix_drafter.tokens) < min(len(self._cached_ids), 16384):
                sys_cut_sync = len(self._snap_sys_ids)
                conv_sync = self._cached_ids[sys_cut_sync:][-16384:] if sys_cut_sync > 0 else self._cached_ids[-8192:]
                self.suffix_drafter.reset(conv_sync)

            spec_used = True
            if max_tokens <= 0:
                return

            last_margin = float(self.engine.last_margin())
            if header_ban[0] and logits_np is not None:
                first_tok = pick_header(logits_np, argmax_tok)
            elif not need_logits:
                first_tok = argmax_tok
            else:
                first_tok, _ = sample_logits_with_certainty(logits_np, temperature, top_p, rng=self._rng)
            margin_ema = 3.5 if first_tok >= 200000 else min(last_margin, 8.0)
            high_margin_streak = 0 if first_tok >= 200000 else (1 if last_margin >= 5.0 else 0)
            if first_tok in self.tok.eos_ids:
                return
            gen_ids.append(first_tok)
            delta = decode_next_delta()
            check_thinking_budget()
            yield first_tok, delta, make_stats()

            anchor_tok = first_tok
            skip_n = 0
            skip_left = 0
            fail_streak = 0
            defer_cnt = 0
            draft_win_ema = 0.70

            while len(gen_ids) < max_tokens:
                rem_emit = max_tokens - len(gen_ids)
                rem_kv = self.max_seq - len(self._cached_ids)
                if rem_kv <= 0:
                    break

                can_spec_step = (not forced_queue) and (not header_ban[0]) and (rem_emit >= 2) and (rem_kv >= 2)
                budget_pending = (
                    thinking_budget is not None
                    and not forced_already
                    and not seen_text_open
                    and not think_done
                    and (thinking_budget <= 0 or seen_think_open)
                )
                if can_spec_step and budget_pending and len(gen_ids) >= thinking_budget:
                    can_spec_step = False

                max_k_spec = 15 if (
                    self.engine.spec_kind() == 2
                    and hasattr(self.engine, "has_1cb_draft_16")
                    and self.engine.has_1cb_draft_16()
                ) else 7
                k_cap = min(max_k_spec, rem_emit - 1, rem_kv - 1)
                if budget_pending:
                    k_cap = min(k_cap, max(1, thinking_budget - len(gen_ids)))
                # Fermion-KV dual seal-boundary guard: never span sliding (64*b) or global (4 + 128*b) block seals!
                if can_spec_step and self.kv_mode != "fp16":
                    cur_pos = len(self._cached_ids)
                    rem_sl = 64 - (cur_pos % 64)
                    rem_gl = (128 - ((cur_pos - 4) % 128)) if cur_pos >= 4 else (132 - cur_pos)
                    k_cap = min(k_cap, rem_sl - 1, rem_gl - 1)
                    if k_cap <= 0:
                        can_spec_step = False

                if not can_spec_step:
                    ban_now = header_ban[0] and not forced_queue
                    argmax_tok, logits_np = self.engine.step_token(anchor_tok, need_logits=(need_logits or ban_now))
                    self._cached_ids.append(int(anchor_tok))
                    self.suffix_drafter.extend([int(anchor_tok)])
                    last_margin = float(self.engine.last_margin())
                    margin_ema = 0.75 * margin_ema + 0.25 * min(last_margin, 8.0)
                    high_margin_streak = (high_margin_streak + 1) if last_margin >= 5.0 else 0
                    hide = False
                    if forced_queue:
                        nxt = forced_queue.pop(0)
                        if forced_hidden > 0:
                            forced_hidden -= 1
                            hide = True
                    elif ban_now and logits_np is not None:
                        nxt = pick_header(logits_np, argmax_tok)
                    elif not need_logits:
                        nxt = argmax_tok
                    else:
                        nxt, _ = sample_logits_with_certainty(logits_np, temperature, top_p, rng=self._rng)
                    if nxt in self.tok.eos_ids:
                        break
                    gen_ids.append(nxt)
                    delta = decode_next_delta()
                    if hide:
                        delta = ""
                    check_thinking_budget()
                    yield nxt, delta, make_stats()
                    anchor_tok = nxt
                    continue

                is_neural_draft = (self.engine.spec_kind() == 2)
                s_toks, s_confs, s_mlen, s_ag0, _ = self.suffix_drafter.draft_adaptive(
                    max_len=k_cap, trailing_token=anchor_tok
                )
                strong_suffix = (
                    len(s_toks) >= 2
                    and s_mlen >= (8 if is_neural_draft else 4)
                    and s_confs[0] >= (0.85 if is_neural_draft else 0.80)
                    and self.suffix_drafter.rolling_agreement >= 0.999
                )

                if is_neural_draft:
                    if skip_n == 0 and len(gen_ids) >= 8 and margin_ema < 2.2 and high_margin_streak == 0 and fail_streak >= 1:
                        skip_n = 3
                        skip_left = 3
                        defer_cnt = 0
                    deep_prose = (fail_streak >= 3 and margin_ema < 3.0) or (draft_win_ema < 0.32 and margin_ema < 3.0)
                    wake_high_cert = (high_margin_streak >= 2 and margin_ema >= 3.2) or (margin_ema >= 3.6)
                    defer_low_cert = (
                        skip_n >= 2
                        and margin_ema < (2.8 if deep_prose else 2.2)
                        and high_margin_streak == 0
                        and defer_cnt < ((2 * skip_n) if deep_prose else skip_n)
                    )
                else:
                    if skip_n == 0 and len(gen_ids) >= 6 and margin_ema < 2.8 and high_margin_streak == 0:
                        skip_n = 4
                        skip_left = 4
                        defer_cnt = 0
                    deep_prose = (fail_streak >= 2) or (draft_win_ema < 0.42)
                    wake_high_cert = (
                        (high_margin_streak >= 4 and margin_ema >= 4.8) or (margin_ema >= 5.6)
                    ) if deep_prose else (
                        (high_margin_streak >= 3 and margin_ema >= 4.2) or (margin_ema >= 5.0)
                    )
                    defer_low_cert = (
                        skip_n >= 2
                        and margin_ema < (4.8 if deep_prose else 3.4)
                        and high_margin_streak < (4 if deep_prose else 3)
                        and defer_cnt < ((4 * skip_n) if deep_prose else (2 * skip_n))
                    )

                use_tree = is_neural_draft and (self.spec_mode in ("auto", "tree"))
                ran_neural = False
                allow_suffix = True
                obs_draft_ms: Optional[float] = None
                step0_conf_val = 1.0
                neural_best_tps = 0.0

                v_toks: list[int] = []
                v_parents: Optional[list[int]] = None
                v_q_maps: Optional[list[Optional[dict[int, float]]]] = None
                v_raw_confs: list[Optional[float]] = []
                v_top1_child: list[int] = []
                v_depths: list[int] = []
                v_sl_ids = None
                v_sl_probs = None
                src = "neural"
                is_tree_verify = False

                skip_for_suffix = self.scheduler.should_skip_neural_for_suffix(
                    s_toks, s_confs, s_mlen, k_cap,
                    is_neural_draft=is_neural_draft,
                    agreement_0=s_ag0,
                    rolling_agreement=self.suffix_drafter.rolling_agreement,
                )
                if skip_for_suffix:
                    pass
                elif strong_suffix and (skip_left > 0 or defer_low_cert):
                    pass
                elif skip_left > 0 and not wake_high_cert:
                    skip_left -= 1
                    allow_suffix = False
                elif skip_left == 0 and defer_low_cert:
                    defer_cnt += 1
                    allow_suffix = False
                else:
                    if skip_left > 0 and wake_high_cert:
                        skip_left = 0
                    defer_cnt = 0
                    if is_neural_draft:
                        eres = self._draft_neural(
                            anchor_tok, k_cap=k_cap, ctx_len=len(self._cached_ids),
                            temperature=temperature, top_p=top_p, need_logits=need_logits,
                            use_tree=use_tree, is_backoff_probe=(skip_n >= 4),
                        )
                        ran_neural = True
                        obs_draft_ms = eres["draft_ms"] / float(max(1, eres.get("n_draft_steps", 1)))
                        step0_conf_val = eres["step0_conf"]
                        if eres["tree_toks"]:
                            v_toks = eres["tree_toks"]
                            v_parents = eres["tree_parents"]
                            v_q_maps = eres["node_q_maps"]
                            v_raw_confs = eres["node_raw_confs"]
                            v_top1_child = eres["node_top1_child"]
                            v_depths = eres["node_depths"]
                            is_tree_verify = True
                            neural_best_tps = eres["expected_tps"]
                    else:
                        k_req = min(k_cap, 2) if skip_n >= 4 else self.scheduler.recommended_neural_k(k_cap, ctx_len=len(self._cached_ids))
                        dres = self.engine.spec_draft(
                            anchor_tok, k=k_req, temperature=temperature, top_p=top_p,
                            use_full_vocab=self._should_use_full_vocab_draft(),
                            need_shortlist=need_logits, rng=self._rng,
                        )
                        n_toks, n_confs = dres["draft_ids"], dres["confs"]
                        obs_draft_ms = dres["draft_ms"]
                        step0_conf_val = n_confs[0] if n_confs else 0.0
                        v_sl_ids, v_sl_probs = dres.get("sl_ids"), dres.get("sl_probs")
                        ran_neural = True
                        draft_toks, raw_confs_d, src, neural_best_tps = self.scheduler.select_draft_and_width(
                            n_toks, n_confs,
                            s_toks if allow_suffix else None,
                            s_confs if allow_suffix else None,
                            s_mlen if allow_suffix else 0,
                            ctx_len=len(self._cached_ids), k_cap=k_cap,
                        )
                        if draft_toks:
                            v_toks = [int(anchor_tok)] + [int(t) for t in draft_toks]
                            v_raw_confs = list(raw_confs_d)

                if allow_suffix and (not ran_neural or (is_neural_draft and s_mlen >= 8 and s_ag0 >= 0.999 and self.suffix_drafter.rolling_agreement >= 0.999)):
                    s_dt, s_rc, _, s_tps = self.scheduler.select_draft_and_width(
                        [], [], s_toks, s_confs, s_mlen, ctx_len=len(self._cached_ids), k_cap=k_cap,
                    )
                    if s_dt and (not v_toks or s_tps > neural_best_tps * 1.05):
                        src = "suffix"
                        v_toks = [int(anchor_tok)] + [int(t) for t in s_dt]
                        v_parents = None
                        v_q_maps = None
                        v_raw_confs = list(s_rc)
                        v_sl_ids = None
                        v_sl_probs = None
                        is_tree_verify = False

                if len(v_toks) <= 1:
                    if ran_neural:
                        draft_win_ema *= 0.80 if is_neural_draft else 0.78
                        fail_streak += 1
                        low_conf = (step0_conf_val < (0.45 if is_neural_draft else 0.50))
                        if is_neural_draft:
                            if (fail_streak >= 2 and margin_ema < 2.6) or (low_conf and margin_ema < 2.4) or (draft_win_ema < 0.30 and margin_ema < 2.6):
                                skip_n = 2 if skip_n == 0 else min(4, skip_n * 2)
                                skip_left = skip_n
                                defer_cnt = 0
                        else:
                            if fail_streak >= 2 or margin_ema < 3.4 or low_conf or draft_win_ema < 0.45:
                                skip_n = 2 if skip_n == 0 else min(8, skip_n * 2)
                                skip_left = skip_n
                                defer_cnt = 0
                            else:
                                skip_left = 1
                    argmax_tok, logits_np = self.engine.step_token(anchor_tok, need_logits=need_logits)
                    self.scheduler.observe_latency(
                        m=1, ctx_len=len(self._cached_ids), verify_ms=self.engine.last_gpu_ms(),
                        draft_ms=obs_draft_ms if ran_neural else None, u_actual=8.0,
                    )
                    self._cached_ids.append(int(anchor_tok))
                    self.suffix_drafter.extend([int(anchor_tok)])
                    last_margin = float(self.engine.last_margin())
                    spec_steps += 1
                    spec_emitted_toks += 1
                    if not need_logits:
                        nxt = argmax_tok
                    else:
                        nxt, _ = sample_logits_with_certainty(logits_np, temperature, top_p, rng=self._rng)
                    if nxt < 200000:
                        margin_ema = 0.75 * margin_ema + 0.25 * min(last_margin, 8.0)
                        high_margin_streak = (high_margin_streak + 1) if last_margin >= 5.0 else 0
                    if nxt in self.tok.eos_ids:
                        break
                    gen_ids.append(nxt)
                    delta = decode_next_delta()
                    check_thinking_budget()
                    yield nxt, delta, make_stats()
                    anchor_tok = nxt
                    continue

                M_ver = len(v_toks)
                K = M_ver - 1
                is_linear = (v_parents is None) or all(v_parents[i] == i - 1 for i in range(M_ver))
                argmax_list, logits_batch = self.engine.verify_tree(
                    v_toks, None if is_linear else v_parents, need_logits=need_logits
                )
                verify_ms = self.engine.last_verify_ms()
                u_emp = self.engine.last_verify_avg_unique_experts()

                if is_tree_verify:
                    par_eff = list(range(-1, M_ver - 1)) if v_parents is None else v_parents
                    if not need_logits:
                        emitted, win_path, n_acc_draft = verify_tree_greedy_lossless(v_toks, par_eff, argmax_list)
                    else:
                        emitted, win_path, n_acc_draft = verify_tree_probabilistic_lossless(
                            v_toks, par_eff, logits_batch,
                            v_q_maps if v_q_maps is not None else [None] * M_ver,
                            temperature=temperature, top_p=top_p, rng=self._rng,
                        )
                else:
                    draft_toks_lin = v_toks[1:]
                    if not need_logits:
                        emitted, n_acc_draft = verify_greedy_lossless(draft_toks_lin, argmax_list)
                    else:
                        emitted, n_acc_draft = verify_probabilistic_lossless(
                            draft_toks_lin, logits_batch, temperature=temperature, top_p=top_p,
                            sl_ids=v_sl_ids[:K] if (src == "neural" and v_sl_ids is not None) else None,
                            sl_probs=v_sl_probs[:K] if (src == "neural" and v_sl_probs is not None) else None,
                            rng=self._rng,
                        )
                    win_path = list(range(n_acc_draft + 1))

                vmargins = self.engine.last_verify_margins(M_ver)
                for j_m, v_idx in enumerate(win_path):
                    if emitted[j_m] < 200000:
                        mvf = float(vmargins[v_idx])
                        margin_ema = 0.75 * margin_ema + 0.25 * min(mvf, 8.0)
                        high_margin_streak = (high_margin_streak + 1) if mvf >= 5.0 else 0

                if src == "neural":
                    if n_acc_draft == 0:
                        draft_win_ema *= 0.80 if is_neural_draft else 0.78
                        fail_streak += 1
                        if is_neural_draft:
                            if (fail_streak >= 2 and margin_ema < 2.6) or (draft_win_ema < 0.30 and margin_ema < 2.6):
                                skip_n = 2 if skip_n == 0 else min(4, skip_n * 2)
                                skip_left = skip_n
                                defer_cnt = 0
                        else:
                            if fail_streak >= 2 or margin_ema < 3.4 or draft_win_ema < 0.45:
                                skip_n = 2 if skip_n == 0 else min(8, skip_n * 2)
                                skip_left = skip_n
                                defer_cnt = 0
                    elif n_acc_draft >= 2:
                        draft_win_ema = max(0.68, 0.78 * draft_win_ema + 0.22 * 1.0)
                        fail_streak = 0
                        skip_n = 0
                        skip_left = 0
                        defer_cnt = 0
                    else:
                        draft_win_ema = 0.78 * draft_win_ema + 0.22 * (0.68 if is_neural_draft else 0.40)
                        defer_cnt = 0
                        if is_neural_draft or (margin_ema >= 3.8 and draft_win_ema >= 0.45):
                            fail_streak = 0
                            skip_n = 0
                            skip_left = 0
                        else:
                            skip_n = max(4, skip_n) if skip_n > 0 else 2
                            skip_left = skip_n
                elif src == "suffix":
                    self.suffix_drafter.observe_outcome(n_acc_draft, K)
                    if n_acc_draft >= 2 or (n_acc_draft >= 1 and margin_ema >= (3.0 if is_neural_draft else 3.8)):
                        draft_win_ema = max(draft_win_ema, 0.65)
                        fail_streak = 0
                        skip_n = 0
                        skip_left = 0
                        defer_cnt = 0
                    elif n_acc_draft == 0 and skip_n > 0:
                        skip_left = skip_n

                self.scheduler.observe_latency(
                    m=M_ver, ctx_len=len(self._cached_ids), verify_ms=verify_ms,
                    draft_ms=(obs_draft_ms if (src == "neural" and ran_neural) else None),
                    u_actual=u_emp,
                )
                if is_tree_verify:
                    cal_obs: list[tuple[int, float, float]] = []
                    for step_i, v_idx in enumerate(win_path):
                        rcf = v_raw_confs[v_idx]
                        t1_ch = v_top1_child[v_idx]
                        if rcf is not None and t1_ch >= 0:
                            hit = 1.0 if (step_i + 1 < len(win_path) and win_path[step_i + 1] == t1_ch) else 0.0
                            cal_obs.append((v_depths[v_idx], float(rcf), hit))
                    if cal_obs:
                        self.scheduler.observe_tree_accept_outcomes(cal_obs, source="neural")
                else:
                    self.scheduler.observe_accept_outcomes(
                        [float(x) for x in v_raw_confs if x is not None], n_acc_draft, source=src
                    )

                eos_idx = None
                for j, etok in enumerate(emitted):
                    if etok in self.tok.eos_ids:
                        eos_idx = j
                        break

                if eos_idx is not None:
                    commit_path = win_path[: eos_idx + 1]
                    self.engine.commit_tree_path(commit_path)
                    committed = [v_toks[idx] for idx in commit_path]
                    self._cached_ids.extend(committed)
                    self.suffix_drafter.extend(committed)
                    spec_steps += 1
                    spec_emitted_toks += max(1, eos_idx)
                    spec_k_sum += K
                    spec_u_sum += u_emp
                    spec_u_cnt += 1
                    if src == "suffix":
                        spec_suffix_wins += 1
                    for etok in emitted[:eos_idx]:
                        gen_ids.append(int(etok))
                        delta = decode_next_delta()
                        yield int(etok), delta, make_stats()
                    break

                self.engine.commit_tree_path(win_path)
                committed = [v_toks[idx] for idx in win_path]
                self._cached_ids.extend(committed)
                self.suffix_drafter.extend(committed)

                spec_steps += 1
                spec_emitted_toks += len(emitted)
                spec_k_sum += K
                spec_u_sum += u_emp
                spec_u_cnt += 1
                if src == "suffix":
                    spec_suffix_wins += 1

                for etok in emitted:
                    gen_ids.append(int(etok))
                    delta = decode_next_delta()
                    check_thinking_budget()
                    yield int(etok), delta, make_stats()
                anchor_tok = int(emitted[-1])

    def close(self):
        self.engine.close()
