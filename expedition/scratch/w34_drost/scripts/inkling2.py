"""Rendering, validation and row normalization for thinkingmachines/Inkling-2-Mini.

Every script in this skill imports from here so dataset preparation, the conversational
slice, training, and merge verification cannot drift on tokenizer, renderer, thinking
effort, loss mask, or tool formatting.

Critical version trap:
  tinker-cookbook < 0.7.1 / tml-renderers < 0.5.0 did not register Inkling-2-Mini and
  SILENTLY fell back to O200kBaseChatTokenizer instead of H200kBaseChatTokenizer,
  corrupting every token id without raising an error. Renderer() asserts both tml_v0
  and H200kBaseChatTokenizer unconditionally.
"""
import hashlib
import importlib.metadata as _meta
import json
import os
import tempfile
from pathlib import Path

SKILL_ROOT = Path(__file__).resolve().parent.parent
MODEL = "thinkingmachines/Inkling-2-Mini"
TRAIN_CAP = 65_536          # Tinker training context ceiling on Inkling-2-Mini
SAMPLE_CAP = 1_048_576      # Tinker native sampling window on Inkling-2-Mini (1M, no transplant needed)
TRAIN_PRICE = 0.75          # USD / M train tokens on Tinker (check thinkingmachines.ai/tinker)
SAMPLE_PRICE = {"prompt": 0.15, "cached_prompt": 0.015, "output": 0.50}
TINKER_OAI_URL = "https://tinker.thinkingmachines.dev/services/tinker-prod/oai/api/v1"
EFFORT = 0.9  # renderer presets: none=0, minimal=0.1, low=0.2, medium=0.5, high=0.9, xhigh=1.0

ADAPTERS = {
    # Frozen NVFP4/MXFP8 experts & loop controllers: merges EXACTLY in FP32->BF16 into the
    # 145 BF16 attention + unembed tensors (~26.1M params, 99.5 MB adapter, ~5.5s on laptop CPU).
    "release": {"lora_rank": 32, "train_attn": True, "train_mlp": False, "train_unembed": True},
    # All linear layers including routed experts: Tinker-only (cannot merge losslessly into 4-bit experts).
    "full":    {"lora_rank": 8,  "train_attn": True, "train_mlp": True,  "train_unembed": True},
}

ROLES = {"system", "user", "assistant", "tool"}


class RowError(ValueError):
    """A row cannot or should not be trained on."""


def normalize_tools(tools):
    """Accept OpenAI tool dicts or bare {"name", "description", "parameters"}; return OpenAI tool dicts."""
    out = []
    for t in tools or []:
        f = t.get("function", t) if isinstance(t, dict) else {}
        if not isinstance(f, dict) or not f.get("name"):
            raise RowError("tool definition without a name")
        out.append({"type": "function", "function": {
            "name": f["name"],
            "description": f.get("description", ""),
            "parameters": f.get("parameters") or {"type": "object", "properties": {}},
        }})
    return out


def _thinking_text(m):
    for key in ("reasoning_content", "reasoning", "thinking"):
        v = m.get(key)
        if isinstance(v, str) and v.strip():
            return v
    return None


def normalize_message(m):
    """Accept OpenAI-style or cookbook-style messages; return canonical dataset form."""
    role = m.get("role")
    if role not in ROLES:
        raise RowError(f"unknown role {role!r}")
    out = {"role": role}
    content = m.get("content")
    if role == "assistant":
        parts = []
        think = _thinking_text(m)
        if think:
            parts.append({"type": "thinking", "thinking": think})
        if isinstance(content, str):
            if content.strip():
                parts.append({"type": "text", "text": content})
        elif isinstance(content, list):
            for p in content:
                if not isinstance(p, dict):
                    raise RowError(f"assistant content part is {type(p).__name__}, expected dict")
                t = p.get("type")
                if t == "thinking" and (p.get("thinking") or "").strip():
                    if think is None:
                        parts.append({"type": "thinking", "thinking": p["thinking"]})
                elif t in ("text", "output_text") and (p.get("text") or "").strip():
                    parts.append({"type": "text", "text": p["text"]})
                elif t in ("image", "image_url", "input_image"):
                    raise RowError("image parts are not handled by this skill (text+tools fine-tuning)")
        elif content is not None:
            raise RowError(f"assistant content of type {type(content).__name__}")
        out["content"] = parts
        calls = []
        for i, tc in enumerate(m.get("tool_calls") or []):
            fn = tc.get("function") if isinstance(tc.get("function"), dict) else tc
            name = fn.get("name")
            if not name:
                raise RowError("tool call without a function name")
            args = fn.get("arguments", "{}")
            if not isinstance(args, str):
                args = json.dumps(args, ensure_ascii=False)
            calls.append({"id": tc.get("id") or f"call_{i}", "type": "function",
                          "function": {"name": name, "arguments": args}})
        if calls:
            out["tool_calls"] = calls
        if not parts and not calls:
            raise RowError("empty assistant message")
        return out

    # system / user / tool: plain text
    if isinstance(content, list):
        texts = []
        for p in content:
            if isinstance(p, dict) and p.get("type") in ("text", "input_text"):
                texts.append(p.get("text") or "")
            elif isinstance(p, dict) and p.get("type") in ("image", "image_url", "input_image"):
                raise RowError("image parts are not handled by this skill (text+tools fine-tuning)")
        content = "\n".join(texts)
    if content is None:
        content = ""
    if not isinstance(content, str):
        raise RowError(f"{role} content must be text")
    out["content"] = content
    if role == "tool":
        if not m.get("tool_call_id"):
            raise RowError("tool message without tool_call_id")
        out["tool_call_id"] = m["tool_call_id"]
    return out


def normalize_row(raw_messages):
    """Normalize every message of a row; returns (messages, warnings).

    Drops tool messages with no tool_call_id while no tool call is open (harness noise
    such as Claude Code logging '529 Overloaded' or 'Login expired' as a bare tool row).
    With a tool call open, a missing tool_call_id stays a hard error.
    """
    if not isinstance(raw_messages, list) or not raw_messages:
        raise RowError("no 'messages' list")
    out, warnings, open_calls = [], [], set()
    for m in raw_messages:
        if m.get("role") == "tool" and not m.get("tool_call_id") and not open_calls:
            warnings.append("dropped_bare_tool_noise")
            continue
        if m.get("role") == "assistant" and _thinking_text(m) is not None:
            warnings.append("folded_reasoning_content")
        msg = normalize_message(m)
        if msg["role"] == "assistant":
            open_calls.update(tc["id"] for tc in msg.get("tool_calls", []))
        elif msg["role"] == "tool":
            open_calls.discard(msg["tool_call_id"])
        out.append(msg)
    if not any(m["role"] == "assistant" for m in out):
        raise RowError("no assistant message to train on")
    return out, warnings


def check_conversation(messages):
    """Structural checks on normalized messages; returns warning tags or raises RowError."""
    if not messages:
        raise RowError("no messages")
    warnings = []
    for i, m in enumerate(messages):
        if m["role"] == "system" and i != 0:
            raise RowError(f"system message at position {i} (only index 0 may be a system prompt)")
    issued, open_calls = set(), {}
    for i, m in enumerate(messages):
        if m["role"] == "assistant":
            if open_calls:
                warnings.append("interleaved_parallel_tool_results")
            if not any(p["type"] == "thinking" for p in m["content"]):
                warnings.append("assistant_turn_without_thinking")
            if any(p["type"] == "text" and ("<think>" in p["text"] or "</think>" in p["text"]) for p in m["content"]):
                warnings.append("literal_think_tag_in_visible_text")
            for tc in m.get("tool_calls", []):
                issued.add(tc["id"])
                open_calls[tc["id"]] = i
        elif m["role"] == "tool":
            if m["tool_call_id"] not in issued:
                raise RowError(f"tool result at {i} answers a call that was never made ({m['tool_call_id']!r})")
            open_calls.pop(m["tool_call_id"], None)
        elif m["role"] == "user" and open_calls:
            warnings.append("user_turn_before_tool_calls_answered")
    if open_calls:
        warnings.append("unanswered_tool_calls_at_end")
    if not any(m["role"] == "assistant" for m in messages):
        raise RowError("no assistant message to train on")
    return warnings


# ------------------------------------------------------------------ rendering
def to_render_message(d):
    """Dataset message -> cookbook Message (tool_calls dicts -> ToolCall)."""
    from tinker_cookbook.renderers.base import ToolCall
    m = {"role": d["role"]}
    if d.get("content") is not None:
        m["content"] = d["content"]
    if d["role"] == "tool" and d.get("tool_call_id"):
        m["tool_call_id"] = d["tool_call_id"]
    if d.get("tool_calls"):
        m["tool_calls"] = [
            ToolCall(id=tc.get("id"),
                     function=ToolCall.FunctionBody(name=tc["function"]["name"],
                                                    arguments=tc["function"]["arguments"]))
            for tc in d["tool_calls"]
        ]
    return m


def tool_specs(tools):
    from tinker_cookbook.renderers.base import ToolSpec
    return [
        ToolSpec(name=t["function"]["name"],
                 description=t["function"].get("description", ""),
                 parameters=t["function"].get("parameters") or {"type": "object", "properties": {}})
        for t in normalize_tools(tools)
    ]


class Renderer:
    """Single rendering path for Inkling 2 Mini (dataset prep, conversational slice, training, checks)."""

    def __init__(self, model_name=MODEL, effort=EFFORT):
        import tinker
        import tinker_cookbook
        from tinker_cookbook import model_info
        from tinker_cookbook.renderers import TrainOnWhat, get_renderer
        from tinker_cookbook.tokenizer_utils import get_tokenizer

        if not 0.0 <= effort <= 1.0:
            raise ValueError(f"effort must be in [0, 1], got {effort}")
        name = model_info.get_recommended_renderer_name(model_name)
        if name != "tml_v0":
            raise RuntimeError(
                f"expected renderer 'tml_v0' for {model_name}, got {name!r}. "
                f"Upgrade packages: pip install -U 'tinker>=0.40.1' 'tinker-cookbook>=0.7.1' 'tml-renderers>=0.5.0'"
            )
        tok = get_tokenizer(model_name)
        inner_tok = getattr(tok, "tml_tokenizer", tok)
        tok_cls = type(inner_tok).__name__
        if tok_cls != "H200kBaseChatTokenizer":
            raise RuntimeError(
                f"expected H200kBaseChatTokenizer for {model_name}, got {tok_cls!r} (adapter {type(tok).__name__!r}). "
                f"tinker-cookbook < 0.7.1 / tml-renderers < 0.5.0 silently fall back to O200kBaseChatTokenizer "
                f"for Inkling-2-Mini! Upgrade: pip install -U 'tinker>=0.40.1' 'tinker-cookbook>=0.7.1' 'tml-renderers>=0.5.0'"
            )
        self.model_name = model_name
        self.effort = float(effort)
        self.train_on_what = TrainOnWhat.ALL_ASSISTANT_MESSAGES
        self.tokenizer = tok
        self.renderer = get_renderer(name, tok)
        if not self.renderer.has_extension_property:
            raise RuntimeError("tml_v0 renderer lost has_extension_property; check tml-renderers version")
        self.provenance = {
            "model_name": model_name,
            "renderer": name,
            "renderer_class": type(self.renderer).__name__,
            "tokenizer_class": tok_cls,
            "effort": self.effort,
            "train_on_what": self.train_on_what.value,
            "has_extension_property": True,
            "tinker_version": getattr(tinker, "__version__", "unknown"),
            "tinker_cookbook_version": getattr(tinker_cookbook, "__version__", "unknown"),
            "tml_renderers_version": _meta.version("tml-renderers"),
        }

    def conversation(self, messages, tools=None):
        """System prompt (if any), then zero-loss tool declaration (if any), then the rest."""
        has_system = bool(messages) and messages[0]["role"] == "system"
        prefix = self.renderer.create_conversation_prefix_with_tools(
            tool_specs(tools), system_prompt=messages[0]["content"] if has_system else "")
        return prefix + [to_render_message(m) for m in (messages[1:] if has_system else messages)]

    def supervised_example(self, messages, tools=None):
        return self.renderer.build_supervised_example(
            self.conversation(messages, tools), self.train_on_what, effort=self.effort)

    def render(self, messages, tools=None):
        """Return (token_ids: list[int], loss_mask: list[int]) for one normalized row."""
        model_input, weights = self.supervised_example(messages, tools)
        ids = model_input.to_ints()
        mask = [1 if float(w) > 0.0 else 0 for w in weights.tolist()]
        if len(ids) != len(mask):
            raise RuntimeError(f"renderer returned {len(ids)} ids and {len(mask)} weights")
        return ids, mask

    def datum(self, messages, max_len, tools=None):
        """Build a supervised training Datum; never silently truncates."""
        from tinker_cookbook.supervised.common import datum_from_model_input_weights

        model_input, weights = self.supervised_example(messages, tools)
        if model_input.length > max_len:
            raise ValueError(f"rendered row has {model_input.length} tokens > {max_len}")
        if not any(float(w) > 0.0 for w in weights[1:].tolist()):
            raise ValueError("rendered row has no loss tokens")
        return datum_from_model_input_weights(model_input, weights, max_length=None, reduction="mean")

    def generation_prompt(self, messages, tools=None):
        """Build a ModelInput prompt ending at an open assistant turn (for sampling)."""
        return self.renderer.build_generation_prompt(self.conversation(messages, tools), effort=self.effort)


# ----------------------------------------------------------------- small I/O helpers
def load_dotenv(start=None):
    """Load KEY=VALUE pairs from cwd/.env or SKILL_ROOT/.env without overriding shell env."""
    candidates = [Path(start or Path.cwd()).resolve() / ".env", SKILL_ROOT / ".env"]
    for env_file in candidates:
        if env_file.is_file():
            for raw in env_file.read_text().splitlines():
                line = raw.strip()
                if not line or line.startswith("#") or "=" not in line:
                    continue
                k, _, v = line.partition("=")
                k = k.removeprefix("export ").strip()
                os.environ.setdefault(k, v.strip().strip("'\""))
            return env_file
    return None


def sha256_file(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def dataset_paths(prefix):
    p = str(prefix)
    for suf in (".train.jsonl", ".val.jsonl", ".report.json", ".manifest.json"):
        if p.endswith(suf):
            p = p[: -len(suf)]
            break
    return {
        "prefix": p,
        "train": Path(f"{p}.train.jsonl"),
        "val": Path(f"{p}.val.jsonl"),
        "report": Path(f"{p}.report.json"),
        "manifest": Path(f"{p}.manifest.json"),
    }


def read_jsonl(path):
    with Path(path).open(encoding="utf-8") as f:
        for line_no, line in enumerate(f, 1):
            if line.strip():
                yield line_no, json.loads(line)


def write_jsonl(path, rows):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp = tempfile.mkstemp(dir=path.parent, prefix=path.name, suffix=".tmp")
    with os.fdopen(fd, "w", encoding="utf-8") as f:
        for r in rows:
            f.write(json.dumps(r, ensure_ascii=False) + "\n")
    os.replace(tmp, path)


def write_json(path, obj):
    Path(path).parent.mkdir(parents=True, exist_ok=True)
    Path(path).write_text(json.dumps(obj, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
