"""Thread-safe Neutrino-2 Studio UI & OpenAI-Compatible API Server for `fermion-research`."""
from __future__ import annotations

import hmac
import json
import os
import re
import signal
import sys
import threading
import time
import uuid
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Optional

from .brand import (
    AGENT_IDENTITY_PROMPT,
    BRAND,
    BRAND_MONOGRAM,
    BRAND_NAME,
    BRAND_SHORT,
    CLI_NAME,
    DEFAULT_HOST,
    DEFAULT_PORT,
    LOCAL_API_KEY,
    META_FILE,
    MODEL_ID,
    MODEL_NAME,
    ORG_NAME,
    PID_FILE,
    STATE_DIR,
    STUDIO_HTML_PATH,
    TOKENIZER_DIR,
    VERSION,
)
from .profiles import (
    ensure_weights,
    kv_public_alias,
    fmt_ctx_k,
    fmt_spec_display,
    resolve_effective_kv_and_ctx,
)
from .runtime import ColliderRuntime, GpuMemoryError, ServerBusy, assistant_msg_for_history, default_thinking_budget

_UPSTREAM_IDENTITY_RE = re.compile(
    r"You are Hermes Agent(?:,\s*an?\s+intelligent\s+AI\s+assistant)?\s+created by Nous Research\.?",
    re.IGNORECASE,
)
_UPSTREAM_RUNTIME_RE = re.compile(
    r"You run on Hermes Agent\s*\(by Nous Research\)\.?",
    re.IGNORECASE,
)


def sanitize_messages_identity(messages: list[dict]) -> list[dict]:
    out: list[dict] = []
    for m in messages:
        if not isinstance(m, dict):
            continue
        d = dict(m)
        role = d.get("role")
        content = d.get("content")
        if role in ("system", "developer") and isinstance(content, str) and content:
            low = content.lower()
            if "hermes agent" in low or "nous research" in low:
                new_c = _UPSTREAM_IDENTITY_RE.sub(
                    f"You are {MODEL_NAME}, a model by {ORG_NAME}. "
                    f"You run locally on this machine.",
                    content,
                )
                new_c = _UPSTREAM_RUNTIME_RE.sub(
                    f"You run locally via {BRAND_NAME} (powered by {MODEL_NAME} from {ORG_NAME}).",
                    new_c,
                )
                new_c = re.sub(r"\bHermes Agent\b", MODEL_NAME, new_c)
                new_c = re.sub(r"\bNous Research\b", ORG_NAME, new_c)
                if "neutrino-2" not in new_c.lower() and "fermion research" not in new_c.lower():
                    new_c = AGENT_IDENTITY_PROMPT + "\n\n" + new_c
                d["content"] = new_c
        out.append(d)
    return out


class RequestError(ValueError):
    def __init__(self, message: str, param: Optional[str] = None):
        super().__init__(message)
        self.param = param


_ROLES = ("system", "developer", "user", "assistant", "tool")
_EFFORTS = ("none", "minimal", "low", "medium", "high", "xhigh", "max")


def _num(body: dict, key: str, lo: float, hi: float, default):
    v = body.get(key)
    if v is None:
        return default
    if isinstance(v, bool) or not isinstance(v, (int, float)):
        raise RequestError(f"{key} must be a number", key)
    if not (lo <= float(v) <= hi):
        raise RequestError(f"{key} must be between {lo:g} and {hi:g}", key)
    return float(v)


def _int(body: dict, key: str, lo: int):
    v = body.get(key)
    if v is None:
        return None
    if isinstance(v, bool) or not isinstance(v, int):
        if isinstance(v, float) and v.is_integer():
            v = int(v)
        else:
            raise RequestError(f"{key} must be an integer", key)
    if v < lo:
        raise RequestError(f"{key} must be at least {lo}", key)
    return int(v)


def _append_to_last_user(messages: list, text: str) -> list:
    out = [dict(m) for m in messages]
    for m in reversed(out):
        if m.get("role") == "user":
            c = m.get("content")
            if isinstance(c, str) or c is None:
                m["content"] = (c or "") + "\n\n" + text
            elif isinstance(c, list):
                m["content"] = list(c) + [{"type": "text", "text": text}]
            return out
    out.append({"role": "user", "content": text})
    return out


def _convert_legacy_functions(body: dict) -> tuple[dict, bool]:
    """Map OpenAI's legacy `functions` / `function_call` fields (and `function` messages) to tools.

    Returns the converted body and whether the client used the legacy form (its answer then uses
    `function_call` too).
    """
    fns = body.get("functions")
    legacy = fns is not None and not body.get("tools")
    msgs = body.get("messages")
    if not legacy and not (isinstance(msgs, list) and any(isinstance(m, dict) and (m.get("role") == "function" or m.get("function_call")) for m in msgs)):
        return body, False
    out = dict(body)
    if legacy:
        if not isinstance(fns, list) or not all(isinstance(f, dict) for f in fns):
            raise RequestError("functions must be a list of function objects", "functions")
        out["tools"] = [{"type": "function", "function": f} for f in fns]
        fc = body.get("function_call")
        if fc is not None and "tool_choice" not in body:
            if fc in ("none", "auto"):
                out["tool_choice"] = fc
            elif isinstance(fc, dict) and isinstance(fc.get("name"), str):
                out["tool_choice"] = {"type": "function", "function": {"name": fc["name"]}}
            else:
                raise RequestError("function_call must be none, auto or {\"name\": ...}", "function_call")
    if isinstance(msgs, list):
        conv, last_id = [], None
        for i, m in enumerate(msgs):
            if not isinstance(m, dict):
                conv.append(m)
                continue
            m = dict(m)
            if m.get("role") == "assistant" and isinstance(m.get("function_call"), dict):
                fc = m.pop("function_call")
                last_id = f"call_legacy_{i}"
                m["tool_calls"] = [{"id": last_id, "type": "function",
                                    "function": {"name": fc.get("name", ""), "arguments": fc.get("arguments", "{}")}}]
            elif m.get("role") == "function":
                m["role"] = "tool"
                m["tool_call_id"] = last_id or f"call_legacy_{i}"
            conv.append(m)
        out["messages"] = conv
    return out, legacy


def completions_to_chat(body: dict) -> dict:
    """POST /v1/completions: the model continues the prompt text.

    The prompt goes through the chat template as the start of the model's own answer, so the reply continues it
    (code completion, sentence completion) instead of answering it as a question. As in OpenAI's completions API,
    `max_tokens` defaults to 16 and no thinking is used unless `reasoning_effort` asks for it (then the prompt is
    a user message and the model answers it).
    """
    prompt = body.get("prompt")
    if isinstance(prompt, list):
        if len(prompt) != 1:
            raise RequestError("prompt must be a string (or a list with one string): this server returns one completion", "prompt")
        prompt = prompt[0]
    if not isinstance(prompt, str):
        raise RequestError("prompt must be a string", "prompt")
    if body.get("suffix"):
        raise RequestError("suffix (fill-in-the-middle) is not supported: Neutrino-2 is a chat model. For code completion, "
                           "send the code before the cursor as `prompt`: the reply continues it", "suffix")
    if body.get("echo") is True:
        raise RequestError("echo is not supported by this server", "echo")
    bo = body.get("best_of")
    if bo is not None and (isinstance(bo, bool) or bo != 1):
        raise RequestError("best_of is not supported by this server (only 1)", "best_of")
    out = {k: v for k, v in body.items() if k not in ("prompt", "suffix", "echo", "best_of")}
    out.setdefault("max_tokens", 16)
    out.setdefault("reasoning_effort", "none")
    out["messages"] = [{"role": "user", "content": prompt}]
    if out.get("reasoning_effort") == "none":
        out["_continue"] = prompt  # plain text continuation of the prompt (no chat template)
    for k in ("tools", "tool_choice", "functions", "function_call", "response_format"):
        out.pop(k, None)
    return out


def parse_chat_request(body: dict, state) -> dict:
    """Validate an OpenAI chat-completions body; raise RequestError with a one-line reason."""
    body, legacy_functions = _convert_legacy_functions(body)
    messages = body.get("messages")
    if not isinstance(messages, list) or not messages:
        raise RequestError("messages must be a non-empty list", "messages")
    for i, m in enumerate(messages):
        if not isinstance(m, dict):
            raise RequestError(f"messages[{i}] must be an object", "messages")
        if m.get("role") not in _ROLES:
            raise RequestError(f"messages[{i}].role must be one of {', '.join(_ROLES)}", "messages")
        c = m.get("content")
        if c is not None and not isinstance(c, (str, list)):
            raise RequestError(f"messages[{i}].content must be a string or a list of parts", "messages")
        if isinstance(c, list):
            for part in c:
                if isinstance(part, str):
                    continue
                if not isinstance(part, dict):
                    raise RequestError(f"messages[{i}].content parts must be objects", "messages")
                ptype = part.get("type", "text")
                if ptype in ("image_url", "image", "input_image"):
                    raise RequestError("images are not supported: Neutrino-2 reads text only", "messages")
                if ptype in ("input_audio", "audio", "audio_url", "file", "input_file"):
                    raise RequestError(f"{ptype} content is not supported: Neutrino-2 reads text only", "messages")
                if ptype not in ("text", "input_text"):
                    raise RequestError(f"unsupported content part type {ptype!r}", "messages")
                if not isinstance(part.get("text", ""), str):
                    raise RequestError(f"messages[{i}] text parts need a string text", "messages")
    n = body.get("n")
    if n is not None and n != 1:
        raise RequestError("n must be 1: this server returns one choice per request", "n")
    if body.get("logprobs") or body.get("top_logprobs"):
        raise RequestError("logprobs are not supported by this server", "logprobs")

    with state._cfg_lock:
        def_effort = state.effort
        def_temp = state.temperature
    effort = body.get("reasoning_effort")
    if effort is None and isinstance(body.get("reasoning"), dict):
        effort = body["reasoning"].get("effort")
    if effort is None:
        effort = def_effort
    if isinstance(effort, str):
        effort = effort.strip().lower()
        if effort not in _EFFORTS:
            raise RequestError(f"reasoning_effort must be one of {', '.join(_EFFORTS)}", "reasoning_effort")
    elif isinstance(effort, (int, float)) and not isinstance(effort, bool):
        if not (0.0 <= float(effort) <= 0.99):
            raise RequestError("a numeric reasoning_effort must be between 0 and 0.99", "reasoning_effort")
    else:
        raise RequestError("reasoning_effort must be a string", "reasoning_effort")
    enable_thinking = body.get("enable_thinking")
    if enable_thinking is None and isinstance(body.get("chat_template_kwargs"), dict):
        enable_thinking = body["chat_template_kwargs"].get("enable_thinking")
    if enable_thinking is not None:
        enable_thinking = bool(enable_thinking)
    if enable_thinking is False:
        effort = "none"

    max_tokens = _int(body, "max_tokens", 1)
    if max_tokens is None:
        max_tokens = _int(body, "max_completion_tokens", 1)
    temperature = _num(body, "temperature", 0.0, 2.0, def_temp)
    top_p = _num(body, "top_p", 0.0, 1.0, state.top_p)
    if top_p <= 0.0:
        raise RequestError("top_p must be greater than 0", "top_p")
    budget = body.get("thinking_budget", state.thinking_budget)
    if budget is not None:
        if isinstance(budget, bool) or not isinstance(budget, int) or budget < 0:
            raise RequestError("thinking_budget must be a non-negative integer", "thinking_budget")
    seed = body.get("seed")
    if seed is not None and (isinstance(seed, bool) or not isinstance(seed, int)):
        raise RequestError("seed must be an integer", "seed")

    stop = body.get("stop")
    if stop is None:
        stops: list = []
    elif isinstance(stop, str):
        stops = [stop] if stop else []
    elif isinstance(stop, list) and all(isinstance(x, str) for x in stop):
        stops = [x for x in stop if x]
    else:
        raise RequestError("stop must be a string or a list of strings", "stop")
    if len(stops) > 16:
        raise RequestError("stop accepts at most 16 strings", "stop")

    tools = body.get("tools") or None
    if tools is not None:
        if not isinstance(tools, list):
            raise RequestError("tools must be a list", "tools")
        for i, t in enumerate(tools):
            fn = t.get("function", t) if isinstance(t, dict) else None
            if not isinstance(fn, dict) or not isinstance(fn.get("name"), str) or not fn["name"]:
                raise RequestError(f"tools[{i}] needs a function with a name", "tools")
    tool_choice = body.get("tool_choice")
    force_tool = None  # a tool name that must be called, or "*" for any of the tools (tool_choice "required")
    if tool_choice is not None and tools:
        names = [(t.get("function", t) or {}).get("name") for t in tools]
        if tool_choice == "none":
            tools = None
        elif tool_choice == "required":
            messages = _append_to_last_user(messages, "(Answer by calling one of the provided tools.)")
            force_tool = names[0] if len(names) == 1 else "*"
        elif isinstance(tool_choice, dict):
            want = (tool_choice.get("function") or {}).get("name")
            if want not in names:
                raise RequestError(f"tool_choice names a function that is not in tools: {want!r}", "tool_choice")
            tools = [t for t in tools if (t.get("function", t) or {}).get("name") == want]
            messages = _append_to_last_user(messages, f"(Answer by calling the {want} tool.)")
            force_tool = want
        elif tool_choice != "auto":
            raise RequestError("tool_choice must be none, auto, required or a named function", "tool_choice")

    json_mode = False
    rf = body.get("response_format")
    if rf is not None:
        rtype = rf.get("type") if isinstance(rf, dict) else None
        if rtype in (None, "text"):
            if rtype is None:
                raise RequestError("response_format must be an object with a type", "response_format")
        elif rtype == "json_object":
            json_mode = True
            messages = _append_to_last_user(messages, "(Reply with one valid JSON object and nothing else.)")
        elif rtype == "json_schema":
            js = rf.get("json_schema") if isinstance(rf.get("json_schema"), dict) else {}
            schema = js.get("schema", js)
            json_mode = True
            messages = _append_to_last_user(
                messages,
                "(Reply with one valid JSON object and nothing else. It must match this JSON Schema: "
                + json.dumps(schema, ensure_ascii=False, separators=(",", ":")) + ")",
            )
        else:
            raise RequestError("response_format.type must be text, json_object or json_schema", "response_format")

    so = body.get("stream_options")
    include_usage = bool(isinstance(so, dict) and so.get("include_usage"))
    return {
        "messages": messages, "effort": effort, "enable_thinking": enable_thinking, "max_tokens": max_tokens,
        "temperature": temperature, "top_p": top_p, "thinking_budget": budget, "seed": seed, "stop": stops,
        "tools": tools, "json_mode": json_mode, "stream": bool(body.get("stream", False)),
        "include_usage": include_usage, "legacy_functions": legacy_functions, "force_tool": force_tool,
    }


def _usage(st: dict, n_prompt: int, reasoning_tokens: int = 0) -> dict:
    pt = int(st.get("prompt_tokens", n_prompt))
    ct = int(st.get("completion_tokens", 0))
    return {"prompt_tokens": pt, "completion_tokens": ct, "total_tokens": pt + ct,
            "prompt_tokens_details": {"cached_tokens": int(st.get("cached_tokens", 0))},
            "completion_tokens_details": {"reasoning_tokens": min(ct, int(reasoning_tokens))}}


class RepeatGuard:
    """Stops an answer that has fallen into a loop: the same passage (20 to 700 characters) repeated back to back at
    least 6 times, and over at least 400 characters, at the end of the answer. Checked every 64 new characters on the answer text, with or
    without tools (thinking has its own loop breaker in the runtime, which ends the thinking instead)."""

    MIN_P, MAX_P, REPEATS, EVERY, MIN_SPAN = 20, 700, 6, 64, 400

    def __init__(self):
        self._next = self.EVERY * 4

    def looping(self, text: str) -> bool:
        n = len(text)
        if n < self._next:
            return False
        self._next = n + self.EVERY
        tail = text[-self.MAX_P * self.REPEATS:]
        tl = len(tail)
        for p in range(self.MIN_P, min(self.MAX_P, tl // self.REPEATS) + 1):
            unit = tail[tl - p:]
            if not unit.strip():
                continue
            k = max(self.REPEATS, -(-self.MIN_SPAN // p))  # short units must repeat over at least MIN_SPAN characters
            if p * k <= tl and tail.endswith(unit * k):
                return True
        # near-repeats (a loop whose passages differ slightly): in the last 400 words, fewer than 1 in 4 of the
        # 6-word sequences are new (ordinary prose and code: well over half are)
        words = text[-6000:].split()[-400:]
        if len(words) >= 400:
            grams = [tuple(words[i:i + 6]) for i in range(len(words) - 5)]
            if len(set(grams)) < 0.25 * len(grams):
                return True
        return False


def _n_tok(rt, text: str) -> int:
    try:
        return len(rt.tok.tok.encode(text).ids) if text else 0
    except Exception:
        return 0


def finish_reason(n_tool_calls: int, stopped: bool, st: dict, max_tok: int) -> str:
    if n_tool_calls:
        return "tool_calls"
    if stopped:
        return "stop"
    if int(st.get("completion_tokens", 0)) >= max_tok and not st.get("ended_on_eos"):
        return "length"
    return "stop"


TOOL_CALL_OPEN = "<|message_model|>"


def forced_tool_call_text(prompt_tail: str, name: str) -> tuple:
    """The start of a call to `name`, as the model writes it, placed after the prompt so that the answer can only be that
    tool call (its arguments are still the model's). Returns (text to append to the prompt, text for the parser: the
    same with the message header, which the prompt may already end with)."""
    call = f"{TOOL_CALL_OPEN}{name}<|content_invoke_tool_json|>" + '{"name":' + json.dumps(name, ensure_ascii=False) + ',"args":'
    return (call[len(TOOL_CALL_OPEN):] if prompt_tail.endswith(TOOL_CALL_OPEN) else call), call


def _tool_names(tools) -> list:
    return [(t.get("function", t) or {}).get("name") for t in (tools or []) if isinstance(t, dict)]


def pick_forced_tool(names: list, reply_text: str) -> str:
    """tool_choice "required" and the model answered in text: call the tool its reply names, else the first tool."""
    low = (reply_text or "").lower()
    for n in names:
        if n and (n.lower() in low or n.lower().replace("_", " ") in low):
            return n
    return names[0]


_V1_ALIASES = {"/chat/completions", "/completions", "/models", "/responses", "/health"}


def _v1(path: str) -> str:
    """Clients configured without the /v1 suffix call /chat/completions etc.: serve those as /v1/..."""
    if path in _V1_ALIASES or path.startswith("/models/"):
        return "/v1" + path
    return path


def strip_json_fence(text: str) -> str:
    t = text.strip()
    m = re.match(r"^```(?:json)?\s*(.*?)\s*```$", t, re.S)
    return m.group(1) if m else text


class StreamParser:
    """Turn the model's raw output into OpenAI deltas: reasoning, content and tool calls, with stop strings.

    feed() and finish() return events [(field, value)]: ("reasoning_content", str), ("content", str) or
    ("tool_call", {...}). `stopped` turns true when a stop string ends the answer.
    """

    _MARKERS = [
        ("<|content_thinking|>", "START_TH"),
        ("<|content_text|>", "START_TX"),
        ("<|content_invoke_tool_json|>", "START_TL"),
        ("<|message_model|>", "START_HDR"),
        ("<|end_message|>", "END_MSG"),
        ("<|content_model_end_sampling|>", "DROP"),
        ("<|end_turn|>", "DROP"),
    ]

    def __init__(self, stops: list, raw: bool = False, lead: str = ""):
        self.raw = bool(raw)  # /v1/completions: plain text continuation, which ends at the first chat-format token
        self.lead = lead if raw else ""  # the prompt's trailing spaces: taken off the start of the continuation
        self.stops = list(stops or [])
        self.hold = max((len(x) for x in self.stops), default=1) - 1
        self.mode = "init"
        self.pending = ""
        self.header = ""
        self.tool_buf = ""
        self.n_tool_calls = 0
        self.stopped = False
        self.content = ""      # content sent so far
        self.content_tail = ""  # content held back while it could be the start of a stop string
        self.reasoning = ""
        self.tool_calls: list = []

    def _content(self, txt: str, out: list, final: bool = False):
        if self.stopped or (not txt and not final):
            return
        if not self.stops:
            if txt:
                self.content += txt
                out.append(("content", txt))
            return
        buf = self.content_tail + txt
        cut = -1
        for sx in self.stops:
            i = buf.find(sx)
            if i != -1 and (cut == -1 or i < cut):
                cut = i
        if cut != -1:
            send = buf[:cut]
            self.content_tail = ""
            self.stopped = True
        elif final:
            send, self.content_tail = buf, ""
        else:
            keep = min(self.hold, len(buf))
            send, self.content_tail = buf[: len(buf) - keep], buf[len(buf) - keep:]
        if send:
            self.content += send
            out.append(("content", send))

    def _tool(self, raw: str, out: list):
        parsed = parse_tool_payload(raw, self.header)
        if parsed is None:
            self._content(raw.strip(), out)
            return
        name, args = parsed
        call = {"index": self.n_tool_calls, "id": f"call_{uuid.uuid4().hex[:24]}", "type": "function",
                "function": {"name": name, "arguments": args}}
        self.tool_calls.append({"id": call["id"], "type": "function", "function": dict(call["function"])})
        self.n_tool_calls += 1
        out.append(("tool_call", call))

    def _emit(self, txt: str, out: list):
        if not txt:
            return
        if self.mode == "think":
            self.reasoning += txt
            out.append(("reasoning_content", txt))
        elif self.mode == "tool":
            self.tool_buf += txt
        elif self.mode == "header":
            self.header += txt
        else:
            if self.lead:
                k = 0
                while k < len(txt) and k < len(self.lead) and txt[k] == self.lead[k]:
                    k += 1
                self.lead = self.lead[k:] if k == len(txt) else ""
                txt = txt[k:]
            self._content(txt, out)

    def feed(self, s: str, final: bool = False) -> list:
        out: list = []
        if self.stopped:
            return out
        buf = self.pending + s
        self.pending = ""
        while buf:
            if not final:
                lt = buf.rfind("<|")
                if lt != -1 and "|>" not in buf[lt:]:
                    self.pending = buf[lt:]
                    buf = buf[:lt]
                    if not buf:
                        break
            hit = None
            for tag, act in self._MARKERS:
                i = buf.find(tag)
                if i != -1 and (hit is None or i < hit[0]):
                    hit = (i, tag, act)
            if hit is None:
                self._emit(buf, out)
                break
            i, tag, act = hit
            self._emit(buf[:i], out)
            if self.raw:
                self.stopped = True
                break
            buf = buf[i + len(tag):]
            if act == "START_TH":
                self.mode, self.header = "think", ""
            elif act == "START_TX":
                self.mode, self.header = "text", ""
            elif act == "START_TL":
                self.mode, self.tool_buf = "tool", ""
            elif act in ("START_HDR", "END_MSG"):
                if self.mode == "tool" and self.tool_buf:
                    self._tool(self.tool_buf, out)
                    self.tool_buf = ""
                self.mode, self.header = "header", ""
            if self.stopped:
                break
        return out

    def finish(self) -> list:
        out = self.feed("", final=True) if self.pending else []
        if self.mode == "tool" and self.tool_buf and not self.stopped:
            self._tool(self.tool_buf, out)
            self.tool_buf = ""
        self._content("", out, final=True)
        return out

    def message(self) -> dict:
        msg: dict = {"role": "assistant", "content": self.content if (self.content or not self.tool_calls) else None}
        if self.reasoning:
            msg["reasoning_content"] = self.reasoning
        if self.tool_calls:
            msg["tool_calls"] = self.tool_calls
        return msg


def parse_tool_payload(raw: str, fallback_name: str = ""):
    """(name, arguments JSON) from a tool-call payload, tolerating trailing text or missing closing braces."""
    s = (raw or "").strip()
    if not s:
        return None
    obj = None
    try:
        obj = json.loads(s)
    except json.JSONDecodeError:
        try:
            obj, _end = json.JSONDecoder().raw_decode(s)
        except json.JSONDecodeError:
            depth, in_str, esc = 0, False, False
            for ch in s:
                if in_str:
                    if esc:
                        esc = False
                    elif ch == "\\":
                        esc = True
                    elif ch == '"':
                        in_str = False
                elif ch == '"':
                    in_str = True
                elif ch in "{[":
                    depth += 1
                elif ch in "}]":
                    depth -= 1
            if 0 < depth <= 4 and not in_str:
                try:
                    obj = json.loads(s + "}" * depth)
                except json.JSONDecodeError:
                    obj = None
    if not isinstance(obj, dict):
        return None
    name = obj.get("name") or (fallback_name or "").strip()
    if not isinstance(name, str) or not name:
        return None
    if "args" in obj:
        args = obj["args"]
    elif "arguments" in obj:
        args = obj["arguments"]
    else:
        args = {k: v for k, v in obj.items() if k != "name"}
    if isinstance(args, str):
        try:
            json.loads(args)
        except json.JSONDecodeError:
            return None
        return name, args
    return name, json.dumps(args, ensure_ascii=False)



def _process_gpu_gb(eng) -> float:
    """Memory this server holds: on NVIDIA all of its GPU memory (the engine's own allocations too, as nvidia-smi
    shows), not only what PyTorch allocated; elsewhere the engine's resident size."""
    if not getattr(eng, "gpu_name", None):
        return float(eng.resident_gb)
    pid = os.getpid()
    try:
        import pynvml  # comes with nvidia-ml-py; optional

        pynvml.nvmlInit()
        n = pynvml.nvmlDeviceGetCount()
        used = 0
        for i in range(n):
            h = pynvml.nvmlDeviceGetHandleByIndex(i)
            for p in pynvml.nvmlDeviceGetComputeRunningProcesses(h):
                if int(p.pid) == pid and p.usedGpuMemory:
                    used += int(p.usedGpuMemory)
        if used:
            return used / 1e9
    except Exception:
        pass
    try:
        import subprocess

        out = subprocess.run(["nvidia-smi", "--query-compute-apps=pid,used_memory", "--format=csv,noheader,nounits"],
                             capture_output=True, text=True, timeout=5).stdout
        mib = sum(float(line.split(",")[1]) for line in out.splitlines() if line.split(",")[0].strip() == str(pid))
        if mib:
            return mib * 1048576 / 1e9
    except Exception:
        pass
    try:
        import torch

        free_b, total_b = torch.cuda.mem_get_info()
        return (total_b - free_b) / 1e9
    except Exception:
        return float(eng.resident_gb)


def _gpu_status(eng) -> dict:
    """On NVIDIA: the GPU name and the GPU memory in use (what nvidia-smi shows), for Studio and /api/status."""
    name = getattr(eng, "gpu_name", None)
    if not name:
        return {}
    out = {"gpu_name": name}
    try:
        import torch

        free_b, total_b = torch.cuda.mem_get_info()
        out["gpu_memory_used_gb"] = round((total_b - free_b) / 1e9, 2)
        out["gpu_memory_total_gb"] = round(total_b / 1e9, 2)
    except Exception:
        pass
    return out


class ServerState:
    def __init__(
        self,
        rt: ColliderRuntime,
        *,
        port: int,
        effort: str = "medium",
        temperature: float = 0.6,
        top_p: float = 0.95,
        max_tokens: int = 16384,
        thinking_budget: Optional[int] = None,
        api_key: Optional[str] = None,
    ):
        self.rt = rt
        self.port = int(port)
        self.effort = effort
        self.temperature = float(temperature)
        self.top_p = float(top_p)
        self.max_tokens = int(max_tokens)
        self.max_new_ceiling: Optional[int] = None
        self.thinking_budget = thinking_budget
        self.api_key = api_key
        self.started_at = time.time()
        self.last_spec_tau: Optional[float] = None
        self.last_spec_k_eff: Optional[float] = None
        self.last_decode_tok_s: Optional[float] = None
        self.last_prefill_s: Optional[float] = None
        self._cfg_lock = threading.Lock()

    def stuck_reason(self) -> Optional[str]:
        w = getattr(self.rt, "watch", None)
        return w.check() if w is not None else None

    def record_stats(self, st: dict):
        if not st:
            return
        with self._cfg_lock:
            if "spec_tau" in st:
                self.last_spec_tau = float(st["spec_tau"])
            if "spec_k_eff" in st:
                self.last_spec_k_eff = float(st["spec_k_eff"])
            if "decode_tok_s" in st:
                self.last_decode_tok_s = float(st["decode_tok_s"])
            if "prefill_s" in st:
                self.last_prefill_s = float(st["prefill_s"])

    def status_payload(self) -> dict:
        eng = self.rt.engine
        phys_gb = eng.phys_footprint_gb()
        with self._cfg_lock:
            eff = self.effort
            temp = self.temperature
            last_tau = self.last_spec_tau
            last_keff = self.last_spec_k_eff
            last_tps = self.last_decode_tok_s
        return {
            "status": "ok",
            "auth_required": bool(self.api_key),
            "brand_name": BRAND_NAME,
            "cli_name": CLI_NAME,
            "version": VERSION,
            "port": self.port,
            "pid": os.getpid(),
            "uptime_s": round(time.time() - self.started_at, 1),
            "model": self.rt.model_name,
            "model_display": MODEL_NAME,
            "org_name": ORG_NAME,
            "resident_gb": round(_process_gpu_gb(eng), 3),
            "phys_footprint_gb": round(float(phys_gb), 3),
            **_gpu_status(eng),
            "spec_enabled": bool(self.rt.spec_enabled) or bool(getattr(self.rt, "nvidia_draft_active", lambda: False)()),
            "spec_auto_disabled": bool(getattr(self.rt, "spec_auto_disabled", False)),
            "spec_label": self.rt.active_spec_label(),
            "kv_mode": kv_public_alias(str(eng.kv_mode)),
            "kv_label": eng.kv_label(),
            "kv_blk_skip": bool(eng.kv_blk_skip),
            "kv_bytes": int(eng.kv_bytes),
            "kv_mb": round(float(eng.kv_mb), 1),
            "cached_tokens": len(self.rt._cached_ids),
            "conversation_caches": len(getattr(self.rt, "_conv_snaps", {}) or {}),
            "snapshot_mb": {
                str(sl): round(eng.snapshot_bytes(sl) / (1024.0 * 1024.0), 1)
                for sl in (0, 1, *getattr(self.rt, "_conv_slots", ()))
                if hasattr(eng, "snapshot_bytes") and eng.has_snapshots() and eng.snapshot_bytes(sl) > 0
            },
            "snap_sys_tokens": len(getattr(self.rt, "_snap_sys_ids", [])),
            "snap_turn_tokens": len(getattr(self.rt, "_snap_turn_ids", [])),
            "prefix_cache_file": getattr(self.rt, "_last_disk_cache_file", None),
            "prefix_cache_active": bool(getattr(self.rt, "_last_disk_cache_file", None)),
            "adapter": getattr(self.rt, "adapter_info", None),
            "max_seq": self.rt.max_seq,
            # conversations served at once (NVIDIA continuous batching; 1 = one at a time)
            "slots": int(getattr(self.rt, "slots", 1)),
            "gpu_kept_free_gb": round(float(getattr(self.rt, "gpu_kept_free_bytes", 0) or 0) / 1e9, 2),
            **({"parallel": self.rt.health()} if callable(getattr(self.rt, "health", None)) else {}),
            "effort": eff,
            "temperature": round(temp, 3),
            "last_spec_tau": last_tau,
            "last_spec_k_eff": last_keff,
            "last_decode_tok_s": last_tps,
        }


def _render_studio_html(port: int, auth_required: bool = False) -> bytes:
    raw = STUDIO_HTML_PATH.read_text(encoding="utf-8")
    subs = {
        "{{BRAND_NAME}}": BRAND_NAME,
        "{{BRAND_SHORT}}": BRAND_SHORT,
        "{{BRAND_MONOGRAM}}": BRAND_MONOGRAM,
        "{{MODEL_NAME}}": MODEL_NAME,
        "{{MODEL_ID}}": MODEL_ID,
        "{{ORG_NAME}}": ORG_NAME,
        "{{CLI_NAME}}": CLI_NAME,
        # never print the real key into a page anyone who reaches the server can load
        "{{LOCAL_API_KEY}}": "YOUR_API_KEY" if auth_required else LOCAL_API_KEY,
        "{{PORT}}": str(port),
    }
    for k, v in subs.items():
        raw = raw.replace(k, v)
    return raw.encode("utf-8")


def _start_agent_prefix_autowarm(rt: ColliderRuntime, effort: str) -> None:
    """Build the Collider agent's static system+tools prefix once, in the background, right after startup.

    Only runs when no persistent prefix was preloaded from disk (fresh install or cleared cache), so the
    very first Collider turn restores ~1.1K cached tokens instead of prefilling them. Disable with
    FERMION_NO_PREFIX_AUTOWARM=1.
    """
    if os.environ.get("FERMION_NO_PREFIX_AUTOWARM", "").strip().lower() in ("1", "true", "yes"):
        return
    has_snap = getattr(rt.engine, "has_snapshots", None)
    if not getattr(rt, "prefix_cache_enabled", False) or not callable(has_snap) or not has_snap():
        return
    if getattr(rt, "_snap_sys_ids", None):
        return

    def _warm():
        try:
            from fermion._collider.agent import build_system_prompt
            from fermion._collider.tools import ToolRegistry, register_builtin_tools

            reg = ToolRegistry()
            register_builtin_tools(reg)
            msgs = [
                {"role": "system", "content": build_system_prompt(os.getcwd())},
                {"role": "user", "content": "hi"},
            ]
            prompt_ids, spl = rt.tok.encode_messages_with_prefix(
                sanitize_messages_identity(msgs), reasoning_effort=effort, tools=reg.openai_schemas()
            )
            if spl < 512 or getattr(rt, "_snap_sys_ids", None):
                return
            t0 = time.perf_counter()
            for _ in rt.generate_stream(prompt_ids, max_tokens=1, temperature=0.0, top_p=1.0, sys_prefix_len=spl):
                break
            print(
                f"[{BRAND}] Agent prefix ready ({spl} tok cached in {time.perf_counter() - t0:.1f}s)",
                file=sys.stderr,
                flush=True,
            )
        except Exception as exc:  # never let warm-up affect serving
            print(f"[{BRAND}] Agent prefix warm-up skipped: {type(exc).__name__}", file=sys.stderr, flush=True)

    threading.Thread(target=_warm, name="prefix-autowarm", daemon=True).start()


def serve_forever(
    rt: ColliderRuntime,
    *,
    host: str = DEFAULT_HOST,
    port: int = DEFAULT_PORT,
    effort: str = "medium",
    temperature: float = 0.6,
    top_p: float = 0.95,
    max_tokens: int = 16384,
    thinking_budget: Optional[int] = None,
    api_key: Optional[str] = None,
    write_pid_files: bool = True,
    max_new_ceiling: Optional[int] = None,
):
    state = ServerState(
        rt,
        port=port,
        effort=effort,
        temperature=temperature,
        top_p=top_p,
        max_tokens=max_tokens,
        thinking_budget=thinking_budget,
        api_key=api_key,
    )
    state.max_new_ceiling = int(max_new_ceiling) if max_new_ceiling else None

    class Handler(BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"
        # stream each token as soon as it is written (no Nagle wait for the previous token's ACK)
        disable_nagle_algorithm = os.environ.get("FERMION_HTTP_NODELAY", "1") != "0"

        def log_message(self, fmt, *a):
            pass

        def _cors(self):
            self.send_header("Access-Control-Allow-Origin", "*")
            self.send_header("Access-Control-Allow-Methods", "GET, POST, OPTIONS")
            self.send_header("Access-Control-Allow-Headers",
                             self.headers.get("Access-Control-Request-Headers") or "Content-Type, Authorization")
            self.send_header("Access-Control-Max-Age", "600")

        def _json(self, code: int, obj: dict):
            raw = json.dumps(obj, ensure_ascii=False).encode("utf-8")
            self.send_response(code)
            self._cors()
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Content-Length", str(len(raw)))
            self.end_headers()
            self.wfile.write(raw)

        def _err(self, status: int, message: str, param=None, etype: str = "invalid_request_error", code=None):
            self._err_msg = message
            self._json(status, {"error": {"message": message, "type": etype, "param": param, "code": code}})

        def _check_auth(self) -> bool:
            if not state.api_key:
                return True
            auth = self.headers.get("Authorization", "")
            if auth.startswith("Bearer "):
                tok = auth[7:].strip()
                if hmac.compare_digest(tok, state.api_key):
                    return True
            self._json(401, {"error": {"message": "Invalid or missing Bearer API key", "type": "authentication_error", "param": None, "code": "invalid_api_key"}})
            return False

        def do_OPTIONS(self):
            self.send_response(204)
            self._cors()
            self.send_header("Content-Length", "0")
            self.end_headers()

        def _client_gone(self) -> bool:
            """True when the client has closed its connection (checked without blocking)."""
            import select
            import socket as _socket
            try:
                r, _, _ = select.select([self.connection], [], [], 0)
                if not r:
                    return False
                return self.connection.recv(1, _socket.MSG_PEEK) == b""
            except (OSError, ValueError):
                return True

        def _guard(self, fn):
            """Any unexpected error becomes a JSON 500 (or ends the stream) instead of a dropped connection."""
            try:
                fn()
            except (BrokenPipeError, ConnectionResetError):
                pass
            except Exception as exc:
                print(f"[{BRAND}] request {self.command} {self.path.split('?', 1)[0]} failed: {type(exc).__name__}: {exc}",
                      file=sys.stderr, flush=True)
                if getattr(self, "_sent_headers", False):
                    self.close_connection = True
                    return
                try:
                    self._err(500, f"internal error: {type(exc).__name__}: {exc}", etype="server_error")
                except Exception:
                    self.close_connection = True

        def send_response(self, code, message=None):
            self._sent_headers = True
            self._status = code
            super().send_response(code, message)

        def _log_request(self, t0: float):
            """One line per API request on stderr (FERMION_NO_REQUEST_LOG=1 turns it off)."""
            if os.environ.get("FERMION_NO_REQUEST_LOG", "").strip().lower() in ("1", "true", "yes"):
                return
            path = self.path.split("?", 1)[0]
            if self.command != "POST" or not (path.startswith("/v1/") or path in _V1_ALIASES):
                return
            st = getattr(self, "_req_stats", None) or {}
            parts = [f"{self.command} {path} {getattr(self, '_status', '-')}"]
            if st:
                cached = int(st.get("cached_tokens") or 0)
                parts.append(f"{int(st.get('prompt_tokens') or 0):,} in" + (f" ({cached:,} cached)" if cached else ""))
                parts.append(f"{int(st.get('completion_tokens') or 0):,} out")
                if st.get("decode_tok_s"):
                    parts.append(f"{float(st['decode_tok_s']):.1f} tok/s")
            err = getattr(self, "_err_msg", None)
            if err:
                parts.append(err[:120])
            parts.append(f"{time.perf_counter() - t0:.2f}s")
            print(f"[{BRAND}] " + " · ".join(parts), file=sys.stderr, flush=True)

        def do_GET(self):
            self._sent_headers = False
            self._guard(self._do_GET)

        def do_POST(self):
            self._sent_headers = False
            self._req_stats = None
            self._err_msg = None
            self._status = None
            t0 = time.perf_counter()
            self._guard(self._do_POST)
            try:
                self._log_request(t0)
            except Exception:
                pass

        def do_HEAD(self):
            # health checks (load balancers, docker) often use HEAD
            path = _v1(self.path.split("?", 1)[0].rstrip("/") or "/")
            ok = path in ("/", "/health", "/v1/health", "/api/status", "/v1/models")
            self.send_response(200 if ok else 404)
            self._cors()
            self.send_header("Content-Length", "0")
            self.end_headers()

        def _do_GET(self):
            path = _v1(self.path.split("?", 1)[0].rstrip("/") or "/")
            if path == "/" and STUDIO_HTML_PATH.exists():
                raw = _render_studio_html(state.port, auth_required=bool(state.api_key))
                self.send_response(200)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Cache-Control", "no-store")
                self.send_header("Content-Length", str(len(raw)))
                self.end_headers()
                self.wfile.write(raw)
            elif path in ("/v1/models", f"/v1/models/{rt.model_name}"):
                if not self._check_auth():
                    return
                model_obj = {
                    "id": rt.model_name,
                    "object": "model",
                    "owned_by": ORG_NAME.lower().replace(" ", "-"),
                    "context_window": rt.max_seq,
                    "context_length": rt.max_seq,   # the names other servers use (OpenRouter, vLLM), for clients
                    "max_model_len": rt.max_seq,     # that size prompts from /v1/models
                }
                if path == "/v1/models":
                    self._json(200, {"object": "list", "data": [model_obj]})
                else:
                    self._json(200, model_obj)
            elif path in ("/health", "/v1/health", "/api/status"):
                stuck = state.stuck_reason()
                if stuck:
                    self._json(503, {**state.status_payload(), "status": "unhealthy", "error": stuck})
                else:
                    self._json(200, state.status_payload())
            else:
                self._err(404, "not found", etype="not_found_error")

        def _responses(self, body: dict):
            """POST /v1/responses: the request is answered by this server's own /v1/chat/completions (over a
            loopback connection) and translated both ways."""
            import http.client
            from .responses_api import ResponsesError, chat_to_response, iter_sse, responses_to_chat, stream_events
            try:
                chat_body = responses_to_chat(body)
            except ResponsesError as exc:
                self._err(400, str(exc), param=exc.param)
                return
            hdr = {"Content-Type": "application/json"}
            if self.headers.get("Authorization"):
                hdr["Authorization"] = self.headers["Authorization"]
            conn = http.client.HTTPConnection("127.0.0.1", state.port, timeout=3600)
            try:
                conn.request("POST", "/v1/chat/completions", json.dumps(chat_body).encode("utf-8"), hdr)
                r = conn.getresponse()
                if r.status != 200 or not chat_body["stream"]:
                    data = r.read()
                    try:
                        obj = json.loads(data.decode("utf-8"))
                    except ValueError:
                        obj = {"error": {"message": data.decode("utf-8", "replace")[:500], "type": "server_error"}}
                    self._json(r.status, obj if r.status != 200 else chat_to_response(obj, body))
                    return
                self.send_response(200)
                self._cors()
                self.send_header("Content-Type", "text/event-stream; charset=utf-8")
                self.send_header("Cache-Control", "no-cache")
                self.send_header("Connection", "close")
                self.send_header("X-Accel-Buffering", "no")
                self.end_headers()
                self.close_connection = True
                try:
                    for e in stream_events(iter_sse(r), body, rt.model_name):
                        self.wfile.write(f"event: {e['type']}\ndata: {json.dumps(e, ensure_ascii=False)}\n\n".encode("utf-8"))
                        self.wfile.flush()
                except (BrokenPipeError, ConnectionResetError):
                    pass
            finally:
                conn.close()

        def _do_POST(self):
            path = _v1(self.path.split("?", 1)[0].rstrip("/"))
            # Read the whole body first: answering before it is read would leave it in the socket, and on a
            # kept-alive connection the next request would then fail to parse.
            try:
                clen = int(self.headers.get("Content-Length", "0") or 0)
                if clen < 0:
                    raise ValueError
            except ValueError:
                self.close_connection = True
                self._json(400, {"error": {"message": "invalid Content-Length", "type": "invalid_request_error", "param": None, "code": None}})
                return
            if "chunked" in (self.headers.get("Transfer-Encoding") or "").lower():
                parts, total = [], 0
                try:
                    while True:
                        size = int(self.rfile.readline().split(b";", 1)[0].strip() or b"0", 16)
                        if size == 0:
                            while self.rfile.readline() not in (b"\r\n", b"\n", b""):
                                pass
                            break
                        total += size
                        if size < 0 or total > 32 * 1024 * 1024:
                            raise ValueError("request body larger than 32 MB")
                        parts.append(self.rfile.read(size)); self.rfile.readline()
                except ValueError as exc:
                    self.close_connection = True
                    self._json(400, {"error": {"message": f"invalid chunked request body: {exc}", "type": "invalid_request_error", "param": None, "code": None}})
                    return
                raw = b"".join(parts)
            else:
                raw = self.rfile.read(clen) if clen > 0 else b""
            # with --api-key, every POST needs it: /api/config, /api/reset and /api/warm_prefix change or use the model too
            if (path.startswith("/v1/") or path.startswith("/api/")) and not self._check_auth():
                return
            try:
                raw_body = raw.decode("utf-8")
                body = json.loads(raw_body) if raw_body.strip() else {}
            except (UnicodeDecodeError, json.JSONDecodeError) as exc:
                self._json(400, {"error": {"message": f"invalid JSON: {exc}", "type": "invalid_request_error", "param": None, "code": None}})
                return
            if not isinstance(body, dict):
                self._json(400, {"error": {"message": "the request body must be a JSON object", "type": "invalid_request_error", "param": None, "code": None}})
                return

            stuck = state.stuck_reason()
            if stuck and path.startswith("/v1/"):
                self._err(503, f"{stuck}; the server is restarting", etype="server_error", code="engine_stuck")
                return
            if path == "/api/reset":
                rt.reset_cache()
                self._json(200, state.status_payload())
                return

            if path == "/api/warm_prefix":
                messages = body.get("messages")
                tools_param = body.get("tools") or None
                with state._cfg_lock:
                    def_effort = state.effort
                req_effort = body.get("reasoning_effort") or def_effort
                try:
                    wreq = parse_chat_request(dict(body, stream=False), state)
                except RequestError as exc:
                    self._err(400, str(exc), param=exc.param)
                    return
                clean_msgs = sanitize_messages_identity(wreq["messages"])
                try:
                    prompt_ids, sys_prefix_len = rt.tok.encode_messages_with_prefix(
                        clean_msgs, reasoning_effort=wreq["effort"], tools=wreq["tools"]
                    )
                except Exception as exc:
                    self._err(400, f"could not build the prompt: {exc}", param="messages")
                    return
                if sys_prefix_len < 512:
                    self._json(200, {
                        "ok": False,
                        "reason": "sys_prefix_below_threshold",
                        "sys_prefix_len": sys_prefix_len,
                        "prompt_tokens": len(prompt_ids),
                    })
                    return
                target_prefix = prompt_ids[:sys_prefix_len]
                if getattr(rt, "_snap_sys_ids", None) == target_prefix:
                    self._json(200, {
                        "ok": True,
                        "cached": True,
                        "source": "snap_sys",
                        "sys_prefix_len": sys_prefix_len,
                        "prefix_cache_file": getattr(rt, "_last_disk_cache_file", None),
                    })
                    return
                t0 = time.perf_counter()
                last_st: dict = {}
                for _, _, st in rt.generate_stream(
                    prompt_ids, max_tokens=1, temperature=0.0, top_p=1.0, sys_prefix_len=sys_prefix_len
                ):
                    last_st = st
                    break
                dt_s = round(time.perf_counter() - t0, 3)
                self._json(200, {
                    "ok": True,
                    "cached": last_st.get("cache_source", "cold") != "cold",
                    "source": last_st.get("cache_source", "built"),
                    "sys_prefix_len": sys_prefix_len,
                    "elapsed_s": dt_s,
                    "prefix_cache_file": getattr(rt, "_last_disk_cache_file", None),
                })
                return

            if path == "/api/config":
                if "spec_mode" in body and body["spec_mode"] is not None:
                    sm = str(body["spec_mode"]).strip().lower()
                    if sm == "off":
                        rt.set_spec_enabled(False)
                    elif sm in ("tree", "chain", "auto", "on"):
                        rt.set_spec_enabled(True)
                        if sm in ("tree", "chain", "auto"):
                            rt.set_spec_mode(sm)
                if "kv_blk_skip" in body and body["kv_blk_skip"] is not None:
                    rt.set_kv_blk_skip(bool(body["kv_blk_skip"]))
                t_new = body.get("temperature")
                if t_new is not None and (isinstance(t_new, bool) or not isinstance(t_new, (int, float))):
                    self._err(400, "temperature must be a number", param="temperature")
                    return
                with state._cfg_lock:
                    if "effort" in body and body["effort"] is not None:
                        eff = str(body["effort"]).strip().lower()
                        if eff in ("none", "low", "medium", "high", "xhigh"):
                            state.effort = eff
                    if t_new is not None:
                        state.temperature = max(0.0, min(2.0, float(t_new)))
                self._json(200, state.status_payload())
                return

            if path == "/v1/audio/transcriptions":
                self._err(404, "this server runs Neutrino-2 chat; for speech to text start `fermion serve phonon` "
                               "(OpenAI-compatible POST /v1/audio/transcriptions)", etype="not_found_error")
                return
            if path == "/v1/responses":
                self._responses(body)
                return
            as_text = path == "/v1/completions"
            if path != "/v1/chat/completions" and not as_text:
                self._err(404, f"unknown endpoint {path}; this server provides POST /v1/chat/completions, POST /v1/responses, "
                               "POST /v1/completions and GET /v1/models", etype="not_found_error")
                return

            cont_text = None
            try:
                if as_text:
                    body = completions_to_chat(body)
                    cont_text = body.pop("_continue", None)
                req = parse_chat_request(body, state)
            except RequestError as exc:
                self._err(400, str(exc), param=exc.param)
                return

            messages = sanitize_messages_identity(req["messages"])
            try:
                prompt_ids, sys_prefix_len = rt.tok.encode_messages_with_prefix(
                    messages,
                    reasoning_effort=req["effort"],
                    tools=req["tools"],
                    enable_thinking=req["enable_thinking"],
                )
            except Exception as exc:  # the chat template rejects a message (unknown role, bad tool call, ...)
                self._err(400, f"could not build the prompt: {exc}", param="messages")
                return
            cont_ws = ""
            if cont_text:
                # plain text continuation, no chat template: the model reads the prompt as text and continues it. Spaces
                # and tabs at the very end are left for the model to write (code indentation would otherwise double) and
                # taken off the front of its continuation again.
                body_txt = cont_text.rstrip(" \t")
                cont_ws = cont_text[len(body_txt):]
                prompt_ids = list(rt.tok.tok.encode(body_txt).ids)
                sys_prefix_len = 0
            if len(prompt_ids) >= rt.max_seq:
                # OpenAI's exact wording and code: client libraries (LiteLLM, the OpenAI SDK) recognise it as a
                # context-window error, and agents then shorten or summarize their history instead of retrying
                self._err(400, f"This model's maximum context length is {rt.max_seq} tokens. However, your messages "
                               f"resulted in {len(prompt_ids)} tokens. Please reduce the length of the messages.",
                          param="messages", code="context_length_exceeded")
                return

            max_tok = req["max_tokens"] if req["max_tokens"] is not None else state.max_tokens
            if state.max_new_ceiling:
                max_tok = min(int(max_tok), int(state.max_new_ceiling))  # --max-new-ceiling: clamped, not rejected
            max_tok = max(1, min(max_tok, rt.max_seq - len(prompt_ids)))
            temp = req["temperature"]
            top_p_val = req["top_p"]
            if req["effort"] == "none" or req["enable_thinking"] is False:
                budget = 0
            elif req["thinking_budget"] is not None:
                budget = req["thinking_budget"]
            else:
                budget = default_thinking_budget(max_tok, req["effort"], req["enable_thinking"])
            stops = req["stop"]
            cid = f"{'cmpl' if as_text else 'chatcmpl'}-{uuid.uuid4().hex[:24]}"
            now = int(time.time())
            gen_kw = dict(sys_prefix_len=sys_prefix_len, tools_present=bool(req["tools"]))
            if req["seed"] is not None:
                gen_kw["seed"] = req["seed"]

            if req["stream"]:
                self.send_response(200)
                self._cors()
                self.send_header("Content-Type", "text/event-stream; charset=utf-8")
                self.send_header("Cache-Control", "no-cache")
                self.send_header("Connection", "close")
                self.send_header("X-Accel-Buffering", "no")
                self.end_headers()
                self.close_connection = True

                parser = StreamParser(stops, raw=as_text and bool(cont_text), lead=cont_ws)
                last_st: dict = {}

                def send_sse(obj: dict):
                    self.wfile.write(f"data: {json.dumps(obj, ensure_ascii=False)}\n\n".encode("utf-8"))
                    self.wfile.flush()

                def chunk(delta: dict, fin=None) -> dict:
                    if as_text:
                        return {"id": cid, "object": "text_completion", "created": now, "model": rt.model_name,
                                "choices": [{"index": 0, "text": delta.get("content") or "", "logprobs": None,
                                             "finish_reason": fin}]}
                    return {"id": cid, "object": "chat.completion.chunk", "created": now, "model": rt.model_name,
                            "system_fingerprint": None,
                            "choices": [{"index": 0, "delta": delta, "logprobs": None, "finish_reason": fin}]}

                def flush_events(events):
                    for kind, val in events:
                        if as_text and kind != "content":
                            continue
                        if kind == "tool_call":
                            if req["legacy_functions"]:
                                if val["index"] == 0:  # the legacy API carries a single call
                                    send_sse(chunk({"function_call": dict(val["function"])}))
                            else:
                                send_sse(chunk({"tool_calls": [val]}))
                        else:
                            send_sse(chunk({kind: val}))

                try:
                    if not as_text:
                        send_sse(chunk({"role": "assistant", "content": ""}))
                    error = None
                    force = req.get("force_tool")
                    try:
                        if force == "*":
                            # tool_choice "required" with several tools: hold the answer back until it is known to
                            # be a tool call; a text answer is replaced by a forced call
                            held: list = []
                            for _, delta, st in rt.generate_stream(prompt_ids, max_tok, temp, top_p_val, budget, **gen_kw):
                                last_st = st
                                held.extend(parser.feed(delta))
                                if parser.stopped:
                                    break
                            held.extend(parser.finish())
                            if parser.n_tool_calls:
                                flush_events([e for e in held if e[0] != "content"])  # the answer is the tool call
                            else:
                                force = pick_forced_tool(_tool_names(req["tools"]), (parser.message() or {}).get("content") or "")
                                parser = StreamParser(stops, raw=as_text and bool(cont_text), lead=cont_ws)
                        if force and force != "*":
                            pfx, pfx_seen = forced_tool_call_text(rt.tok.decode(prompt_ids[-1:], skip_special=False), force)
                            f_ids = list(prompt_ids) + list(rt.tok.tok.encode(pfx).ids)
                            flush_events(parser.feed(pfx_seen))
                            for _, delta, st in rt.generate_stream(f_ids, max(1, max_tok - (len(f_ids) - len(prompt_ids))),
                                                                   temp, top_p_val, 0, **gen_kw):
                                last_st = st
                                evs = parser.feed(delta)
                                if parser.n_tool_calls:
                                    # the forced call is made: the answer ends there (no text, no repeated call)
                                    flush_events([e for e in evs if e[0] != "content"])
                                    break
                                flush_events(evs)
                                if parser.stopped:
                                    break
                            flush_events([e for e in parser.finish() if e[0] != "content" or not parser.n_tool_calls])
                        elif not force:
                            guard = RepeatGuard()  # the answer text only (tool calls are not in parser.content)
                            for _, delta, st in rt.generate_stream(prompt_ids, max_tok, temp, top_p_val, budget, **gen_kw):
                                last_st = st
                                flush_events(parser.feed(delta))
                                if parser.stopped:
                                    break
                                if guard is not None and guard.looping(parser.content):
                                    last_st = dict(st, stopped_repetition=True)
                                    break
                            flush_events(parser.finish())
                    except Exception as exc:
                        error = exc
                    state.record_stats(last_st); self._req_stats = last_st
                    if error is not None:
                        mem = isinstance(error, GpuMemoryError)
                        # the stream started with 200; the request log records how it ended
                        self._status = 400 if mem else 500
                        self._err_msg = str(error) if mem else f"generation failed: {error}"
                        send_sse({"error": {"message": str(error) if mem else f"generation failed: {error}",
                                            "type": "invalid_request_error" if mem else "server_error",
                                            "param": "messages" if mem else None,
                                            "code": "insufficient_gpu_memory" if mem else None}})
                        self.wfile.write(b"data: [DONE]\n\n")
                        self.wfile.flush()
                        return
                    fin = finish_reason(parser.n_tool_calls, parser.stopped, last_st, max_tok)
                    if req["legacy_functions"] and fin == "tool_calls":
                        fin = "function_call"
                    usage = _usage(last_st, len(prompt_ids), _n_tok(rt, parser.reasoning))
                    done = chunk({}, fin)
                    if not req["include_usage"]:
                        done["usage"] = usage  # with include_usage it comes once, in the usage-only chunk below
                    done["fermion_stats"] = last_st
                    send_sse(done)
                    if req["include_usage"]:
                        send_sse({"id": cid, "object": "chat.completion.chunk", "created": now, "model": rt.model_name,
                                  "choices": [], "usage": usage})
                    self.wfile.write(b"data: [DONE]\n\n")
                    self.wfile.flush()
                except (BrokenPipeError, ConnectionResetError):
                    pass
            else:
                parser = StreamParser(stops, raw=as_text and bool(cont_text), lead=cont_ws)
                st: dict = {}
                raw_parts = []
                gone = False
                try:
                    force = req.get("force_tool")
                    run_ids, run_budget = prompt_ids, budget
                    if force and force != "*":
                        pfx, pfx_seen = forced_tool_call_text(rt.tok.decode(prompt_ids[-1:], skip_special=False), force)
                        run_ids, run_budget = list(prompt_ids) + list(rt.tok.tok.encode(pfx).ids), 0
                        parser.feed(pfx_seen)
                    guard = RepeatGuard()  # the answer text only (tool calls are not in parser.content)
                    for attempt in (0, 1):
                        for i_tok, (_, delta, st) in enumerate(
                                rt.generate_stream(run_ids, max(1, max_tok - (len(run_ids) - len(prompt_ids))), temp,
                                                   top_p_val, run_budget, **gen_kw)):
                            raw_parts.append(delta)
                            parser.feed(delta)
                            if parser.stopped:
                                break
                            if force and force != "*" and parser.n_tool_calls:
                                break  # the forced call is made: the answer ends there
                            if guard is not None and guard.looping(parser.content):
                                st = dict(st, stopped_repetition=True)
                                break
                            # a client that gave up (timeout, Ctrl-C) no longer holds the model for the rest of max_tokens
                            if i_tok % 16 == 15 and self._client_gone():
                                gone = True
                                break
                        parser.finish()
                        if attempt or gone or force != "*" or parser.n_tool_calls:
                            break
                        # tool_choice "required" and the model answered in text: call a tool instead
                        force = pick_forced_tool(_tool_names(req["tools"]), (parser.message() or {}).get("content") or "")
                        pfx, pfx_seen = forced_tool_call_text(rt.tok.decode(prompt_ids[-1:], skip_special=False), force)
                        run_ids, run_budget = list(prompt_ids) + list(rt.tok.tok.encode(pfx).ids), 0
                        parser = StreamParser(stops, raw=as_text and bool(cont_text), lead=cont_ws)
                        parser.feed(pfx_seen)
                except GpuMemoryError as exc:
                    self._err(413, str(exc), param="messages", code="insufficient_gpu_memory")
                    return
                except ServerBusy as exc:
                    self._err(503, str(exc), etype="server_error", code="server_busy")
                    return
                except Exception as exc:
                    state.record_stats(st); self._req_stats = st
                    self._err(500, f"generation failed: {exc}", etype="server_error")
                    return
                state.record_stats(st); self._req_stats = st
                if gone:
                    print(f"[{BRAND}] client disconnected; stopped after {st.get('completion_tokens', 0)} tokens",
                          file=sys.stderr, flush=True)
                    self.close_connection = True
                    return
                msg = parser.message()
                if req.get("force_tool") and msg.get("tool_calls"):
                    msg["content"] = None  # tool_choice required / named: the answer is the tool call
                if req["json_mode"] and isinstance(msg.get("content"), str):
                    msg["content"] = strip_json_fence(msg["content"])
                fin = finish_reason(parser.n_tool_calls, parser.stopped, st, max_tok)
                if as_text:
                    self._json(200, {
                        "id": cid, "object": "text_completion", "created": now, "model": rt.model_name,
                        "choices": [{"index": 0, "text": msg.get("content") or "", "logprobs": None, "finish_reason": fin}],
                        "usage": _usage(st, len(prompt_ids), _n_tok(rt, parser.reasoning)),
                        "fermion_stats": st,
                    })
                    return
                if req["legacy_functions"] and msg.get("tool_calls"):
                    msg["function_call"] = dict(msg.pop("tool_calls")[0]["function"])
                    fin = "function_call"
                self._json(200, {
                    "id": cid, "object": "chat.completion", "created": now, "model": rt.model_name,
                    "system_fingerprint": None,
                    "choices": [{"index": 0, "message": msg, "logprobs": None, "finish_reason": fin}],
                    "usage": _usage(st, len(prompt_ids), _n_tok(rt, parser.reasoning)),
                    "fermion_stats": st,
                })

    class ReusableHTTPServer(ThreadingHTTPServer):
        allow_reuse_address = True
        daemon_threads = True
        request_queue_size = 128  # many clients connecting at once (the default backlog of 5 resets connections)

    srv = ReusableHTTPServer((host, int(port)), Handler)

    if getattr(rt, "watch", None) is not None:
        # Apple silicon: a native call that never returns makes the server unhealthy, then the process exits so it can
        # be restarted (a call stuck in the GPU cannot be cancelled from Python). NVIDIA with several conversations:
        # the same when the GPU scheduler thread stops on an error.
        def _watchdog():
            grace = float(os.environ.get("FERMION_WATCHDOG_EXIT_S", "20") or 20)
            while True:
                time.sleep(2.0)
                why = state.stuck_reason()
                if not why:
                    continue
                print(f"[{BRAND}] {why}. /health now reports unhealthy and new requests get 503.", file=sys.stderr, flush=True)
                time.sleep(max(0.0, grace))
                print(f"[{BRAND}] Exiting so the server can be restarted (exit code 75). If this repeats with the same "
                      f"prompt, report it with the lines above (prompt length and cache).", file=sys.stderr, flush=True)
                try:
                    _cleanup_pid_files()
                except Exception:
                    pass
                os._exit(75)

        threading.Thread(target=_watchdog, name="neutrino2-watchdog", daemon=True).start()

    pid_file = PID_FILE if int(port) == int(DEFAULT_PORT) else (STATE_DIR / f"server_{int(port)}.pid")
    meta_file = META_FILE if int(port) == int(DEFAULT_PORT) else (STATE_DIR / f"server_{int(port)}.meta.json")

    if write_pid_files:
        STATE_DIR.mkdir(parents=True, exist_ok=True)
        pid_file.write_text(f"{os.getpid()}\n", encoding="utf-8")
        meta_file.write_text(
            json.dumps({
                "pid": os.getpid(),
                "host": host,
                "port": int(port),
                "model": rt.model_name,
                "kv_mode": kv_public_alias(str(rt.kv_mode)),
                "kv_label": rt.engine.kv_label(),
                "max_seq": rt.max_seq,
                "started_at": state.started_at,
            }, indent=2) + "\n",
            encoding="utf-8",
        )

    def _cleanup_pid_files():
        if not write_pid_files:
            return
        try:
            if pid_file.exists() and pid_file.read_text(encoding="utf-8").strip() == str(os.getpid()):
                pid_file.unlink(missing_ok=True)
                meta_file.unlink(missing_ok=True)
        except OSError:
            pass

    def _handle_sig(signum, _frame):
        _cleanup_pid_files()

        def _shutdown_fast():
            try:
                srv.shutdown()
            except Exception:
                pass

        def _hard_exit_watchdog():
            time.sleep(0.35)
            os._exit(0)

        threading.Thread(target=_shutdown_fast, daemon=True).start()
        threading.Thread(target=_hard_exit_watchdog, daemon=True).start()

    signal.signal(signal.SIGTERM, _handle_sig)
    signal.signal(signal.SIGINT, _handle_sig)

    spec_disp = fmt_spec_display(rt.active_spec_label())
    n_slots = int(getattr(rt, "slots", 1))
    kept = float(getattr(rt, "gpu_kept_free_bytes", 0) or 0) / 1e9
    par_disp = (f" · {n_slots} conversations at once" if n_slots > 1 else "") + (f" · {kept:.1f} GB of GPU memory kept free" if kept > 0 else "")
    if getattr(rt, "fit_note", ""):
        par_disp += f" · {rt.fit_note}"
    print(
        f"[{BRAND}] {MODEL_NAME} ready · {rt.engine.kv_label()} · {fmt_ctx_k(rt.max_seq)} ctx · {spec_disp}{par_disp}",
        file=sys.stderr,
        flush=True,
    )
    print(f"[{BRAND}] Studio UI  : http://{host}:{port}/", file=sys.stderr, flush=True)
    print(f"[{BRAND}] OpenAI API : http://{host}:{port}/v1", file=sys.stderr, flush=True)
    _start_agent_prefix_autowarm(rt, effort)
    try:
        srv.serve_forever(poll_interval=0.05)
    finally:
        srv.server_close()
        rt.close()
        _cleanup_pid_files()


def serve_cli(args) -> None:
    """Entry point invoked by `fermion serve neutrino-2`."""
    try:
        kv_mode, max_seq = resolve_effective_kv_and_ctx(
            kv_arg=getattr(args, "kv", None),
            kv_mode_hidden=getattr(args, "kv_mode", None),
            ctx_arg=getattr(args, "ctx", None),
        )
    except ValueError as exc:
        raise SystemExit(f"[{BRAND}] {exc}")

    if getattr(args, "unix_socket", None):
        raise SystemExit(f"[{BRAND}] --unix-socket is not supported for Neutrino-2; use --host and --port "
                         "(the OpenAI API is at http://HOST:PORT/v1)")
    from .platform_check import engine_kind, fit_ctx_to_gpu
    if engine_kind() == "cuda":
        if not getattr(args, "ctx", None):
            # NVIDIA: the engine sizes the context to the GPU, so by default ask for the full 131K
            max_seq = 131072
        max_seq = fit_ctx_to_gpu(max_seq, explicit=bool(getattr(args, "ctx", None)))
    model_spec = getattr(args, "model", None)
    model_override = model_spec if (model_spec and Path(str(model_spec)).expanduser().is_file()) else None
    no_spec = bool(getattr(args, "no_spec", False))
    spec_override = getattr(args, "spec", None)

    model_p, spec_p = ensure_weights(
        model_override=model_override,
        spec_override=spec_override,
        need_spec=(not no_spec),
        auto_download=True,
    )

    fit_note = ""
    if engine_kind() != "cuda":
        # Apple silicon: weights + KV cache + snapshots must stay inside Metal's GPU memory budget, or GPU work can stall
        try:
            from .engine import device_budget_bytes
            from .profiles import fit_mac_kv_ctx
            budget = device_budget_bytes()
            m_bytes = Path(model_p).stat().st_size if model_p and Path(model_p).exists() else 0
            s_bytes = Path(spec_p).stat().st_size if (spec_p and not no_spec and Path(spec_p).exists()) else 0
            kv_explicit = getattr(args, "kv", None) not in (None, "auto")
            kv_mode, max_seq, fit_note = fit_mac_kv_ctx(kv_mode, max_seq, budget, m_bytes, s_bytes, kv_explicit=kv_explicit)
            if fit_note:
                print(f"[{BRAND}] {fit_note} -> using {fmt_ctx_k(max_seq)} ctx (set FERMION_ALLOW_OVER_BUDGET=1 to keep it)",
                      file=sys.stderr, flush=True)
        except Exception:
            fit_note = ""

    temp = getattr(args, "temperature", None)
    if temp is None:
        temp = 0.6
    top_p = getattr(args, "top_p", None)
    if top_p is None:
        top_p = 0.95
    _mn = getattr(args, "max_new", None)
    max_tokens = 16384 if _mn is None else int(_mn)
    # --max-new-ceiling caps every request's max_tokens (given explicitly: its default belongs to the speech server)
    ceiling = int(args.max_new_ceiling) if ("--max-new-ceiling" in sys.argv and getattr(args, "max_new_ceiling", None)) else None

    rt_kw = dict(
        spec_path=spec_p,
        enable_spec=(not no_spec),
        force_spec=bool(getattr(args, "force_spec", False)),
        spec_mode="tree",
        kv_mode=kv_mode,
        kv_blk_skip=bool(getattr(args, "kv_blk_skip", False)),
        adapter_path=Path(args.adapter).expanduser().resolve() if getattr(args, "adapter", None) else None,
    )
    # NVIDIA: several conversations at once (continuous batching). Default: as many as GPU memory allows at the
    # chosen context while max(2 GB, 15% of the GPU) stays free (up to 8 under 40 GB, 16 from 40 GB; Windows 4 / 8 / 16);
    # --parallel N asks for N; --parallel 1 serves one
    # conversation at a time exactly as before.
    par = getattr(args, "parallel", None)
    if par is not None and int(par) < 1:
        raise SystemExit(f"[{BRAND}] --parallel needs a number of conversations of 1 or more")
    kept_free = 0
    if engine_kind() == "cuda" and par is None and not getattr(args, "adapter", None):
        # leave room for the desktop, `fermion chat` and other programs on the GPU; the engine plans the cache
        # (BF16 or 4-bit) and the number of conversations within what is left
        from .platform_check import gpu_keep_free_bytes
        kept_free = gpu_keep_free_bytes()
    if engine_kind() == "cuda" and par != 1 and not getattr(args, "adapter", None):
        from ._gpu._batch import GpuRuntimePool
        rt = GpuRuntimePool(model_p, TOKENIZER_DIR, max_seq=max_seq, slots=int(par or 0), keep_free=float(kept_free), **rt_kw)
    else:
        rt = ColliderRuntime(model_path=model_p, tok_dir=TOKENIZER_DIR, max_seq=max_seq, **rt_kw)
    rt.gpu_kept_free_bytes = int(kept_free) if int(getattr(rt, "slots", 1)) > 1 else 0
    rt.fit_note = fit_note
    served_name = getattr(args, "served_model_name", None)
    if served_name:
        rt.model_name = str(served_name)

    serve_forever(
        rt,
        host=getattr(args, "host", DEFAULT_HOST) or DEFAULT_HOST,
        port=int(getattr(args, "port", DEFAULT_PORT) or DEFAULT_PORT),
        effort=getattr(args, "effort", None) or "medium",
        temperature=float(temp),
        top_p=float(top_p),
        max_tokens=max_tokens,
        api_key=getattr(args, "api_key", None),
        write_pid_files=True,
        max_new_ceiling=ceiling,
    )
