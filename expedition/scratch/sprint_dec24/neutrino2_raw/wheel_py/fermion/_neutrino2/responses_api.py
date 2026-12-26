"""OpenAI Responses API (POST /v1/responses) as a translation over this server's chat completions.

The request becomes a chat request, the chat answer (or stream) becomes a Response object (or the Responses stream
events). Conversation state is not kept on the server: `previous_response_id` and `store: true` get a clear 400.
"""
from __future__ import annotations

import json
import time
import uuid
from typing import Any, Callable, Dict, Iterable, List, Optional


class ResponsesError(ValueError):
    def __init__(self, message: str, param: Optional[str] = None):
        super().__init__(message)
        self.param = param


def _text_of(content: Any) -> str:
    if content is None:
        return ""
    if isinstance(content, str):
        return content
    if isinstance(content, list):
        return "".join(p.get("text", "") for p in content if isinstance(p, dict)
                       and p.get("type") in ("input_text", "output_text", "text", "refusal"))
    raise ResponsesError("message content must be a string or a list of text parts", "input")


def responses_to_chat(body: dict) -> dict:
    if body.get("previous_response_id"):
        raise ResponsesError("previous_response_id is not supported: this server keeps no conversation state; "
                             "send the whole conversation in `input`", "previous_response_id")
    if body.get("store") is True:
        raise ResponsesError("store: true is not supported: this server keeps no responses; leave store unset or false",
                             "store")
    msgs: List[dict] = []
    if isinstance(body.get("instructions"), str) and body["instructions"]:
        msgs.append({"role": "system", "content": body["instructions"]})
    inp = body.get("input")
    if inp is None:
        raise ResponsesError("input is required", "input")
    items = [{"type": "message", "role": "user", "content": inp}] if isinstance(inp, str) else inp
    if not isinstance(items, list):
        raise ResponsesError("input must be a string or a list of items", "input")
    for it in items:
        if not isinstance(it, dict):
            raise ResponsesError("every input item must be an object", "input")
        t = it.get("type", "message")
        if t == "message":
            role = it.get("role", "user")
            if role not in ("user", "assistant", "system", "developer"):
                raise ResponsesError(f"unknown message role {role!r}", "input")
            msgs.append({"role": "system" if role == "developer" else role, "content": _text_of(it.get("content"))})
        elif t == "function_call":
            args = it.get("arguments", "{}")
            msgs.append({"role": "assistant", "content": None, "tool_calls": [
                {"id": it.get("call_id") or it.get("id") or f"call_{uuid.uuid4().hex[:24]}", "type": "function",
                 "function": {"name": it.get("name", ""), "arguments": args if isinstance(args, str) else json.dumps(args)}}]})
        elif t == "function_call_output":
            out = it.get("output", "")
            msgs.append({"role": "tool", "tool_call_id": it.get("call_id", ""),
                         "content": out if isinstance(out, str) else json.dumps(out)})
        elif t == "reasoning":
            continue  # earlier reasoning items: not sent back to the model
        else:
            raise ResponsesError(f"input items of type {t!r} are not supported", "input")
    # consecutive assistant tool calls belong to one assistant message
    merged: List[dict] = []
    for m in msgs:
        if (merged and m["role"] == "assistant" and m.get("tool_calls") and merged[-1]["role"] == "assistant"
                and merged[-1].get("tool_calls")):
            merged[-1]["tool_calls"].extend(m["tool_calls"])
        else:
            merged.append(m)
    out: Dict[str, Any] = {"model": body.get("model") or "neutrino-2", "messages": merged, "stream": bool(body.get("stream"))}
    tools = body.get("tools")
    if tools:
        fns = []
        for t in tools:
            if not isinstance(t, dict) or t.get("type") != "function":
                raise ResponsesError("only function tools are supported", "tools")
            fn = t.get("function") if isinstance(t.get("function"), dict) else t
            fns.append({"type": "function", "function": {k: fn[k] for k in ("name", "description", "parameters") if k in fn}})
        out["tools"] = fns
    tc = body.get("tool_choice")
    if isinstance(tc, dict) and tc.get("type") == "function":
        tc = {"type": "function", "function": {"name": tc.get("name") or (tc.get("function") or {}).get("name")}}
    if tc is not None:
        out["tool_choice"] = tc
    if body.get("max_output_tokens") is not None:
        out["max_tokens"] = body["max_output_tokens"]
    for k in ("temperature", "top_p", "seed"):
        if body.get(k) is not None:
            out[k] = body[k]
    r = body.get("reasoning")
    if isinstance(r, dict) and r.get("effort"):
        out["reasoning_effort"] = "none" if r["effort"] == "minimal" else r["effort"]
    fmt = (body.get("text") or {}).get("format") or {}
    if fmt.get("type") == "json_schema":
        out["response_format"] = {"type": "json_schema", "json_schema": {"name": fmt.get("name") or "output",
                                                                         "schema": fmt.get("schema") or {}}}
    elif fmt.get("type") == "json_object":
        out["response_format"] = {"type": "json_object"}
    if out["stream"]:
        out["stream_options"] = {"include_usage": True}
    return out


def _usage(u: Optional[dict], reasoning_tokens: int = 0) -> dict:
    u = u or {}
    it, ot = int(u.get("prompt_tokens", 0)), int(u.get("completion_tokens", 0))
    cached = int(((u.get("prompt_tokens_details") or {}).get("cached_tokens")) or 0)
    rt = int(((u.get("completion_tokens_details") or {}).get("reasoning_tokens")) or reasoning_tokens)
    return {"input_tokens": it, "input_tokens_details": {"cached_tokens": cached}, "output_tokens": ot,
            "output_tokens_details": {"reasoning_tokens": rt}, "total_tokens": it + ot}


def _base(rid: str, created: int, model: str, body: dict, status: str) -> dict:
    return {"id": rid, "object": "response", "created_at": created, "status": status, "model": model,
            "output": [], "parallel_tool_calls": True, "previous_response_id": None,
            "instructions": body.get("instructions"), "max_output_tokens": body.get("max_output_tokens"),
            "temperature": body.get("temperature"), "top_p": body.get("top_p"),
            "tool_choice": body.get("tool_choice", "auto"), "tools": body.get("tools") or [],
            "text": body.get("text") or {"format": {"type": "text"}}, "reasoning": body.get("reasoning") or {"effort": None},
            "store": False, "metadata": body.get("metadata") or {}, "error": None, "incomplete_details": None, "usage": None}


def _items_from_message(msg: dict) -> List[dict]:
    items = []
    if msg.get("reasoning_content"):
        items.append({"type": "reasoning", "id": f"rs_{uuid.uuid4().hex[:24]}",
                      "summary": [{"type": "summary_text", "text": msg["reasoning_content"]}]})
    for tc in msg.get("tool_calls") or []:
        items.append({"type": "function_call", "id": f"fc_{uuid.uuid4().hex[:24]}", "call_id": tc["id"],
                      "name": tc["function"]["name"], "arguments": tc["function"]["arguments"], "status": "completed"})
    if msg.get("content"):
        items.append({"type": "message", "id": f"msg_{uuid.uuid4().hex[:24]}", "status": "completed", "role": "assistant",
                      "content": [{"type": "output_text", "text": msg["content"], "annotations": []}]})
    return items


def chat_to_response(chat: dict, body: dict) -> dict:
    ch = (chat.get("choices") or [{}])[0]
    msg = ch.get("message") or {}
    resp = _base(f"resp_{uuid.uuid4().hex[:24]}", int(chat.get("created") or time.time()), chat.get("model") or "neutrino-2",
                 body, "completed")
    resp["output"] = _items_from_message(msg)
    if ch.get("finish_reason") == "length":
        resp["status"] = "incomplete"
        resp["incomplete_details"] = {"reason": "max_output_tokens"}
    resp["usage"] = _usage(chat.get("usage"))
    resp["output_text"] = msg.get("content") or ""
    return resp


def stream_events(chat_chunks: Iterable[dict], body: dict, model: str) -> Iterable[dict]:
    """Chat completion chunks -> Responses stream events (each a dict with "type")."""
    rid, created = f"resp_{uuid.uuid4().hex[:24]}", int(time.time())
    resp = _base(rid, created, model, body, "in_progress")
    seq = [0]

    def ev(kind: str, **kw) -> dict:
        d = {"type": kind, "sequence_number": seq[0], **kw}
        seq[0] += 1
        return d

    yield ev("response.created", response=dict(resp))
    yield ev("response.in_progress", response=dict(resp))
    output: List[dict] = []
    text_item: Optional[dict] = None
    text = ""
    reasoning = ""
    calls: Dict[int, dict] = {}
    usage = None
    finish = None
    r_item: Optional[dict] = None
    r_open = False

    def close_reasoning():
        nonlocal r_open
        if r_open:
            r_open = False
            oi = output.index(r_item)
            r_item["summary"] = [{"type": "summary_text", "text": reasoning}]
            yield ev("response.reasoning_summary_text.done", item_id=r_item["id"], output_index=oi, summary_index=0, text=reasoning)
            yield ev("response.reasoning_summary_part.done", item_id=r_item["id"], output_index=oi, summary_index=0,
                     part={"type": "summary_text", "text": reasoning})
            yield ev("response.output_item.done", output_index=oi, item=dict(r_item))

    for c in chat_chunks:
        if isinstance(c.get("error"), dict):
            resp["status"] = "failed"
            resp["error"] = {"code": c["error"].get("code") or "server_error", "message": c["error"].get("message") or ""}
            yield ev("response.failed", response=resp)
            return
        if c.get("usage"):
            usage = c["usage"]
        for choice in c.get("choices") or []:
            finish = choice.get("finish_reason") or finish
            d = choice.get("delta") or {}
            if d.get("reasoning_content"):
                if r_item is None:
                    r_item = {"type": "reasoning", "id": f"rs_{uuid.uuid4().hex[:24]}", "summary": []}
                    output.append(r_item)
                    r_open = True
                    yield ev("response.output_item.added", output_index=len(output) - 1, item=dict(r_item))
                    yield ev("response.reasoning_summary_part.added", item_id=r_item["id"], output_index=len(output) - 1,
                             summary_index=0, part={"type": "summary_text", "text": ""})
                reasoning += d["reasoning_content"]
                yield ev("response.reasoning_summary_text.delta", item_id=r_item["id"], output_index=output.index(r_item),
                         summary_index=0, delta=d["reasoning_content"])
            if (d.get("content") or d.get("tool_calls")) and r_open:
                yield from close_reasoning()
            if d.get("content"):
                if text_item is None:
                    text_item = {"type": "message", "id": f"msg_{uuid.uuid4().hex[:24]}", "status": "in_progress",
                                 "role": "assistant", "content": []}
                    output.append(text_item)
                    yield ev("response.output_item.added", output_index=len(output) - 1, item=dict(text_item))
                    yield ev("response.content_part.added", item_id=text_item["id"], output_index=len(output) - 1,
                             content_index=0, part={"type": "output_text", "text": "", "annotations": []})
                text += d["content"]
                yield ev("response.output_text.delta", item_id=text_item["id"], output_index=output.index(text_item),
                         content_index=0, delta=d["content"])
            for tc in d.get("tool_calls") or []:
                i = int(tc.get("index", 0))
                fn = tc.get("function") or {}
                if i not in calls:
                    item = {"type": "function_call", "id": f"fc_{uuid.uuid4().hex[:24]}", "call_id": tc.get("id") or "",
                            "name": fn.get("name") or "", "arguments": "", "status": "in_progress"}
                    calls[i] = item
                    output.append(item)
                    yield ev("response.output_item.added", output_index=len(output) - 1, item=dict(item))
                if fn.get("arguments"):
                    calls[i]["arguments"] += fn["arguments"]
                    yield ev("response.function_call_arguments.delta", item_id=calls[i]["id"],
                             output_index=output.index(calls[i]), delta=fn["arguments"])
    yield from close_reasoning()
    for item in output:
        oi = output.index(item)
        if item["type"] == "message":
            item["status"] = "completed"
            item["content"] = [{"type": "output_text", "text": text, "annotations": []}]
            yield ev("response.output_text.done", item_id=item["id"], output_index=oi, content_index=0, text=text)
            yield ev("response.content_part.done", item_id=item["id"], output_index=oi, content_index=0, part=item["content"][0])
            yield ev("response.output_item.done", output_index=oi, item=item)
        elif item["type"] == "function_call":
            item["status"] = "completed"
            yield ev("response.function_call_arguments.done", item_id=item["id"], output_index=oi, arguments=item["arguments"])
            yield ev("response.output_item.done", output_index=oi, item=item)
    resp["status"] = "incomplete" if finish == "length" else "completed"
    if finish == "length":
        resp["incomplete_details"] = {"reason": "max_output_tokens"}
    resp["output"] = output
    resp["usage"] = _usage(usage, 0)
    resp["output_text"] = text
    yield ev("response.incomplete" if finish == "length" else "response.completed", response=resp)


def iter_sse(lines: Iterable[bytes]) -> Iterable[dict]:
    """Parse an OpenAI SSE stream (data: lines) into objects; stops at [DONE]."""
    for raw in lines:
        line = raw.decode("utf-8", errors="replace").strip()
        if not line.startswith("data:"):
            continue
        data = line[5:].strip()
        if data == "[DONE]":
            return
        try:
            yield json.loads(data)
        except ValueError:
            continue
