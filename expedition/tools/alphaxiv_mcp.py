#!/usr/bin/env python3
"""Zero-leak stdlib Streamable-HTTP client for the alphaXiv MCP v1 endpoint.

Reads the Bearer API key strictly from a local file (default:
`ALPHAXIV_API_KEY_FILE` or `<expedition-root>/axiv.txt`),
strips any UTF-8 BOM/whitespace, and NEVER prints, logs, or echoes the key.
"""

from __future__ import annotations

import json
import os
import sys
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any

DEFAULT_ENDPOINT = "https://api.alphaxiv.org/mcp/v1"
DEFAULT_KEY_FILE = Path(__file__).resolve().parent.parent / "axiv.txt"
USER_AGENT = "aletheia-mcp-client/2.0.0"


class AlphaXivMCPError(RuntimeError):
    """Explicit fail-closed error (never stripped under python3 -O)."""


def _load_api_key(key_file: str | None = None) -> str:
    env_path = os.environ.get("ALPHAXIV_API_KEY_FILE")
    path = Path(key_file) if key_file else (Path(env_path) if env_path else DEFAULT_KEY_FILE)
    if not path.is_file():
        raise AlphaXivMCPError(f"KEY_FILE_MISSING: {path}")
    raw = path.read_text(encoding="utf-8-sig").strip()
    if len(raw) < 12 or any(ch.isspace() for ch in raw):
        raise AlphaXivMCPError("KEY_FORMAT_INVALID: key must be a non-empty single token")
    return raw


def _parse_mcp_response(content_type: str, raw: str) -> dict[str, Any]:
    if "text/event-stream" in content_type or raw.lstrip().startswith(("event:", "data:")):
        parsed: list[dict[str, Any]] = []
        for line in raw.splitlines():
            if line.startswith("data:"):
                payload = line[5:].strip()
                if payload:
                    try:
                        obj = json.loads(payload)
                        if isinstance(obj, dict):
                            parsed.append(obj)
                    except json.JSONDecodeError:
                        continue
        if parsed:
            return parsed[-1]
        raise AlphaXivMCPError(f"SSE_PARSE_FAILED: {raw[:240]}")
    try:
        obj = json.loads(raw)
    except json.JSONDecodeError as exc:
        raise AlphaXivMCPError(f"JSON_PARSE_FAILED: {exc}") from exc
    if not isinstance(obj, dict):
        raise AlphaXivMCPError("JSON_ROOT_NOT_OBJECT")
    return obj


class AlphaXivMCPClient:
    """Stateless/session-aware Streamable HTTP MCP v1.0.0 client."""

    def __init__(
        self,
        *,
        endpoint: str = DEFAULT_ENDPOINT,
        key_file: str | None = None,
        timeout: int = 60,
    ) -> None:
        self._endpoint = endpoint
        self._api_key = _load_api_key(key_file)
        self._timeout = timeout
        self._session_id: str | None = None
        self._req_id = 0

    def _post(self, payload: dict[str, Any]) -> tuple[int, dict[str, Any]]:
        data = json.dumps(payload).encode("utf-8")
        headers = {
            "Content-Type": "application/json",
            "Accept": "application/json, text/event-stream",
            "User-Agent": USER_AGENT,
            "Authorization": f"Bearer {self._api_key}",
        }
        if self._session_id:
            headers["Mcp-Session-Id"] = self._session_id
        req = urllib.request.Request(self._endpoint, data=data, headers=headers, method="POST")
        try:
            with urllib.request.urlopen(req, timeout=self._timeout) as resp:
                sid = resp.headers.get("Mcp-Session-Id") or resp.headers.get("mcp-session-id")
                if sid:
                    self._session_id = sid
                ctype = resp.headers.get("Content-Type", "")
                raw = resp.read().decode("utf-8", "replace")
                if not raw.strip():
                    return resp.status, {}
                return resp.status, _parse_mcp_response(ctype, raw)
        except urllib.error.HTTPError as exc:
            body = exc.read().decode("utf-8", "replace")[:400]
            raise AlphaXivMCPError(f"HTTP_{exc.code}: {body}") from exc
        except urllib.error.URLError as exc:
            raise AlphaXivMCPError(f"NETWORK_ERROR: {exc.reason}") from exc

    def initialize(self) -> dict[str, Any]:
        self._req_id += 1
        _, obj = self._post(
            {
                "jsonrpc": "2.0",
                "id": self._req_id,
                "method": "initialize",
                "params": {
                    "protocolVersion": "2025-03-26",
                    "capabilities": {},
                    "clientInfo": {"name": "aletheia-expedition", "version": "2.0.0"},
                },
            }
        )
        self._post({"jsonrpc": "2.0", "method": "notifications/initialized"})
        return obj.get("result", obj)

    def list_tools(self) -> list[dict[str, Any]]:
        self._req_id += 1
        _, obj = self._post({"jsonrpc": "2.0", "id": self._req_id, "method": "tools/list", "params": {}})
        tools = obj.get("result", {}).get("tools", [])
        if not isinstance(tools, list):
            raise AlphaXivMCPError("TOOLS_LIST_INVALID")
        return tools

    def call_tool(self, name: str, arguments: dict[str, Any] | None = None) -> Any:
        self._req_id += 1
        _, obj = self._post(
            {
                "jsonrpc": "2.0",
                "id": self._req_id,
                "method": "tools/call",
                "params": {"name": name, "arguments": arguments or {}},
            }
        )
        if "error" in obj:
            raise AlphaXivMCPError(f"MCP_TOOL_ERROR({name}): {obj['error']}")
        result = obj.get("result", obj)
        if isinstance(result, dict) and result.get("isError"):
            raise AlphaXivMCPError(f"MCP_RESULT_ERROR({name}): {result}")
        if isinstance(result, dict) and isinstance(result.get("content"), list):
            texts = [
                item.get("text", "")
                for item in result["content"]
                if isinstance(item, dict) and isinstance(item.get("text"), str)
            ]
            combined = "\n".join(texts)
            try:
                return json.loads(combined)
            except json.JSONDecodeError:
                return combined
        return result


def main(argv: list[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if not args or args[0] in ("-h", "--help"):
        print(
            "Usage:\n"
            "  alphaxiv_mcp.py tools\n"
            "  alphaxiv_mcp.py call <tool_name> '<json_args>'\n"
            "  alphaxiv_mcp.py feed [limit]\n"
            "  alphaxiv_mcp.py hot [limit]\n"
            "  alphaxiv_mcp.py library\n"
            "  alphaxiv_mcp.py annotated [page]\n"
            "  alphaxiv_mcp.py paper <id_or_url> [--full]\n"
        )
        return 0

    client = AlphaXivMCPClient()
    client.initialize()
    cmd = args[0]
    if cmd == "tools":
        tools = client.list_tools()
        print(json.dumps([{"name": t["name"], "required": t.get("inputSchema", {}).get("required", [])} for t in tools], indent=2))
        return 0
    if cmd == "feed":
        lim = int(args[1]) if len(args) > 1 else 20
        out = client.call_tool("get_for_you_feed", {"limit": lim})
    elif cmd == "hot":
        lim = int(args[1]) if len(args) > 1 else 20
        out = client.call_tool("get_hot_feed", {"limit": lim})
    elif cmd == "library":
        out = client.call_tool("list_library", {"include_papers": True})
    elif cmd == "annotated":
        page = int(args[1]) if len(args) > 1 else 1
        out = client.call_tool("list_annotated_papers", {"page": page})
    elif cmd == "paper":
        if len(args) < 2:
            raise AlphaXivMCPError("MISSING_PAPER_URL")
        target = args[1]
        if not target.startswith(("http://", "https://")):
            target = f"https://www.alphaxiv.org/abs/{target}"
        full = "--full" in args[2:]
        out = client.call_tool("get_paper_content", {"url": target, "fullText": full})
    elif cmd == "call":
        if len(args) < 2:
            raise AlphaXivMCPError("MISSING_TOOL_NAME")
        tool_args = json.loads(args[2]) if len(args) > 2 else {}
        if not isinstance(tool_args, dict):
            raise AlphaXivMCPError("TOOL_ARGS_NOT_OBJECT")
        out = client.call_tool(args[1], tool_args)
    else:
        raise AlphaXivMCPError(f"UNKNOWN_COMMAND: {cmd}")

    if isinstance(out, str):
        print(out)
    else:
        print(json.dumps(out, indent=2, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except AlphaXivMCPError as err:
        print(f"ERROR {err}", file=sys.stderr)
        raise SystemExit(2)
