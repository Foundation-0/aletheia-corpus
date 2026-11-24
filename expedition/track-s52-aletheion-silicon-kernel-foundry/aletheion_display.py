#!/usr/bin/env python3
"""
Track S52 Add-On #1 & #2: `aletheion-display` — Safe, Reversible Omarchy 4.5.0
Hyprland Display Power-Gating & ScreenPad Plus Controller for ASUS ZenBook Pro Duo UX582HS.

Hardware facts (live-verified on UX582HS):
  - Primary upper OLED:  eDP-1  (EDID modes: 3840x2160@60 ONLY -> kept at native EDID scale 2 for zero blanking risk!)
  - Lower ScreenPad Plus: DP-3  (EDID modes: 3840x1100@60, 1920x550@60, or disabled via Omarchy Lua hyprctl eval)
  - Primary backlight:   intel_backlight (0..528, controllable via `brightnessctl` logind D-Bus without sudo)
  - ScreenPad backlight: /sys/class/backlight/asus_screenpad (often non-writable by non-root -> hyprctl DP-3 disable is primary power gate)
  - Shared state file:   ~/.local/state/aletheion/display_guard.json (manual_override handshake with thermal daemon)

100% Python 3 stdlib, zero bare asserts, zero /dev/null writes, 4-mode -I parity.
"""
from __future__ import annotations

import argparse
import glob
import hashlib
import json
import os
from pathlib import Path
import re
import secrets
import shutil
import subprocess
import sys
import time
from typing import Any


PRIMARY_OUTPUT = "eDP-1"
PAD_OUTPUT = "DP-3"
PRIMARY_MODE_SAFE = "3840x2160@60"
PRIMARY_POS = "0x0"
PRIMARY_SCALE = 2
PAD_MODE_FULL = "3840x1100@60"
PAD_MODE_HALF = "1920x550@60"
PAD_POS = "0x1080"
PAD_SCALE_FULL = 2
PAD_SCALE_HALF = 1
MIN_BRIGHTNESS_FLOOR_PCT = 20

VALID_MODES = ("dual", "pad-half", "single", "compute")


class DisplayError(ValueError):
    """Fail-closed structured error for display controller."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code
        self.message = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise DisplayError(code, message)


def default_state_path() -> Path:
    base = os.environ.get("XDG_STATE_HOME")
    root = Path(base) if base else (Path.home() / ".local" / "state")
    return root / "aletheion" / "display_guard.json"


def _discover_hypr_env() -> dict[str, str]:
    """Ensure HYPRLAND_INSTANCE_SIGNATURE & XDG_RUNTIME_DIR are populated even inside systemd --user."""
    env = dict(os.environ)
    uid = os.getuid()
    runtime_dir = env.get("XDG_RUNTIME_DIR") or f"/run/user/{uid}"
    env["XDG_RUNTIME_DIR"] = runtime_dir
    if not env.get("HYPRLAND_INSTANCE_SIGNATURE"):
        hypr_dir = Path(runtime_dir) / "hypr"
        if hypr_dir.is_dir():
            cands = sorted(
                (p for p in hypr_dir.iterdir() if p.is_dir()),
                key=lambda p: p.stat().st_mtime,
                reverse=True,
            )
            if cands:
                env["HYPRLAND_INSTANCE_SIGNATURE"] = cands[0].name
    if not env.get("DBUS_SESSION_BUS_ADDRESS"):
        bus = Path(runtime_dir) / "bus"
        if bus.exists():
            env["DBUS_SESSION_BUS_ADDRESS"] = f"unix:path={bus}"
    return env


def _run_cmd(cmd: list[str], *, timeout: int = 8) -> tuple[int, str, str]:
    try:
        proc = subprocess.run(
            cmd,
            env=_discover_hypr_env(),
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
        )
        return proc.returncode, proc.stdout.strip(), proc.stderr.strip()
    except (OSError, subprocess.TimeoutExpired) as exc:
        return -1, "", str(exc)


def _read_text(path: Path) -> str | None:
    try:
        return path.read_text(encoding="utf-8").strip()
    except OSError:
        return None


def load_guard_state(state_path: Path) -> dict[str, Any]:
    default_state: dict[str, Any] = {
        "schema": "aletheion-display-guard-state/v1",
        "manual_override": None,
        "shed_active": False,
        "saved_brightness_pct": None,
        "last_mode": "dual",
        "updated_utc": None,
    }
    if not state_path.is_file():
        return default_state
    try:
        parsed = json.loads(state_path.read_text(encoding="utf-8"))
        if isinstance(parsed, dict):
            merged = dict(default_state)
            merged.update(parsed)
            return merged
    except (OSError, ValueError):
        pass
    return default_state


def save_guard_state(state_path: Path, state: dict[str, Any]) -> None:
    state_path.parent.mkdir(parents=True, exist_ok=True)
    os.chmod(state_path.parent, 0o700)
    payload = dict(state)
    payload["updated_utc"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    raw = (json.dumps(payload, indent=2, sort_keys=True) + "\n").encode("utf-8")
    tmp = state_path.parent / f".{state_path.name}.{os.getpid()}.{secrets.token_hex(6)}.tmp"
    fd = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    try:
        os.write(fd, raw)
        os.fsync(fd)
    finally:
        os.close(fd)
    os.replace(tmp, state_path)


def build_lua_monitor_cmd(output: str, *, disabled: bool, mode: str = "", position: str = "", scale: int = 2) -> str:
    """Construct validated Omarchy 4.5.0 Hyprland Lua monitor rule string."""
    require_ok(bool(re.fullmatch(r"[A-Za-z0-9._-]+", output)), "UNSAFE_OUTPUT", f"unsafe output name {output!r}")
    if disabled:
        require_ok(output != PRIMARY_OUTPUT, "REFUSE_DISABLE_PRIMARY", "never disable primary OLED eDP-1")
        return f'hl.monitor({{ output = "{output}", disabled = true }})'
    require_ok(bool(re.fullmatch(r"[0-9]+x[0-9]+@[0-9]+(\.[0-9]+)?", mode)), "UNSAFE_MODE", f"unsafe mode {mode!r}")
    require_ok(bool(re.fullmatch(r"-?[0-9]+x-?[0-9]+", position)), "UNSAFE_POS", f"unsafe pos {position!r}")
    require_ok(type(scale) is int and 1 <= scale <= 4, "UNSAFE_SCALE", f"unsafe scale {scale!r}")
    return f'hl.monitor({{ output = "{output}", disabled = false, mode = "{mode}", position = "{position}", scale = {scale} }})'


def query_monitors() -> list[dict[str, Any]]:
    rc, out, _ = _run_cmd(["hyprctl", "monitors", "all", "-j"])
    if rc != 0 or not out:
        return []
    try:
        data = json.loads(out)
        return data if isinstance(data, list) else []
    except ValueError:
        return []


def is_output_active(monitors: list[dict[str, Any]], name: str) -> bool:
    for m in monitors:
        if m.get("name") == name and not bool(m.get("disabled", False)):
            return True
    return False


def get_backlight_info() -> dict[str, Any]:
    info: dict[str, Any] = {}
    for dev in ("intel_backlight", "asus_screenpad"):
        p = Path("/sys/class/backlight") / dev
        if not p.exists():
            continue
        cur_s = _read_text(p / "brightness")
        max_s = _read_text(p / "max_brightness")
        cur_i = int(cur_s) if (cur_s and cur_s.isdigit()) else None
        max_i = int(max_s) if (max_s and max_s.isdigit()) else None
        pct: int | None = None
        if cur_i is not None and max_i is not None and max_i > 0 and cur_i <= max_i:
            pct = round(100 * cur_i / max_i)
        info[dev] = {
            "current": cur_i,
            "max": max_i,
            "percent": pct,
            "writable": os.access(p / "brightness", os.W_OK),
        }
    return info


def get_thermal_brief() -> dict[str, Any]:
    cpu_c: int | None = None
    for p in sorted(glob.glob("/sys/class/hwmon/hwmon*/name")):
        if _read_text(Path(p)) == "coretemp":
            v = _read_text(Path(p).parent / "temp1_input")
            if v and v.isdigit():
                cpu_c = int(v) // 1000
                break
    gpu_c: int | None = None
    gpu_w: str | None = None
    rc, out, _ = _run_cmd(["nvidia-smi", "--query-gpu=temperature.gpu,power.draw", "--format=csv,noheader,nounits"])
    if rc == 0 and out:
        parts = [x.strip() for x in out.splitlines()[0].split(",")]
        if parts and parts[0].isdigit():
            gpu_c = int(parts[0])
        if len(parts) > 1:
            gpu_w = parts[1]
    bat_w = _read_text(Path("/sys/class/power_supply/BAT0/power_now"))
    bat_lim = _read_text(Path("/sys/class/power_supply/BAT0/charge_control_end_threshold"))
    return {
        "cpu_pkg_c": cpu_c,
        "gpu_c": gpu_c,
        "gpu_power_draw": gpu_w,
        "battery_power_uw": int(bat_w) if (bat_w and bat_w.isdigit()) else 0,
        "battery_charge_limit_pct": int(bat_lim) if (bat_lim and bat_lim.isdigit()) else None,
    }


def _try_set_screenpad_backlight(value: int, *, dry_run: bool) -> dict[str, Any]:
    bl = Path("/sys/class/backlight/asus_screenpad/brightness")
    if not bl.exists():
        return {"attempted": False, "reason": "device_absent"}
    if not os.access(bl, os.W_OK):
        return {"attempted": False, "reason": "non_writable_use_hyprctl_primary"}
    if dry_run:
        return {"attempted": False, "dry_run": True, "target_value": value}
    try:
        bl.write_text(f"{value}\n", encoding="utf-8")
        return {"attempted": True, "ok": True, "target_value": value}
    except OSError as exc:
        return {"attempted": True, "ok": False, "error": str(exc)}


def set_primary_brightness_pct(pct: int, *, dry_run: bool) -> dict[str, Any]:
    require_ok(type(pct) is int, "INVALID_BRIGHTNESS_TYPE", "brightness percent must be exact int")
    clamped = max(MIN_BRIGHTNESS_FLOOR_PCT, min(100, pct))
    cmd = ["brightnessctl", "-d", "intel_backlight", "set", f"{clamped}%"]
    if dry_run:
        return {"dry_run": True, "requested_pct": pct, "applied_pct": clamped, "cmd": cmd}
    rc, out, err = _run_cmd(cmd)
    return {"ok": rc == 0, "rc": rc, "requested_pct": pct, "applied_pct": clamped, "out": out, "err": err}


def send_notification(title: str, body: str, *, dry_run: bool) -> dict[str, Any]:
    cmd = ["notify-send", "-a", "Aletheion Display", title, body]
    if dry_run or shutil.which("notify-send") is None:
        return {"sent": False, "dry_run": dry_run, "title": title, "body": body}
    rc, _, err = _run_cmd(cmd)
    return {"sent": rc == 0, "rc": rc, "err": err}


def _apply_hypr_lua(lua_expr: str, *, dry_run: bool) -> dict[str, Any]:
    cmd = ["hyprctl", "eval", lua_expr]
    if dry_run:
        return {"dry_run": True, "lua": lua_expr, "ok": True}
    rc, out, err = _run_cmd(cmd)
    return {"ok": rc == 0, "rc": rc, "lua": lua_expr, "out": out, "err": err}


def apply_mode(
    mode: str,
    *,
    state_path: Path,
    dry_run: bool = False,
    internal_daemon: bool = False,
    notify: bool = True,
    dim_pct: int | None = None,
) -> dict[str, Any]:
    require_ok(mode in VALID_MODES, "INVALID_MODE", f"mode must be in {VALID_MODES}, got {mode!r}")

    actions: list[dict[str, Any]] = []
    # Always ensure primary eDP-1 stays safely at native EDID 3840x2160@60 scale 2!
    edp_lua = build_lua_monitor_cmd(
        PRIMARY_OUTPUT, disabled=False, mode=PRIMARY_MODE_SAFE, position=PRIMARY_POS, scale=PRIMARY_SCALE
    )

    if mode == "dual":
        pad_lua = build_lua_monitor_cmd(
            PAD_OUTPUT, disabled=False, mode=PAD_MODE_FULL, position=PAD_POS, scale=PAD_SCALE_FULL
        )
        actions.append(_apply_hypr_lua(edp_lua, dry_run=dry_run))
        actions.append(_apply_hypr_lua(pad_lua, dry_run=dry_run))
        bl_res = _try_set_screenpad_backlight(180, dry_run=dry_run)
        override_val = "pin-on"
        notif_msg = "Dual 4K + ScreenPad Plus (3840x1100@60) active"
    elif mode == "pad-half":
        pad_lua = build_lua_monitor_cmd(
            PAD_OUTPUT, disabled=False, mode=PAD_MODE_HALF, position=PAD_POS, scale=PAD_SCALE_HALF
        )
        actions.append(_apply_hypr_lua(edp_lua, dry_run=dry_run))
        actions.append(_apply_hypr_lua(pad_lua, dry_run=dry_run))
        bl_res = _try_set_screenpad_backlight(140, dry_run=dry_run)
        override_val = "pin-on"
        notif_msg = "ScreenPad Plus half-res (1920x550@60, 4x fewer pad pixels)"
    elif mode == "single":
        pad_lua = build_lua_monitor_cmd(PAD_OUTPUT, disabled=True)
        actions.append(_apply_hypr_lua(pad_lua, dry_run=dry_run))
        bl_res = _try_set_screenpad_backlight(0, dry_run=dry_run)
        override_val = "pin-off"
        notif_msg = "ScreenPad Plus (DP-3) paused — single OLED active"
    else:  # compute
        pad_lua = build_lua_monitor_cmd(PAD_OUTPUT, disabled=True)
        actions.append(_apply_hypr_lua(edp_lua, dry_run=dry_run))
        actions.append(_apply_hypr_lua(pad_lua, dry_run=dry_run))
        bl_res = _try_set_screenpad_backlight(0, dry_run=dry_run)
        override_val = "pin-off"
        notif_msg = "Compute mode: DP-3 off, eDP-1 safe native EDID 3840x2160@60"

    dim_res = None
    if dim_pct is not None:
        dim_res = set_primary_brightness_pct(dim_pct, dry_run=dry_run)

    # Verify primary eDP-1 remained active when running live
    primary_verified = True
    if not dry_run:
        mons_after = query_monitors()
        if mons_after:
            primary_verified = is_output_active(mons_after, PRIMARY_OUTPUT)
            if not primary_verified:
                # Emergency safety recovery: re-enable eDP-1 immediately!
                _apply_hypr_lua(edp_lua, dry_run=False)
                mons_rec = query_monitors()
                primary_verified = is_output_active(mons_rec, PRIMARY_OUTPUT)
            require_ok(primary_verified, "PRIMARY_DISPLAY_RECOVERY_FAILED", "eDP-1 is not active after mode switch")

    state = load_guard_state(state_path)
    state["last_mode"] = mode
    if not internal_daemon:
        state["manual_override"] = override_val
    if not dry_run:
        save_guard_state(state_path, state)

    notif_res = send_notification("Aletheion Display", notif_msg, dry_run=(dry_run or not notify))
    return {
        "action": f"mode:{mode}",
        "dry_run": dry_run,
        "internal_daemon": internal_daemon,
        "edp1_mode_policy": "edid_native_safe_3840x2160",
        "primary_verified_active": primary_verified,
        "actions": actions,
        "screenpad_backlight": bl_res,
        "dim_result": dim_res,
        "manual_override": state["manual_override"],
        "notification": notif_res,
    }


def cmd_status(state_path: Path) -> dict[str, Any]:
    mons = query_monitors()
    mon_summary = [
        {
            "name": m.get("name"),
            "width": m.get("width"),
            "height": m.get("height"),
            "refreshRate": m.get("refreshRate"),
            "x": m.get("x"),
            "y": m.get("y"),
            "scale": m.get("scale"),
            "disabled": bool(m.get("disabled", False)),
            "dpmsStatus": m.get("dpmsStatus"),
        }
        for m in mons
    ]
    return {
        "schema": "aletheion-display-status/v1",
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "primary_active": is_output_active(mons, PRIMARY_OUTPUT),
        "screenpad_active": is_output_active(mons, PAD_OUTPUT),
        "monitors": mon_summary,
        "backlights": get_backlight_info(),
        "thermal": get_thermal_brief(),
        "guard_state": load_guard_state(state_path),
    }


def run_self_test() -> dict[str, Any]:
    """Pure deterministic self-test of Lua command builder, safety floor, and refusal checks."""
    l_edp = build_lua_monitor_cmd(PRIMARY_OUTPUT, disabled=False, mode=PRIMARY_MODE_SAFE, position=PRIMARY_POS, scale=2)
    l_pad_off = build_lua_monitor_cmd(PAD_OUTPUT, disabled=True)
    l_pad_half = build_lua_monitor_cmd(PAD_OUTPUT, disabled=False, mode=PAD_MODE_HALF, position=PAD_POS, scale=1)
    require_ok('output = "eDP-1"' in l_edp and "disabled = false" in l_edp, "SELFTEST_EDP", "bad eDP-1 lua")
    require_ok('output = "DP-3", disabled = true' in l_pad_off, "SELFTEST_PAD_OFF", "bad DP-3 off lua")
    require_ok('mode = "1920x550@60"' in l_pad_half and "scale = 1" in l_pad_half, "SELFTEST_PAD_HALF", "bad DP-3 half lua")

    # Safety floor clamp in dry-run (0% -> clamped to 20%)
    clamped0 = set_primary_brightness_pct(0, dry_run=True)
    clamped150 = set_primary_brightness_pct(150, dry_run=True)
    require_ok(clamped0["applied_pct"] == MIN_BRIGHTNESS_FLOOR_PCT, "SELFTEST_FLOOR", "brightness floor failed")
    require_ok(clamped150["applied_pct"] == 100, "SELFTEST_CEIL", "brightness ceil failed")

    # Refusal checks: never disable eDP-1, never allow Lua injection in monitor/mode/pos!
    refusals = 0
    for fn in (
        lambda: build_lua_monitor_cmd(PRIMARY_OUTPUT, disabled=True),
        lambda: build_lua_monitor_cmd('DP-3"; os.execute("id")--', disabled=True),
        lambda: build_lua_monitor_cmd(PAD_OUTPUT, disabled=False, mode="bogus", position="0x1080", scale=2),
        lambda: build_lua_monitor_cmd(PAD_OUTPUT, disabled=False, mode=PAD_MODE_FULL, position="0x1080", scale=0),
        lambda: set_primary_brightness_pct(True, dry_run=True),  # type: ignore[arg-type]
    ):
        try:
            fn()
            raise DisplayError("REFUSAL_MISSED", "expected DisplayError")
        except DisplayError as exc:
            require_ok(exc.code != "REFUSAL_MISSED", "REFUSAL_MISSED", "refusal did not fire")
            refusals += 1

    payload = {
        "schema": "aletheion-display-selftest/v1",
        "all_passed": True,
        "min_brightness_floor_pct": MIN_BRIGHTNESS_FLOOR_PCT,
        "refusals_verified": refusals,
        "lua_samples": {"edp_safe": l_edp, "pad_off": l_pad_off, "pad_half": l_pad_half},
    }
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["payload_sha256"] = hashlib.sha256(raw).hexdigest()
    return payload


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Aletheion UX582HS Display & ScreenPad Plus Controller")
    parser.add_argument(
        "command",
        nargs="?",
        default="self-test",
        choices=("status", "toggle-pad", "mode", "cycle-compute", "pin-on", "pin-off", "auto", "self-test"),
    )
    parser.add_argument("mode_arg", nargs="?", default=None, help="Mode for `mode` command (dual|pad-half|single|compute)")
    parser.add_argument("--dry-run", action="store_true", help="Print actions without mutating live displays")
    parser.add_argument("--internal-daemon", action="store_true", help="Do not record manual_override (for daemon)")
    parser.add_argument("--no-notify", action="store_true", help="Suppress desktop notification")
    parser.add_argument("--dim-pct", type=int, default=None, help="Optional primary OLED brightness percent (>=20)")
    parser.add_argument("--state-file", default=None, help="Override guard state JSON path")
    args = parser.parse_args(argv)

    state_path = Path(args.state_file) if args.state_file else default_state_path()
    try:
        if args.command == "self-test":
            res = run_self_test()
        elif args.command == "status":
            res = cmd_status(state_path)
        elif args.command == "mode":
            require_ok(args.mode_arg in VALID_MODES, "MISSING_OR_INVALID_MODE", f"choose mode in {VALID_MODES}")
            res = apply_mode(
                args.mode_arg,
                state_path=state_path,
                dry_run=args.dry_run,
                internal_daemon=args.internal_daemon,
                notify=not args.no_notify,
                dim_pct=args.dim_pct,
            )
        elif args.command == "toggle-pad":
            mons = query_monitors()
            pad_on = is_output_active(mons, PAD_OUTPUT)
            target_mode = "single" if pad_on else "dual"
            res = apply_mode(
                target_mode,
                state_path=state_path,
                dry_run=args.dry_run,
                internal_daemon=args.internal_daemon,
                notify=not args.no_notify,
            )
        elif args.command == "cycle-compute":
            mons = query_monitors()
            pad_on = is_output_active(mons, PAD_OUTPUT)
            target_mode = "compute" if pad_on else "dual"
            res = apply_mode(
                target_mode,
                state_path=state_path,
                dry_run=args.dry_run,
                internal_daemon=args.internal_daemon,
                notify=not args.no_notify,
            )
        elif args.command == "pin-on":
            res = apply_mode(
                "dual",
                state_path=state_path,
                dry_run=args.dry_run,
                internal_daemon=False,
                notify=not args.no_notify,
            )
        elif args.command == "pin-off":
            res = apply_mode(
                "single",
                state_path=state_path,
                dry_run=args.dry_run,
                internal_daemon=False,
                notify=not args.no_notify,
            )
        elif args.command == "auto":
            state = load_guard_state(state_path)
            state["manual_override"] = None
            if not args.dry_run:
                save_guard_state(state_path, state)
            notif = send_notification(
                "Aletheion Display",
                "Automatic hysteretic thermal-display control re-enabled",
                dry_run=(args.dry_run or args.no_notify),
            )
            res = {"action": "auto", "dry_run": args.dry_run, "manual_override": None, "notification": notif}
        else:
            raise DisplayError("UNKNOWN_CMD", f"unknown command {args.command!r}")
    except DisplayError as exc:
        sys.stderr.write(f"ERROR {exc}\n")
        return 2

    sys.stdout.write(json.dumps(res, indent=2, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
