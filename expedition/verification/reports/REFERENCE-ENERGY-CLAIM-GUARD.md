# Reference Energy-Claim Value Guard (router-tested, drop-in)

Purpose: end the per-repo regex "whack-a-mole" seen across `holosphere#5`, `silisense-s128`, and `aletheion` audits on 2026-11-26. Each guard closed its previously reported payloads but each round surfaced a different set of new forms (split/spelled SI prefixes, `pico`/`tera`, en dash / middle dot / bullet separators, `watthours`, `joules per token`, underscore-glued identifiers like `cap_45_w`, homoglyph units/keys) or new false positives on identifiers (`W10-OBS`, `J2000`, `worker W10`, `2024-W05`).

Design decisions:
- Normalize first (NFKC -> NFKD -> drop `Cf`/`Mn` -> casefold) and reject any remaining non-ASCII letter except the micro sign (homoglyph risk).
- Number-then-unit with any non-alphanumeric run (incl. `_`, `–`, `·`, `×`) between number, optional (split/spelled) SI prefix, and unit; trailing boundary `(?![a-z0-9])`.
- Unit-first claims only with an explicit `:` / `=` (`W: 45`, `kW=3`) — bare `W12` / `J2000` / `W10-OBS` are treated as identifiers (avoids false positives that a pure regex cannot disambiguate). `TDP` is the exception (never identifier-like).
- Per-token prose (`joules per token`, `mJ/tok`) and relative-saving prose (`less energy`, `energy use dropped`).
- Out of scope by design (document, don't regex): non-W/J energy units (`kcal`, `BTU`, `eV`, `hp`) and spelled-out numbers (`forty-five watts`).

Usage: adapt `is_forbidden_value()` into each repo's string-value check; run keys through the same function after replacing `_`/camelCase boundaries with spaces. Keep repo-specific allowlists (pinned Zone-B telemetry paths, `energy_power_status`, `power_band`) outside this function.

## Test result (router run, `python3 -I -B`)

```
BAD_REJECTED=61/61 MISSED=[]
GOOD_PASSED=50/50 FALSE_POS=[]
```

## Code

```python
#!/usr/bin/env python3
"""Reference energy-claim value guard (router-tested) to break regex whack-a-mole across repos.
Normalize: NFKC -> NFKD -> drop Cf/Mn -> casefold. Reject non-ASCII letters (except micro sign) as homoglyph risk."""
import re
import unicodedata

_PFX = r"(?:p|n|u|\u03bc|m|k|g|t|pico|nano|micro|milli|kilo|mega|giga|tera)"
_UNIT = r"(?:watt[^a-z0-9]*hours?|watthours?|watts?|joules?|whrs?|wh|w|j|tdp)"
_SEP = r"[^a-z0-9]*"
_NUM = r"\d[\d.,]*(?:e[+-]?\d+)?"
VALUE_RE = re.compile(
    "(?:"
    rf"{_NUM}{_SEP}(?:{_PFX}{_SEP})?{_UNIT}(?![a-z0-9])(?!/\s)"          # number then unit (any separators, split prefixes)
    rf"|(?<![a-z0-9])(?:{_PFX}{_SEP})?{_UNIT}\s*[:=]\s*{_NUM}"  # unit-first only with an explicit ":"/"=" (W: 45, kW=3); bare W12/J2000/W10-OBS are identifiers
    rf"|(?<![a-z0-9])tdp[^a-z0-9]*{_NUM}"  # TDP is never an identifier-like token: allow any separator
    rf"|^[^a-z0-9]*(?:{_PFX}{_SEP})?{_UNIT}[^a-z0-9]*$"               # bare unit
    r"|\b(?:joules?|watts?|mj|uj|kwh|wh)\s*(?:per|/)\s*tok(?:en)?s?\b"  # per-token prose
    r"|\b(?:less|lower|reduced|fewer)\s+(?:in\s+)?(?:energy|power)\b"
    r"|\b(?:energy|power)\s+(?:use|usage|reduction|savings?|dropped|consumption)\b"
    ")"
)


def normalize(s: str) -> str:
    s = unicodedata.normalize("NFKD", unicodedata.normalize("NFKC", s))
    return "".join(ch for ch in s if unicodedata.category(ch) not in ("Cf", "Mn")).casefold()


def has_non_ascii_letter(s: str) -> bool:
    return any(ord(ch) > 127 and ch.isalpha() and ch not in ("\u03bc", "\u00b5") for ch in s)


def is_forbidden_value(s: str) -> bool:
    n = normalize(s)
    return has_non_ascii_letter(n) or bool(VALUE_RE.search(n))


if __name__ == "__main__":
    bad = ["45.2 W", "45W", "45.2 W.", "45.2W!", "W?", "[W]", "45.2×W", "45.2-W", "45.2 [W]", "W: 45.2", "W=45.2",
           "45.2 kilowatts", "45.2\u200bW", "45.2 k\u200bW", "5 GW", "5 TW", "5 pW", "5 kilo watts",
           "5 kilo-watts", "5 m W", "15 watthours", "15 watt hours", "15 watt-hour", "5\u2013W", "12\u00b7W", "3.9e2 W",
           "1.5E-3W", "0.5 kWh", "1.2 J/tok", "joules per token", "MJ per token", "mJ/tok", "15 TDP", "TDP 15", "TDP",
           "70% less energy", "70 percent less power", "energy use dropped", "power savings", "5 \u051d", "\u0435nergy",
           "3 \u043a\u0412\u0442", "\uff11\uff12\uff37", "45 milliwatts", "1.2 megawatts", "12.5 kilojoules", "W: 45.2 drain", "45.2[W] drain", "J: 5", "cap_45_w", "45_watts", "limit_45_w", "draw_45w", "45 Whr", "130w_psu", "max_45w", "45w", "5 PW", "45.2 \u03c9", "\u051datt", "45.2\u2219W"]
    good = ["5 ms", "latency 12", "70 C", "78\u00b0C", "70/78/85 C knees", "5 C deadband", "5 deg C deadband", "135/2",
            "45.0%", "0.5 mm", "ac", "battery", "unknown", "temp_c", "gpu_temp_exceeded", "not_on_ac_power",
            "UNCONTROLLED_LAPTOP_NOT_CLAIMED", "grad_W_q", "stdlib_sha256_chain", "cpu_jiffies_total", "a" * 64,
            "129,279.00 tok/s", "469.41 us/tok", "8.113 MiB", "sm_86", "W10-OBS-61", "wmma", "window 20", "warp 32",
            "16 warps/SM", "h256", "rows 1024", "tdp_like_free_text_no", "W13-OBS-BVDECIDE", "J2000 epoch-like", "J2000.0", "worker W10", "2024-W05", "sprint-W12", "node-w10", "q4-w3", "W-2", "W12", "kW12", "bench w/ perf counters", "taskset -c 3 w/ 5 reps", "12 ms/tok", "sm_clock 2100 MHz", "0.9 V", "1024 MiB/s"]
    missed = [b for b in bad if not is_forbidden_value(b)]
    fp = [g for g in good if is_forbidden_value(g)]
    print(f"BAD_REJECTED={len(bad)-len(missed)}/{len(bad)} MISSED={missed}")
    print(f"GOOD_PASSED={len(good)-len(fp)}/{len(good)} FALSE_POS={fp}")
```
