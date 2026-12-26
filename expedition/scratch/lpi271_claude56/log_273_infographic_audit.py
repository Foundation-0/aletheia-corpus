import datetime, pathlib

p = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md")
ts = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
txt = p.read_text(encoding="utf-8")
additions = []

m1 = "LPI-273-INFOGRAPHIC-VERIFIED-20261221"
if m1 not in txt:
    additions.append(
        "\n### [" + ts + "] " + m1 + " - Controlled Pre-Opt-Out Claude 5.6 Social Infographic (`100%` Pure Opus 5.6, Visually Verified)\n"
        "- **Verdict:** `VERIFIED` (`task-75987`, `172.7s`, `rc=0`, `claude_models: pure=claude-opus-5-6 counts=opus-5-6:20`).\n"
        "- **Artifacts:** `scratch/lpi271_claude56/social_infographic/claude56_controlled_audit.png` (`2400x1600 px`, `591,672 B`, SHA-256 `76047a71c2cd7ae2512ef1565e7de45771452710e3c99a2c957142a01f267b64`; staged to `~/Downloads/claude56_controlled_audit.png` and conversation artifact dir), `claude56_controlled_audit.html`, `build.py`, `RECEIPT_INFOGRAPHIC.md`, and `CONTROLLED_DATASET_PRE_TOGGLE.json` (`41` real runs: `31` Maintained 5.6, `7` Silent Switch to 5.5, `3` Silent Switch to Opus 5, `0` Hard Refusals).\n"
        "- **Checks:** High-res visual inspection passed (`0` overlaps, `0` clipping, `0` em/en dashes, `0` internal IDs, `0` private repo names, `0` host paths). Opus 5.6 independently caught a category grouping bias and kept both Collatz runs under Number Theory (`1/11` maintained `5.6`, Geometry `3/3`).\n"
    )

m2 = "LPI-272C-ASTRA-MATMUL-VERIFIED-20261221"
if m2 not in txt:
    additions.append(
        "\n### [" + ts + "] " + m2 + " - Standalone Pure-Init Lean 4 Integer Matrix Multiplication Rank Bounds & Grey 144->139 Sparsity Path (`gpt-6.3-astra`)\n"
        "- **Verdict:** `VERIFIED` (`N1`; `task-75950`, `codex` `gpt-6.3-astra`, `846.1s`, `rc=0`, zero fallback).\n"
        "- **Artifacts:** `scratch/lpi272_opus56_math/matmul/MatmulRankBounds.lean` (`34,649 B`, SHA-256 `392afd6e4011`), `verify_matmul_schemes.py` (`11,075 B`, SHA-256 `3176cc75f9f3`), `REPORT_LPI272C_MATMUL.md` (`3,263 B`, SHA-256 `284c81552d77`).\n"
        "- **Independent Verification (`task-76013`):** `~/.elan/bin/lean` `rc=0`, `imports=0`, `sorry=0`, `axiom_decl=0`, `22` `#guard_msgs` axiom checks (`10` strictly `[]` zero-axiom, `12` `[propext]` only); proves `R(2,2,2)=7`, `R(2,2,1)=4`, general `20p <= 6r` for `<2,2,p>` over `F_2` and `Z`, Strassen, Karatsuba, rank submultiplicativity, and certified `<3,3,3>` rank-23 shear+flip path `144 -> 140 -> 139` (`[]`). Python 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical `88e1d19018504539` (`1838 B`), `0` bare asserts, `0` float calls, `0` em/en dashes; exhausts `576` binary flip vertices x `28^3` unordered basis triples showing unique orbit min `139` in Grey component.\n"
    )

if additions:
    p.write_text(txt + "".join(additions), encoding="utf-8")
    print("LOGGED:", len(additions))
else:
    print("ALREADY_LOGGED")
