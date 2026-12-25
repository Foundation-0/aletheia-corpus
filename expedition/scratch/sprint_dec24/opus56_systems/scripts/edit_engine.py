import sys
from pathlib import Path
W = Path(sys.argv[1])
def sub(rel, pairs):
    p = W / rel; t = p.read_text(encoding="utf-8")
    for old, new in pairs:
        if t.count(old) != 1: raise SystemExit(f"{rel}: {t.count(old)} matches for {old[:70]!r}")
        t = t.replace(old, new)
    p.write_text(t, encoding="utf-8", newline="\n")

sub("aletheia/_strict_zone_b.py", [
("""    too_large_code: str,
    symlink_code: str | None = None,
) -> bytes | Path:
    eff_sym_code""", """    too_large_code: str,
    symlink_code: str | None = None,
    tail: bool = False,
) -> bytes | Path | tuple[bytes, int]:
    eff_sym_code"""),
("""            return cand
        require(st.st_size <= max_bytes,""", """            return cand
        if tail:
            # One byte before the window tells whether the window starts on a line boundary.
            start = max(0, st.st_size - max_bytes - 1) if st.st_size > max_bytes else 0
            os.lseek(fd, start, os.SEEK_SET)
            # Stop at the size seen by fstat, so a feed that is still being appended to cannot outgrow the cap.
            left = st.st_size - start
            parts: list[bytes] = []
            while left > 0:
                part = os.read(fd, min(left, _READ_CHUNK_BYTES))
                if not part:
                    break
                parts.append(part)
                left -= len(part)
            window = b"".join(parts)
            if st.st_size <= max_bytes:
                return window, 0
            cut = window.find(b"\\n") + 1
            require(0 < cut < len(window), err_cls, too_large_code, f"{label}: last line exceeds {max_bytes} bytes")
            return window[cut:], start + cut
        require(st.st_size <= max_bytes,"""),
("""def verify_regular_file_path(
""", """def open_regular_file_tail(
    path: Any,
    label: str,
    *,
    err_cls: Type[ValueError],
    max_bytes: int = MAX_FILE_BYTES,
    path_code: str = "INVALID_PATH",
    not_reg_code: str = "NOT_REGULAR_FILE",
    io_code: str = "IO_ERROR",
    too_large_code: str = "FILE_TOO_LARGE",
) -> tuple[bytes, int]:
    \"\"\"Like `open_regular_file`, for append-only line feeds that outgrow `max_bytes`.

    Returns `(data, skipped)`: the whole lines within the last `max_bytes` bytes, and the number of earlier
    bytes left out. A caller must report a nonzero `skipped`, because those lines were not examined.
    \"\"\"
    require(type(max_bytes) is int and max_bytes > 0, err_cls, too_large_code, f"{label}: max_bytes must be a positive int")
    out = _read_fd_or_resolve(
        path,
        label,
        err_cls=err_cls,
        max_bytes=max_bytes,
        path_code=path_code,
        not_reg_code=not_reg_code,
        io_code=io_code,
        too_large_code=too_large_code,
        tail=True,
    )
    require(type(out) is tuple, err_cls, io_code, f"{label}: tail read failed")
    return out


def verify_regular_file_path(
"""),
])

sub("aletheia/sop12_guard.py", [
("    open_regular_file,\n", "    open_regular_file,\n    open_regular_file_tail,\n"),
("""            r"\\b(?:should|shall|can|may)\\s+i\\s+(?:go\\s+ahead\\s+(?:and\\s+)?)?\"""",
 """            r"\\b(?:(?:should|shall|can|may)\\s+i|(?:should|shall)\\s+we)\\s+(?:go\\s+ahead\\s+(?:and\\s+)?)?\""""),
("""def _extract_structured_content(""", """def _read_jsonl_tail(path: Path, *, max_bytes: int | None = None) -> tuple[list[tuple[str, str]], int]:
    \"\"\"Return `([(line label, line)], skipped bytes)` for the newest lines of an append-only JSONL feed.\"\"\"
    require_ok(isinstance(path, Path), "SOP12_INVALID_PATH", "path must be a pathlib.Path")
    raw, skipped = open_regular_file_tail(
        path,
        "sop12_input",
        err_cls=AletheiaError,
        max_bytes=MAX_SCAN_BYTES if max_bytes is None else max_bytes,
        path_code="SOP12_INVALID_PATH",
        not_reg_code="SOP12_NON_REGULAR_FILE",
        io_code="SOP12_FILE_OPEN_FAILED",
        too_large_code="SOP12_FILE_TOO_LARGE",
    )
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise AletheiaError("SOP12_INVALID_UTF8", f"invalid UTF-8 in {path}: {exc}") from exc
    lines = text.replace("\\r\\n", "\\n").replace("\\r", "\\n").split("\\n")
    # Line numbers of a truncated feed are unknown; count from the start of the window instead.
    prefix = "window+" if skipped else ""
    return [(f"{prefix}{n}", s) for n, s in enumerate((ln.strip() for ln in lines), start=1) if s], skipped


def _extract_structured_content("""),
("""    raw = _read_regular_utf8(board_path)
""", """    rows, skipped = _read_jsonl_tail(board_path)
"""),
("""    max_risk = 0
    norm_raw = raw.replace("\\r\\n", "\\n").replace("\\r", "\\n")
    raw_lines = norm_raw[:-1].split("\\n") if norm_raw.endswith("\\n") else norm_raw.split("\\n")
    for lineno, line in enumerate(raw_lines, start=1):
        s = line.strip()
        if not s:
            continue
""", """    max_risk = 0
    for lineno, s in rows:
"""),
("""        "source": str(board_path),
""", """        "source": str(board_path),
        "skipped_bytes": skipped,
"""),
("""    raw = _read_regular_utf8(transcript_path)
""", """    rows, skipped = _read_jsonl_tail(transcript_path)
"""),
("""    max_risk = 0

    norm_raw = raw.replace("\\r\\n", "\\n").replace("\\r", "\\n")
    raw_lines = norm_raw[:-1].split("\\n") if norm_raw.endswith("\\n") else norm_raw.split("\\n")
    for lineno, line in enumerate(raw_lines, start=1):
        s = line.strip()
        if not s:
            continue
""", """    max_risk = 0

    for lineno, s in rows:
"""),
("""        "source": str(transcript_path),
""", """        "source": str(transcript_path),
        "skipped_bytes": skipped,
"""),
("""            evidence.append(f"{f['context']}: {f['reason_code']} ({clauses})")

    if transcript_path is not None:
""", """            evidence.append(f"{f['context']}: {f['reason_code']} ({clauses})")
        evidence.extend(_window_note("board", b_res["skipped_bytes"]))

    if transcript_path is not None:
"""),
("""            evidence.append(f"{f['context']}: {f['reason_code']} ({clauses})")

    if reply_text is not None:
""", """            evidence.append(f"{f['context']}: {f['reason_code']} ({clauses})")
        evidence.extend(_window_note("transcript", t_res["skipped_bytes"]))

    if reply_text is not None:
"""),
("""            evidence.append(f"{r_res['context']}: {r_res['reason_code']} ({clauses})")

""", """            evidence.append(f"{r_res['context']}: {r_res['reason_code']} ({clauses})")

    if board_path is None and transcript_path is None and reply_text is None:
        evidence.append("not checked: no board, transcript or reply text was given")

"""),
("""def check_sop12_pattern(
""", """def _window_note(source: str, skipped: int) -> list[str]:
    return [f"{source}: only the newest lines were scanned; {skipped} earlier bytes were not"] if skipped else []


def check_sop12_pattern(
"""),
("""                any(x is not None for x in (args.board, args.transcript, args.reply_text, args.expedition_dir)),
                "CS33_NO_INPUT",
                "provide --self-test, --reply-text, --board, --transcript, or --expedition-dir",
""", """                any(x is not None for x in (args.board, args.transcript, args.reply_text)),
                "CS33_NO_INPUT",
                "provide --self-test, --reply-text, --board, or --transcript (--expedition-dir alone gives nothing to scan)",
"""),
])

sub("aletheia/cli.py", [
("""            if not any(x is not None for x in (args.board, args.transcript, args.reply_text, args.expedition_dir)):
                raise AletheiaError("CS33_NO_INPUT", "provide --self-test, --reply-text, --board, --transcript, or --expedition-dir")
""", """            if not any(x is not None for x in (args.board, args.transcript, args.reply_text)):
                raise AletheiaError(
                    "CS33_NO_INPUT",
                    "provide --self-test, --reply-text, --board, or --transcript (--expedition-dir alone gives nothing to scan)",
                )
"""),
])

sub("aletheia/diagnose.py", [
("import open_regular_file, verify_dir_nofollow", "import open_regular_file, open_regular_file_tail, verify_dir_nofollow"),
("""def _load_board_jsonl(board_path: Path | None) -> list[dict[str, Any]]:
    if board_path is None:
        return []
    raw_bytes = open_regular_file(
""", """def _load_board_jsonl(board_path: Path | None) -> tuple[list[dict[str, Any]], int]:
    \"\"\"Return the newest board messages and the number of earlier bytes that were not read.\"\"\"
    if board_path is None:
        return [], 0
    raw_bytes, skipped = open_regular_file_tail(
"""),
("""            msgs.append(obj)
    return msgs
""", """            msgs.append(obj)
    return msgs, skipped
"""),
("    board_msgs = _load_board_jsonl(board_path)\n", "    board_msgs, board_skipped = _load_board_jsonl(board_path)\n"),
("""        total_msgs = len(board_msgs)
        if not keeper_msgs:
""", """        total_msgs = len(board_msgs)
        if board_skipped:
            ev1.append(f"board: only the newest {total_msgs} messages were read; {board_skipped} earlier bytes were not")
        if not keeper_msgs and board_skipped:
            r1 += 35
            ev1.append("no portal-keeper post among the board messages read (inactive in later waves)")
        elif not keeper_msgs:
"""),
("""            if len(keeper_msgs) == 1 and "[done]\"""", """            if not board_skipped and len(keeper_msgs) == 1 and "[done]\""""),
])

sub("aletheia/law2b_rescue_guard.py", [
("from .strict_io import AletheiaError, loads", "from .audit_check import _split_audit_table_row\nfrom .strict_io import AletheiaError, loads"),
("MAX_SCAN_BYTES = 16 * 1024 * 1024\n", "MAX_SCAN_BYTES = 16 * 1024 * 1024\nMAX_AUDIT_LOG_BYTES = 32 * 1024 * 1024  # the cap `aletheia diagnose` uses for the same file\n"),
("""def _is_strict_nonneg_int(""", """def _without_negated_verdicts(verdict: str) -> str:
    \"\"\"Drop each `NOT FALSIFIED` so that a separate `FALSIFIED` in the same verdict still counts.\"\"\"
    return _NEGATED_VERDICT_JSON_RE.sub(" ", verdict)


def _audit_row_readings(line: str) -> list[list[str]]:
    \"\"\"Every plausible split of a table row into cells, without duplicates.

    Renderers disagree on a pipe inside backticks or `$...$`. A row that closes a claim under any reading is audited,
    so such a pipe cannot move the verdict out of its column.
    \"\"\"
    plain = [c.strip() for c in re.split(r"(?<!\\\\)\\|", line)]
    if plain and not plain[0]:
        plain = plain[1:]
    if plain and not plain[-1]:
        plain = plain[:-1]
    readings = [_split_audit_table_row(line)]
    if plain != readings[0]:
        readings.append(plain)
    return [cells for cells in readings if len(cells) >= 8]


def _is_strict_nonneg_int("""),
("""    is_negated_verdict = _NEGATED_VERDICT_JSON_RE.search(verdict_norm) is not None
    is_falsified = ("FALSIFIED" in verdict_norm) and (not is_negated_verdict)
""", """    is_falsified = "FALSIFIED" in _without_negated_verdicts(verdict_norm)
"""),
("""    content = _read_regular_utf8(path)
    table_rows: list[tuple[int, list[str]]] = []
    for lineno, line in enumerate(content.splitlines(), start=1):
        s = line.strip()
        if not s.startswith("|") or s.startswith("|---") or s.startswith("| ---"):
            continue
        cells = [c.strip() for c in s.strip("|").split("|")]
        if len(cells) >= 8:
            table_rows.append((lineno, cells))
""", """    content = _read_regular_utf8(path, max_bytes=MAX_AUDIT_LOG_BYTES)
    table_rows: list[tuple[int, list[list[str]]]] = []
    # Only LF, CRLF and CR end a line here: `str.splitlines` would also cut a row at U+2028 or a form feed.
    for lineno, line in enumerate(content.replace("\\r\\n", "\\n").replace("\\r", "\\n").split("\\n"), start=1):
        s = line.strip()
        if not s.startswith("|") or s.startswith("|---") or s.startswith("| ---"):
            continue
        readings = _audit_row_readings(s)
        if readings:
            table_rows.append((lineno, readings))
"""),
("""    for lineno, cells in recent:
        verdict_cell = _normalize_text(cells[7])
        verdict_upper = verdict_cell.upper()
        # Skip preregistered (unclosed) rows and non-falsified verdicts
        if "PREREGISTERED" in verdict_upper and "FALSIFIED" not in verdict_upper:
            continue
        if _NEGATED_VERDICT_JSON_RE.search(verdict_upper) is not None:
            continue
        if not _has_non_negated(verdict_cell, _FALSIFIED_RE, strict_verdict=True):
            continue
        scanned_falsified_rows += 1
        row_id = cells[0].replace("*", "").strip() or f"line_{lineno}"
        # Do NOT let tag-stuffing inside cells[7] (e.g. 'FALSIFIED OBSTRUCTION FOUND') forge an obstruction proof!
        row_text = "Verdict: FALSIFIED. " + " | ".join(cells[3:7])
        res = detect_premature_closure(row_text, context=f"audit_log:{row_id}:L{lineno}")
        if res["risk_score"] > max_risk:
""", """    for lineno, readings in recent:
        # Skip rows that no reading closes as FALSIFIED (preregistered, passed, or negated verdicts)
        closed = [
            cells for cells in readings
            if _has_non_negated(_without_negated_verdicts(_normalize_text(cells[7])), _FALSIFIED_RE, strict_verdict=True)
        ]
        if not closed:
            continue
        scanned_falsified_rows += 1
        results: list[dict[str, Any]] = []
        for cells in closed:
            row_id = cells[0].replace("*", "").strip() or f"line_{lineno}"
            # Do NOT let tag-stuffing inside cells[7] (e.g. 'FALSIFIED OBSTRUCTION FOUND') forge an obstruction proof!
            row_text = "Verdict: FALSIFIED. " + " | ".join(cells[3:7])
            results.append(detect_premature_closure(row_text, context=f"audit_log:{row_id}:L{lineno}"))
        res = max(results, key=lambda r: r["risk_score"])
        if res["risk_score"] > max_risk:
"""),
])
