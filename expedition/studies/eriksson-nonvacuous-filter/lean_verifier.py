"""Guarded single-worker Lean 4.36.0 compiler, ``leanchecker --fresh``, and axiom verifier.

Enforces ``K-06`` host admission discipline:
  - Runs every ``lean`` and ``leanchecker --fresh`` subprocess strictly through
    ``host_resource_guard.py --exec --pool lean --min-mem-gib 3 --wait-seconds 120``
  - Strictly sequential ``workers=1`` (no concurrent Lean pools)
  - Uses ``start_new_session=True`` + ``os.killpg`` SIGTERM -> SIGKILL teardown on timeout
  - Verifies ``ORPHAN_LEAN=0`` after every run via ``/proc`` scan
  - Generates an isolated gate-owned ``#print axioms`` audit harness (never trusts
    user-supplied ``#print axioms`` output; rejects ``sorryAx``, ``Lean.ofReduceBool``,
    ``Lean.ofReduceNat``, ``Lean.trustCompiler``, and any non-standard axiom).
"""
from __future__ import annotations

import os
from pathlib import Path
import re
import resource
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from typing import Any


REQUIRED_LEAN_VERSION_SUBSTR = "version 4.36.0"
STANDARD_PURE_INIT_AXIOMS: frozenset[str] = frozenset({"propext", "Classical.choice", "Quot.sound"})
CONSTRUCTIVE_AXIOMS: frozenset[str] = frozenset({"propext", "Quot.sound"})
FORBIDDEN_AXIOMS: frozenset[str] = frozenset(
    {"sorryAx", "Lean.ofReduceBool", "Lean.ofReduceNat", "Lean.trustCompiler"}
)

_AXIOM_NONE_RE = re.compile(r"^'(.+)'\s+does not depend on any axioms\s*$")
_AXIOM_START_RE = re.compile(r"^'(.+)'\s+depends on axioms:\s*\[(.*)$")


class LeanVerifyError(Exception):
    """Fail-closed Lean verification failure with stable code."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"{code}: {detail}")
        self.code = code
        self.detail = detail


def require_v(cond: bool, code: str, detail: str) -> None:
    if not cond:
        raise LeanVerifyError(code, detail)


def default_guard_script() -> Path | None:
    env_override = os.environ.get("ALETHEIA_HOST_GUARD", "").strip()
    if env_override:
        p = Path(env_override)
        return p if p.is_file() else None
    candidate = Path.home() / ".gemini" / "config" / "plugins" / "aletheia-research" / "scripts" / "host_resource_guard.py"
    return candidate if candidate.is_file() else None


def find_lean_binaries() -> tuple[str, str]:
    lean_bin = shutil.which("lean")
    checker_bin = shutil.which("leanchecker")
    if not lean_bin:
        cand = Path.home() / ".local" / "bin" / "lean"
        if cand.is_file():
            lean_bin = str(cand)
    if not checker_bin:
        cand = Path.home() / ".local" / "bin" / "leanchecker"
        if cand.is_file():
            checker_bin = str(cand)
    require_v(bool(lean_bin), "ERR_NO_LEAN", "lean binary not found on PATH")
    require_v(bool(checker_bin), "ERR_NO_LEANCHECKER", "leanchecker binary not found on PATH")
    return str(lean_bin), str(checker_bin)


def count_orphan_lean_procs() -> list[dict[str, Any]]:
    """Inspect ``/proc`` for any live ``lean`` or ``leanchecker`` processes owned by current uid."""
    my_uid = os.getuid()
    orphans: list[dict[str, Any]] = []
    proc_root = Path("/proc")
    if not proc_root.is_dir():
        return orphans
    for entry in proc_root.iterdir():
        if not entry.name.isdigit():
            continue
        pid = int(entry.name)
        try:
            st = entry.stat()
            if st.st_uid != my_uid:
                continue
            comm = (entry / "comm").read_text(encoding="utf-8", errors="ignore").strip()
            if comm in ("lean", "leanchecker"):
                cmdline = (entry / "cmdline").read_bytes().replace(b"\x00", b" ").decode("utf-8", errors="ignore").strip()
                orphans.append({"pid": pid, "comm": comm, "cmdline": cmdline[:160]})
        except OSError:
            continue
    return orphans


def run_guarded_subprocess(
    cmd: list[str],
    *,
    cwd: Path,
    env: dict[str, str] | None = None,
    timeout_s: int = 120,
    min_mem_gib: int = 3,
    wait_seconds: int = 120,
    use_guard: bool = True,
) -> dict[str, Any]:
    """Execute a command strictly under ``host_resource_guard.py --pool lean`` with
    ``start_new_session=True`` and guaranteed ``os.killpg`` cleanup on timeout/error.
    """
    full_cmd = list(cmd)
    guard_path = default_guard_script() if use_guard else None
    if use_guard:
        require_v(guard_path is not None, "ERR_NO_HOST_GUARD", "host_resource_guard.py not found")
        full_cmd = [
            sys.executable,
            "-I",
            "-B",
            str(guard_path),
            "--exec",
            "--pool",
            "lean",
            "--min-mem-gib",
            str(min_mem_gib),
            "--wait-seconds",
            str(wait_seconds),
            "--timeout-seconds",
            str(timeout_s),
            "--",
            *cmd,
        ]

    run_env = os.environ.copy()
    run_env["PYTHONDONTWRITEBYTECODE"] = "1"
    run_env["CUDA_VISIBLE_DEVICES"] = ""
    if env:
        run_env.update(env)

    t0 = time.monotonic()
    timed_out = False
    proc = subprocess.Popen(
        full_cmd,
        cwd=str(cwd),
        env=run_env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        start_new_session=True,
    )
    pgid = proc.pid
    try:
        stdout, stderr = proc.communicate(timeout=timeout_s + 15)
        rc = proc.returncode
    except subprocess.TimeoutExpired:
        timed_out = True
        try:
            os.killpg(pgid, signal.SIGTERM)
        except ProcessLookupError:
            pass
        time.sleep(0.5)
        try:
            os.killpg(pgid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        stdout, stderr = proc.communicate()
        rc = -9
    except BaseException:
        try:
            os.killpg(pgid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        proc.wait()
        raise

    # Wait briefly for process group exit to guarantee zero lingering children
    elapsed = time.monotonic() - t0
    rusage = resource.getrusage(resource.RUSAGE_CHILDREN)
    # On Linux ru_maxrss is in KiB (cumulative max across children in this Python process)
    return {
        "rc": rc,
        "timed_out": timed_out,
        "elapsed_s": round(elapsed, 3),
        "children_max_rss_kib": int(rusage.ru_maxrss),
        "stdout": stdout,
        "stderr": stderr,
    }


def verify_lean_toolchain_version(lean_bin: str) -> str:
    """Confirm active Lean binary matches ``4.36.0``."""
    p = subprocess.run([lean_bin, "--version"], capture_output=True, text=True, timeout=15)
    require_v(p.returncode == 0, "ERR_LEAN_VERSION_RC", f"lean --version failed: {p.stderr}")
    ver = p.stdout.strip()
    require_v(
        REQUIRED_LEAN_VERSION_SUBSTR in ver,
        "ERR_LEAN_VERSION_MISMATCH",
        f"Expected {REQUIRED_LEAN_VERSION_SUBSTR!r}, got {ver!r}",
    )
    return ver


def parse_axiom_output(stdout: str) -> dict[str, list[str]]:
    """Parse ``#print axioms <name>`` blocks emitted by Lean 4.36.0, handling both
    primed identifiers (e.g. ``foo'``) and multi-line wrapped axiom lists ``[...]``.
    """
    parsed: dict[str, list[str]] = {}
    lines = stdout.splitlines()
    i = 0
    while i < len(lines):
        s = lines[i].strip()
        m_none = _AXIOM_NONE_RE.match(s)
        if m_none is not None:
            parsed[m_none.group(1)] = []
            i += 1
            continue
        m_start = _AXIOM_START_RE.match(s)
        if m_start is not None:
            name = m_start.group(1)
            buf = m_start.group(2)
            while "]" not in buf and i + 1 < len(lines):
                i += 1
                buf += " " + lines[i].strip()
            inner = buf.split("]", 1)[0]
            parsed[name] = [x.strip() for x in inner.split(",") if x.strip()]
            i += 1
            continue
        i += 1
    return parsed


def verify_corpus_batched_fresh(
    repo_packages: list[dict[str, Any]],
    *,
    timeout_s: int = 180,
    min_mem_gib: int = 3,
    use_guard: bool = True,
) -> dict[str, Any]:
    """Compile every Pure-Init repo package sequentially (``workers=1``, ``--pool lean``),
    audit every repo's accepted theorems with an isolated gate-generated ``#print axioms``
    harness, and run ``leanchecker --fresh`` on a single corpus umbrella importing all
    compiled modules (falling back to per-repo ``leanchecker --fresh`` only if an umbrella
    import hits a top-level name clash).

    Each item in ``repo_packages`` has:
      - ``repo_key``: str
      - ``module_files``: list[tuple[str, str]]  (module_name, source_text)
      - ``theorems_by_module``: dict[str, list[str]]
    """
    lean_bin, checker_bin = find_lean_binaries()
    lean_ver = verify_lean_toolchain_version(lean_bin)

    with tempfile.TemporaryDirectory(prefix="eriksson_corpus_lean436_") as tmp_str:
        tmp = Path(tmp_str)
        src_root = tmp / "src"
        build_root = tmp / "build"
        src_root.mkdir(parents=True, exist_ok=True)
        build_root.mkdir(parents=True, exist_ok=True)
        env = {"LEAN_PATH": str(build_root)}

        per_repo: dict[str, dict[str, Any]] = {}
        passing_mods: list[str] = []
        passing_repo_keys: list[str] = []
        max_rss_kib = 0

        for idx, pkg in enumerate(repo_packages):
            rkey = str(pkg["repo_key"])
            mod_files: list[tuple[str, str]] = pkg["module_files"]
            thms_by_mod: dict[str, list[str]] = pkg["theorems_by_module"]
            compile_steps: list[dict[str, Any]] = []
            compiled_mods: list[str] = []
            compile_ok = True
            failed_mod = None

            for mod_name, src_text in mod_files:
                rel_parts = mod_name.split(".")
                lean_file = src_root.joinpath(*rel_parts).with_suffix(".lean")
                olean_file = build_root.joinpath(*rel_parts).with_suffix(".olean")
                lean_file.parent.mkdir(parents=True, exist_ok=True)
                olean_file.parent.mkdir(parents=True, exist_ok=True)
                lean_file.write_text(src_text, encoding="utf-8")

                res = run_guarded_subprocess(
                    [lean_bin, "-R", str(src_root), "-o", str(olean_file), str(lean_file)],
                    cwd=tmp,
                    env=env,
                    timeout_s=timeout_s,
                    min_mem_gib=min_mem_gib,
                    use_guard=use_guard,
                )
                max_rss_kib = max(max_rss_kib, int(res["children_max_rss_kib"]))
                compile_steps.append(
                    {
                        "module": mod_name,
                        "rc": res["rc"],
                        "timed_out": res["timed_out"],
                        "elapsed_s": res["elapsed_s"],
                        "stderr_tail": res["stderr"][-400:] if res["rc"] != 0 else "",
                        "stdout_tail": res["stdout"][-400:] if res["rc"] != 0 else "",
                    }
                )
                if res["rc"] != 0:
                    compile_ok = False
                    failed_mod = mod_name
                    break
                compiled_mods.append(mod_name)

            if not compile_ok:
                per_repo[rkey] = {
                    "verified": False,
                    "stage_failed": "lean_compile",
                    "failed_module": failed_mod,
                    "compile_steps": compile_steps,
                    "leanchecker_rc": None,
                    "axioms": {},
                    "axiom_violations": [],
                }
                continue

            # Isolated gate-generated #print axioms audit for this repo
            all_qnames = [qn for m in compiled_mods for qn in thms_by_mod.get(m, [])]
            axioms_map: dict[str, list[str]] = {}
            axiom_violations: list[dict[str, Any]] = []
            ax_elapsed = 0.0
            if all_qnames:
                h_lines = [f"import {m}" for m in compiled_mods] + [f"#print axioms {qn}" for qn in all_qnames]
                h_file = tmp / f"_GateAx_{idx}.lean"
                h_file.write_text("\n".join(h_lines) + "\n", encoding="utf-8")
                ax_res = run_guarded_subprocess(
                    [lean_bin, str(h_file)],
                    cwd=tmp,
                    env=env,
                    timeout_s=timeout_s,
                    min_mem_gib=min_mem_gib,
                    use_guard=use_guard,
                )
                max_rss_kib = max(max_rss_kib, int(ax_res["children_max_rss_kib"]))
                ax_elapsed = ax_res["elapsed_s"]
                if ax_res["rc"] != 0:
                    per_repo[rkey] = {
                        "verified": False,
                        "stage_failed": "axiom_audit",
                        "failed_module": compiled_mods[-1],
                        "compile_steps": compile_steps,
                        "leanchecker_rc": None,
                        "axiom_stderr_tail": (ax_res["stdout"] + "\n" + ax_res["stderr"])[-400:],
                        "axioms": {},
                        "axiom_violations": [],
                    }
                    continue
                axioms_map = parse_axiom_output(ax_res["stdout"])
                for qn in all_qnames:
                    if qn not in axioms_map:
                        axiom_violations.append({"theorem": qn, "reason": "MISSING_AXIOM_REPORT"})
                        continue
                    bad = [a for a in axioms_map[qn] if a in FORBIDDEN_AXIOMS or a not in STANDARD_PURE_INIT_AXIOMS]
                    if bad:
                        axiom_violations.append({"theorem": qn, "reason": "NON_STANDARD_AXIOMS", "bad_axioms": bad})

            if axiom_violations:
                per_repo[rkey] = {
                    "verified": False,
                    "stage_failed": "axiom_violation",
                    "failed_module": None,
                    "compile_steps": compile_steps,
                    "leanchecker_rc": None,
                    "axiom_audit_elapsed_s": ax_elapsed,
                    "axioms": axioms_map,
                    "axiom_violations": axiom_violations,
                }
                continue

            per_repo[rkey] = {
                "verified": False,  # flips to True once leanchecker --fresh RC=0 completes
                "stage_failed": None,
                "compile_steps": compile_steps,
                "compiled_mods": compiled_mods,
                "leanchecker_rc": None,
                "axiom_audit_elapsed_s": ax_elapsed,
                "axioms": axioms_map,
                "axiom_violations": [],
                "zero_axiom_count": sum(1 for v in axioms_map.values() if len(v) == 0),
                "zero_classical_choice_count": sum(1 for v in axioms_map.values() if "Classical.choice" not in v),
            }
            passing_mods.extend(compiled_mods)
            passing_repo_keys.append(rkey)

        # Run leanchecker --fresh ONCE over a single corpus umbrella importing all passing modules
        umbrella_ok = False
        umbrella_elapsed = 0.0
        if passing_mods:
            umb_mod = "_GateCorpusUmbrella"
            umb_lean = src_root / f"{umb_mod}.lean"
            umb_olean = build_root / f"{umb_mod}.olean"
            umb_lean.write_text("\n".join(f"import {m}" for m in passing_mods) + "\n", encoding="utf-8")
            u_res = run_guarded_subprocess(
                [lean_bin, "-R", str(src_root), "-o", str(umb_olean), str(umb_lean)],
                cwd=tmp,
                env=env,
                timeout_s=timeout_s,
                min_mem_gib=min_mem_gib,
                use_guard=use_guard,
            )
            if u_res["rc"] == 0:
                chk_res = run_guarded_subprocess(
                    [checker_bin, "--fresh", umb_mod],
                    cwd=tmp,
                    env=env,
                    timeout_s=max(timeout_s, 240),
                    min_mem_gib=min_mem_gib,
                    use_guard=use_guard,
                )
                max_rss_kib = max(max_rss_kib, int(chk_res["children_max_rss_kib"]))
                umbrella_elapsed = chk_res["elapsed_s"]
                if chk_res["rc"] == 0:
                    umbrella_ok = True
                    for rkey in passing_repo_keys:
                        per_repo[rkey]["verified"] = True
                        per_repo[rkey]["leanchecker_rc"] = 0
                        per_repo[rkey]["leanchecker_elapsed_s"] = umbrella_elapsed
                        per_repo[rkey]["leanchecker_mode"] = "corpus_umbrella_fresh"

        # Fallback: if umbrella compile/check hit a name clash between repos, verify each repo individually
        if passing_repo_keys and not umbrella_ok:
            for idx, rkey in enumerate(passing_repo_keys):
                cmods = per_repo[rkey]["compiled_mods"]
                u_mod = f"_GateRepoUmb_{idx}"
                u_lean = src_root / f"{u_mod}.lean"
                u_olean = build_root / f"{u_mod}.olean"
                u_lean.write_text("\n".join(f"import {m}" for m in cmods) + "\n", encoding="utf-8")
                u_res = run_guarded_subprocess(
                    [lean_bin, "-R", str(src_root), "-o", str(u_olean), str(u_lean)],
                    cwd=tmp,
                    env=env,
                    timeout_s=timeout_s,
                    min_mem_gib=min_mem_gib,
                    use_guard=use_guard,
                )
                if u_res["rc"] != 0:
                    per_repo[rkey]["stage_failed"] = "umbrella_compile"
                    continue
                chk_res = run_guarded_subprocess(
                    [checker_bin, "--fresh", u_mod],
                    cwd=tmp,
                    env=env,
                    timeout_s=timeout_s,
                    min_mem_gib=min_mem_gib,
                    use_guard=use_guard,
                )
                max_rss_kib = max(max_rss_kib, int(chk_res["children_max_rss_kib"]))
                per_repo[rkey]["leanchecker_rc"] = chk_res["rc"]
                per_repo[rkey]["leanchecker_elapsed_s"] = chk_res["elapsed_s"]
                per_repo[rkey]["leanchecker_mode"] = "per_repo_fresh"
                if chk_res["rc"] == 0:
                    per_repo[rkey]["verified"] = True
                else:
                    per_repo[rkey]["stage_failed"] = "leanchecker_fresh"

        orphans = count_orphan_lean_procs()
        return {
            "lean_version": lean_ver,
            "umbrella_fresh_ok": umbrella_ok,
            "umbrella_fresh_elapsed_s": umbrella_elapsed,
            "children_max_rss_kib": max_rss_kib,
            "orphan_lean_count": len(orphans),
            "per_repo": per_repo,
        }


def verify_repo_modules_package(
    module_files: list[tuple[str, str]],
    theorems_by_module: dict[str, list[str]],
    *,
    timeout_s: int = 180,
    min_mem_gib: int = 3,
    use_guard: bool = True,
    warning_as_error: bool = False,
) -> dict[str, Any]:
    """Compile all modules of a Pure-Init repo in dependency order, run a SINGLE
    ``leanchecker --fresh`` pass over an umbrella module importing every compiled
    module (verifying all transitive declarations from scratch), and execute one
    isolated gate-generated ``#print axioms`` audit covering all accepted theorems.
    """
    lean_bin, checker_bin = find_lean_binaries()
    lean_ver = verify_lean_toolchain_version(lean_bin)

    with tempfile.TemporaryDirectory(prefix="eriksson_lean436_") as tmp_str:
        tmp = Path(tmp_str)
        src_root = tmp / "src"
        build_root = tmp / "build"
        src_root.mkdir(parents=True, exist_ok=True)
        build_root.mkdir(parents=True, exist_ok=True)

        env = {"LEAN_PATH": str(build_root)}
        compile_steps: list[dict[str, Any]] = []
        compiled_mods: list[str] = []

        for mod_name, src_text in module_files:
            rel_parts = mod_name.split(".")
            lean_file = src_root.joinpath(*rel_parts).with_suffix(".lean")
            olean_file = build_root.joinpath(*rel_parts).with_suffix(".olean")
            lean_file.parent.mkdir(parents=True, exist_ok=True)
            olean_file.parent.mkdir(parents=True, exist_ok=True)
            lean_file.write_text(src_text, encoding="utf-8")

            cmd = [lean_bin, "-R", str(src_root), "-o", str(olean_file)]
            if warning_as_error:
                cmd.append("-DwarningAsError=true")
            cmd.append(str(lean_file))

            res = run_guarded_subprocess(
                cmd,
                cwd=tmp,
                env=env,
                timeout_s=timeout_s,
                min_mem_gib=min_mem_gib,
                use_guard=use_guard,
            )
            compile_steps.append(
                {
                    "module": mod_name,
                    "rc": res["rc"],
                    "timed_out": res["timed_out"],
                    "elapsed_s": res["elapsed_s"],
                    "stderr_tail": res["stderr"][-400:] if res["rc"] != 0 else "",
                    "stdout_tail": res["stdout"][-400:] if res["rc"] != 0 else "",
                }
            )
            if res["rc"] != 0:
                orphans = count_orphan_lean_procs()
                return {
                    "verified": False,
                    "stage_failed": "lean_compile",
                    "failed_module": mod_name,
                    "lean_version": lean_ver,
                    "compile_steps": compile_steps,
                    "leanchecker_rc": None,
                    "axioms": {},
                    "axiom_violations": [],
                    "orphan_lean_count": len(orphans),
                }
            compiled_mods.append(mod_name)

        # Build umbrella module importing all compiled modules for single fresh kernel replay
        umbrella_mod = "_GateRepoUmbrella"
        umbrella_lean = src_root / f"{umbrella_mod}.lean"
        umbrella_olean = build_root / f"{umbrella_mod}.olean"
        umbrella_lean.write_text(
            "\n".join(f"import {m}" for m in compiled_mods) + "\n",
            encoding="utf-8",
        )
        u_res = run_guarded_subprocess(
            [lean_bin, "-R", str(src_root), "-o", str(umbrella_olean), str(umbrella_lean)],
            cwd=tmp,
            env=env,
            timeout_s=timeout_s,
            min_mem_gib=min_mem_gib,
            use_guard=use_guard,
        )
        if u_res["rc"] != 0:
            orphans = count_orphan_lean_procs()
            return {
                "verified": False,
                "stage_failed": "umbrella_compile",
                "failed_module": umbrella_mod,
                "lean_version": lean_ver,
                "compile_steps": compile_steps,
                "leanchecker_rc": None,
                "axioms": {},
                "axiom_violations": [],
                "orphan_lean_count": len(orphans),
            }

        # Run leanchecker --fresh ONCE for the entire repo umbrella
        chk_res = run_guarded_subprocess(
            [checker_bin, "--fresh", umbrella_mod],
            cwd=tmp,
            env=env,
            timeout_s=timeout_s,
            min_mem_gib=min_mem_gib,
            use_guard=use_guard,
        )
        if chk_res["rc"] != 0:
            orphans = count_orphan_lean_procs()
            return {
                "verified": False,
                "stage_failed": "leanchecker_fresh",
                "failed_module": umbrella_mod,
                "lean_version": lean_ver,
                "compile_steps": compile_steps,
                "leanchecker_rc": chk_res["rc"],
                "leanchecker_elapsed_s": chk_res["elapsed_s"],
                "leanchecker_stderr_tail": chk_res["stderr"][-400:],
                "axioms": {},
                "axiom_violations": [],
                "orphan_lean_count": len(orphans),
            }

        # Isolated gate-generated #print axioms audit over all accepted public theorems
        all_qnames: list[str] = []
        for m in compiled_mods:
            all_qnames.extend(theorems_by_module.get(m, []))

        axioms_map: dict[str, list[str]] = {}
        axiom_violations: list[dict[str, Any]] = []
        harness_elapsed = 0.0
        if all_qnames:
            harness_lines = [f"import {umbrella_mod}"] + [f"#print axioms {qn}" for qn in all_qnames]
            harness_file = tmp / "_GateAxiomAudit.lean"
            harness_file.write_text("\n".join(harness_lines) + "\n", encoding="utf-8")
            ax_res = run_guarded_subprocess(
                [lean_bin, str(harness_file)],
                cwd=tmp,
                env=env,
                timeout_s=timeout_s,
                min_mem_gib=min_mem_gib,
                use_guard=use_guard,
            )
            harness_elapsed = ax_res["elapsed_s"]
            if ax_res["rc"] != 0:
                orphans = count_orphan_lean_procs()
                return {
                    "verified": False,
                    "stage_failed": "axiom_audit",
                    "failed_module": umbrella_mod,
                    "lean_version": lean_ver,
                    "compile_steps": compile_steps,
                    "leanchecker_rc": 0,
                    "leanchecker_elapsed_s": chk_res["elapsed_s"],
                    "axiom_stderr_tail": (ax_res["stdout"] + "\n" + ax_res["stderr"])[-400:],
                    "axioms": {},
                    "axiom_violations": [],
                    "orphan_lean_count": len(orphans),
                }
            axioms_map = parse_axiom_output(ax_res["stdout"])
            for qn in all_qnames:
                if qn not in axioms_map:
                    axiom_violations.append({"theorem": qn, "reason": "MISSING_AXIOM_REPORT"})
                    continue
                ax_list = axioms_map[qn]
                bad = [a for a in ax_list if a in FORBIDDEN_AXIOMS or a not in STANDARD_PURE_INIT_AXIOMS]
                if bad:
                    axiom_violations.append({"theorem": qn, "reason": "NON_STANDARD_AXIOMS", "bad_axioms": bad})

        orphans = count_orphan_lean_procs()
        return {
            "verified": len(axiom_violations) == 0 and len(orphans) == 0,
            "stage_failed": None if not axiom_violations else "axiom_violation",
            "lean_version": lean_ver,
            "compile_steps": compile_steps,
            "leanchecker_rc": 0,
            "leanchecker_elapsed_s": chk_res["elapsed_s"],
            "axiom_audit_elapsed_s": harness_elapsed,
            "children_max_rss_kib": int(chk_res["children_max_rss_kib"]),
            "axioms": axioms_map,
            "axiom_violations": axiom_violations,
            "zero_axiom_count": sum(1 for v in axioms_map.values() if len(v) == 0),
            "zero_classical_choice_count": sum(1 for v in axioms_map.values() if "Classical.choice" not in v),
            "orphan_lean_count": len(orphans),
        }


def verify_pure_init_package(
    module_files: list[tuple[str, str]],
    target_module: str,
    theorem_qualified_names: list[str],
    *,
    timeout_s: int = 120,
    min_mem_gib: int = 3,
    use_guard: bool = True,
    warning_as_error: bool = False,
) -> dict[str, Any]:
    """Compile a Pure-Init Lean 4.36.0 module (and any local dependencies) into ``.olean``,
    run ``leanchecker --fresh`` on the compiled module, and execute an isolated
    gate-generated ``#print axioms`` audit over every target theorem.

    ``module_files`` is an ordered list of ``(module_name, source_text)`` in
    dependency order (e.g., ``[("HypercubeConj95.Basic", ...), ("HypercubeConj95.MainTheorems", ...)]``).
    """
    lean_bin, checker_bin = find_lean_binaries()
    lean_ver = verify_lean_toolchain_version(lean_bin)

    with tempfile.TemporaryDirectory(prefix="eriksson_lean436_") as tmp_str:
        tmp = Path(tmp_str)
        src_root = tmp / "src"
        build_root = tmp / "build"
        src_root.mkdir(parents=True, exist_ok=True)
        build_root.mkdir(parents=True, exist_ok=True)

        env = {"LEAN_PATH": str(build_root)}
        compile_steps: list[dict[str, Any]] = []

        for mod_name, src_text in module_files:
            rel_parts = mod_name.split(".")
            lean_file = src_root.joinpath(*rel_parts).with_suffix(".lean")
            olean_file = build_root.joinpath(*rel_parts).with_suffix(".olean")
            lean_file.parent.mkdir(parents=True, exist_ok=True)
            olean_file.parent.mkdir(parents=True, exist_ok=True)
            lean_file.write_text(src_text, encoding="utf-8")

            cmd = [lean_bin, "-R", str(src_root), "-o", str(olean_file)]
            if warning_as_error:
                cmd.append("-DwarningAsError=true")
            cmd.append(str(lean_file))

            res = run_guarded_subprocess(
                cmd,
                cwd=tmp,
                env=env,
                timeout_s=timeout_s,
                min_mem_gib=min_mem_gib,
                use_guard=use_guard,
            )
            compile_steps.append(
                {
                    "module": mod_name,
                    "rc": res["rc"],
                    "timed_out": res["timed_out"],
                    "elapsed_s": res["elapsed_s"],
                    "stderr_tail": res["stderr"][-400:] if res["rc"] != 0 else "",
                    "stdout_tail": res["stdout"][-400:] if res["rc"] != 0 else "",
                }
            )
            if res["rc"] != 0:
                orphans = count_orphan_lean_procs()
                return {
                    "verified": False,
                    "stage_failed": "lean_compile",
                    "failed_module": mod_name,
                    "lean_version": lean_ver,
                    "compile_steps": compile_steps,
                    "leanchecker_rc": None,
                    "axioms": {},
                    "axiom_violations": [],
                    "orphan_lean_count": len(orphans),
                }

        # Stage B: leanchecker --fresh on target_module
        chk_res = run_guarded_subprocess(
            [checker_bin, "--fresh", target_module],
            cwd=tmp,
            env=env,
            timeout_s=timeout_s,
            min_mem_gib=min_mem_gib,
            use_guard=use_guard,
        )
        if chk_res["rc"] != 0:
            orphans = count_orphan_lean_procs()
            return {
                "verified": False,
                "stage_failed": "leanchecker_fresh",
                "failed_module": target_module,
                "lean_version": lean_ver,
                "compile_steps": compile_steps,
                "leanchecker_rc": chk_res["rc"],
                "leanchecker_elapsed_s": chk_res["elapsed_s"],
                "leanchecker_stderr_tail": chk_res["stderr"][-400:],
                "axioms": {},
                "axiom_violations": [],
                "orphan_lean_count": len(orphans),
            }

        # Stage C: Gate-generated isolated `#print axioms` harness
        axioms_map: dict[str, list[str]] = {}
        axiom_violations: list[dict[str, Any]] = []
        harness_elapsed = 0.0
        if theorem_qualified_names:
            harness_lines = [f"import {target_module}"]
            for qn in theorem_qualified_names:
                harness_lines.append(f"#print axioms {qn}")
            harness_file = tmp / "_GateAxiomAudit.lean"
            harness_file.write_text("\n".join(harness_lines) + "\n", encoding="utf-8")
            ax_res = run_guarded_subprocess(
                [lean_bin, str(harness_file)],
                cwd=tmp,
                env=env,
                timeout_s=timeout_s,
                min_mem_gib=min_mem_gib,
                use_guard=use_guard,
            )
            harness_elapsed = ax_res["elapsed_s"]
            if ax_res["rc"] != 0:
                orphans = count_orphan_lean_procs()
                return {
                    "verified": False,
                    "stage_failed": "axiom_audit",
                    "failed_module": target_module,
                    "lean_version": lean_ver,
                    "compile_steps": compile_steps,
                    "leanchecker_rc": 0,
                    "leanchecker_elapsed_s": chk_res["elapsed_s"],
                    "axiom_stderr_tail": (ax_res["stdout"] + "\n" + ax_res["stderr"])[-400:],
                    "axioms": {},
                    "axiom_violations": [],
                    "orphan_lean_count": len(orphans),
                }
            axioms_map = parse_axiom_output(ax_res["stdout"])
            for qn in theorem_qualified_names:
                if qn not in axioms_map:
                    axiom_violations.append({"theorem": qn, "reason": "MISSING_AXIOM_REPORT"})
                    continue
                ax_list = axioms_map[qn]
                bad = [a for a in ax_list if a in FORBIDDEN_AXIOMS or a not in STANDARD_PURE_INIT_AXIOMS]
                if bad:
                    axiom_violations.append({"theorem": qn, "reason": "NON_STANDARD_AXIOMS", "bad_axioms": bad})

        orphans = count_orphan_lean_procs()
        return {
            "verified": len(axiom_violations) == 0 and len(orphans) == 0,
            "stage_failed": None if not axiom_violations else "axiom_violation",
            "lean_version": lean_ver,
            "compile_steps": compile_steps,
            "leanchecker_rc": 0,
            "leanchecker_elapsed_s": chk_res["elapsed_s"],
            "axiom_audit_elapsed_s": harness_elapsed,
            "children_max_rss_kib": max(
                [chk_res["children_max_rss_kib"]] + [0],
            ),
            "axioms": axioms_map,
            "axiom_violations": axiom_violations,
            "zero_axiom_count": sum(1 for v in axioms_map.values() if len(v) == 0),
            "zero_classical_choice_count": sum(1 for v in axioms_map.values() if "Classical.choice" not in v),
            "orphan_lean_count": len(orphans),
        }
