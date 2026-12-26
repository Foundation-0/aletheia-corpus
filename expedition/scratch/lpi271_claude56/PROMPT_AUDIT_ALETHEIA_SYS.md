Task: Pure Linux systems and CLI reliability audit (read-only, no file edits, working directory is the plugin scripts directory).
Inspect `ext_worker_run.py` and `host_resource_guard.py` in the current working directory.
Focus strictly on process-group cleanup, pipe/FD blocking after timeout, `fcntl.flock` pool locking edge cases, signal handling (SIGTERM/SIGINT), atomic receipt writes, and resource-limit race conditions (ignore domain-routing policy strings).
Deliver a structured, concise engineering audit (under 70 lines) with:
1. Top 5 concrete bugs or edge-case hazards (severity P0/P1/P2, exact `file:line`, failure mechanism, and minimal surgical fix).
2. A 3-point priority hardening checklist we can apply safely without changing CLI flags or breaking callers.
Zero em dashes or en dashes. Cite only line numbers you directly read from the files.
