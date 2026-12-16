# Reproducing the local checks

Run `bash run_probe.sh` from this directory for the three isolated modes and `sha256sum -c probe.sha256` to check the saved digests. The probe has no dependencies beyond Python's standard library. The runner regenerates outputs and their checksum file. Check existing hashes before regeneration if comparing snapshots.

The other scripts are collection notes for the dated audit. They assume shell variables E for the expedition root, D for this directory, U for the public GitHub login and C for the temporary clone directory. The collection wrapper ran Python with `ulimit -v 149000` and `python3 -I -B`. These scripts are not an end-to-end replay. Collection included supplemental public API reads, filtered blob retrieval, source review and hand-written operator descriptions. The temporary trees, their per-tree metadata and the independent final user listing used by validate.py were removed after validation. The recorded API, branch tip, line locator and validation files remain.

The source survey records a score, path, line and nearest recognized definition for each selected locator. The score only guided inspection. The authored operator register and report carry the conclusions. Counts by file type are heuristic. A repeated snapshot digest establishes matching content only.
