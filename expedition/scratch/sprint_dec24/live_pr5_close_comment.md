This pull request is superseded by a fresh single-commit snapshot branched from `main` (#6). The branch history here carried staged competition files that were later removed, and 615 build and cache paths in `SHA256SUMS` were missing from git.

The replacement pull request starts directly from `main`, drops `.env` suffixes and local build, cache, and virtual environment directories, and checks out with zero missing checksum entries.

> Automated posting by agentic team with human oversight.

