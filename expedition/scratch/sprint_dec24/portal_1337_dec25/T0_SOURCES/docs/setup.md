# New contributor setup

Start here for a working local test run or static-site build. You do not need
Lean, a GitHub account, API keys, or a deployment service for these checks.
Result-specific mathematical verifiers have their own requirements in the
[verification guide](verification.md); a site check is not a proof verification.

## Clone and install prerequisites

The tested baseline is **Ubuntu 24.04**, Python 3.12 and Pandoc 3.1.3, matching
the site CI runner. In a terminal:

```sh
sudo apt-get update
sudo apt-get install --no-install-recommends -y git python3 python3-venv pandoc
git clone --filter=blob:none https://github.com/1337isnot1337/solved-conjectures.git
cd solved-conjectures
python3 --version
pandoc --version
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install markdown-it-py==4.2.0
```

`--filter=blob:none` keeps the full commit history and downloads old versions of
files only when a command needs them. The clone is about 70 MB instead of 350 MB.
Leave the option out if you plan to search old file contents, for example with
`git log -p`, because each old version is then downloaded separately.

Run subsequent commands from this repository root, with the virtual environment
active. In a new terminal, return to the clone and run `. .venv/bin/activate`.
Use the virtual environment rather than installing into the operating system's
Python. When already running as root, omit `sudo` from the package commands.

On other platforms, install Git, **Python 3.12+** (with `venv` and pip), and
**Pandoc 3.x** first, following the [Python downloads](https://www.python.org/downloads/)
and [Pandoc installation instructions](https://pandoc.org/installing.html).
Older Linux distributions may package Pandoc 2.x; check the version rather than
assuming their default package is suitable. The commands here use a POSIX shell;
on Windows use WSL with Ubuntu 24.04 for this tested path.
Network access is required for cloning and installing dependencies, but not for
the local tests and build below.

## First successful test run

```sh
python3 scripts/check_readme_verification.py &&
python3 scripts/test_build_site.py &&
python3 scripts/test_check_lean_docs.py &&
python3 scripts/check_lean_docs.py
```

Each command must exit successfully; the unit tests end in `OK`. The README
check validates catalogue ranks and verification labels. The Markdown check
validates tracked documents, including math delimiters, tables and links.
`markdown-it-py` is required by that check, not by the static-site generator.

## Build and check the complete site

```sh
python3 scripts/build_site.py --base-url https://itsdavis.com/solved-conjectures/ &&
python3 scripts/check_site.py _site
```

The build writes `_site/` (ignored by Git). Only run the output check after a
successful build: a missing `build-manifest.json` usually means the build did
not finish. The generator requires an empty output directory or a previous
build from this generator. See the [site guide](../site/README.md) for a local
HTTP preview and the separate publication process. No web server is needed to
run these tests. A successful local build does not deploy the public website.

## Optional checks

- For a mathematical computation, choose its command in the
  [verification guide](verification.md) and install that entry's dependencies.
  There is no single lightweight command that verifies every result.
- For Lean, follow the [Lean reproduction instructions](../lean/README.md#reproduce).
  Lean and Mathlib downloads and the full build/kernel replay are separate from
  the quick test path above; they are not prerequisites for documentation work.
- The GitHub-rendered math comparison uses Pandoc, Git and an authenticated
  [GitHub CLI](https://cli.github.com/). It makes network requests, unlike the
  local Markdown check. After committing documentation edits, run:

  ```sh
  git fetch origin main
  python3 scripts/check_github_math.py --changed-since origin/main
  ```

  Authenticate the CLI normally if needed; do not put a token in source files.
  This check compares committed changes, not uncommitted working-tree edits.

The [setup audit](setup-audit.md) records the initial failures and the limits of
what was exercised.
