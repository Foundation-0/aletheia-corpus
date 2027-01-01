#!/bin/bash
set -eu
sha256sum -c sources.sha256
sha256sum -c choice.sha256
python -B refit_u.py
cmp choice/model.py submission/model.py
find submission -type f | LC_ALL=C sort | xargs sha256sum > seal.sha256
sha256sum -c seal.sha256
