#!/bin/bash
# stdin: argument lines; run up to 12 at once
xargs -P 12 -L 1 timeout 100 python3 -B pde.py
