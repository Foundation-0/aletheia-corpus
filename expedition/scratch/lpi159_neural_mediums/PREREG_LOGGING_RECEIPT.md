# LPI-159 preregistration logging receipt
- Logged `PREREG-LPI-159-V1` in audit, ideas ledger, and queue; Stage-1 artifact predates logging.
- Prereg SHA-256: `f321a075cafb08f0df22dd01fface35641034013372f2258d33197e64fe52e97`.
- Queue: 19/25 active WIP as recorded; Stage-2 deferred; N0 and strictly non-Claude H4.
- R4 exit codes 0/0/0; AST asserts 0; experimental results identical, full outputs differ in runtime.
- Requested audit-check exited 2: `SAFETY_MAX_BYTES_WITHOUT_SCAN`, requires `--safety-scan`.
- Retry with `--safety-scan` exited 1: 393 leak findings, 30 safety findings; clean exit not achieved.
- See `SUMMARY_VIBE_STAGE1.md` and R4 run artifacts for results and diagnostics.
