export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
export V=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/macro_patch_verify R=[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine
G="python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 8 --timeout-seconds 300 --"
TC=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0; L=$TC/bin/lean
mathlib() { export PATH=$TC/bin:$PATH; export LEAN_PATH=$(ls -d ~/sgbuild.zfRyEk/*/.lake/build/lib/lean | tr '\n' ':'); }
