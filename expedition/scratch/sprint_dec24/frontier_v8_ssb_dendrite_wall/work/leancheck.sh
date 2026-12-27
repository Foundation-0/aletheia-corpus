W=$1; cd ~/Projects/atlas-clean-59233 && LP=$(for d in .lake/packages/*/.lake/build/lib/lean; do printf "%s:" "$PWD/$d"; done)
LEAN_PATH=$LP timeout 100 ~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean $W/deliverable/CurrentLimit.lean; echo "lean rc=$?"
