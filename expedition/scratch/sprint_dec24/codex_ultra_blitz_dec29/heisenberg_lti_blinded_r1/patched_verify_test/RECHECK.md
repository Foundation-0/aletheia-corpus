# Exact certificate recheck

The verifier here already contains the signed-slot guard and the schema changes. Both verifiers read the 20 adjacent certificate files. No external packages are needed. Use a system interpreter supporting integer bit counts and process creation by fork. Run these commands from the extracted directory.

```bash
set -eu
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
sha256sum -c SHA256SUMS
for file in verify_heisenberg_lti.py independent_heisenberg_recheck.py
do
    python3 -I -B "$file" > "$file.base"
    python3 -I -O -B "$file" > "$file.opt"
    python3 -I -B -W error "$file" > "$file.warn"
    cmp "$file.base" "$file.opt"
    cmp "$file.base" "$file.warn"
    sha256sum "$file.base"
done
python3 -I -B mutate_heisenberg_lti.py
python3 -I -B check_boundaries_v2.py
python3 -I -B verify_heisenberg_lti.py --torus-check
```

The expected verifier output SHA-256 is `6c866004d53fac57e95d11acad651705bd2e6c7af3e4b98b816025ffff7d1e52`. The independent output SHA-256 is `f712002cac2e31399c5b0df4f294895b09dbfd9cbc5bcaa516b04bbb773c1dbf`. All three runs within each family must agree. Expect 20 valid certificates, 242 rejected mutations, five required boundary rejections in each mode, 25 further rejections, one accepted large-diagonal control and 14 successful torus identities.
