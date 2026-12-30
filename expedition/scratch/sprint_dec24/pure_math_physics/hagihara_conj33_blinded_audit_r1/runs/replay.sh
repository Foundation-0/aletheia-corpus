set -eu
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
W="$PWD"
export TMPDIR="$W"
S=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/hagihara_conj33_blinded_r1
D=$(mktemp -d "$W/replay.XXXXXXXX")
(cd "$S" && sha256sum -c SHA256SUMS && sha256sum SHA256SUMS)
cp -R "$S" "$D/base"
cp -R "$S" "$D/fixed"
chmod -R u+w "$D/base" "$D/fixed"
patch --batch --fuzz=0 -p1 -d "$D/fixed" < candidate_hardening.patch
for k in base fixed
do
  (cd "$D/$k" && sha256sum -c SHA256SUMS)
  bash "$D/$k/run_R4.sh" > "$D/$k.json" 2> "$D/$k.err"
  test ! -s "$D/$k.err"
  cmp "$S/R4.json" "$D/$k.json"
  (cd "$D/$k" && sha256sum -c SHA256SUMS)
done
python3 -I -B -W error "$D/base/build_cert.py" "$D/built.json"
cmp "$D/built.json" "$S/cert/wave2_certificate.json"
python3 -I -B independent_audit_conj33.py "$D/base/cert/wave2_certificate.json" > "$D/independent.json"
cmp "$D/independent.json" independent_audit_conj33.json
python3 -I -B adversarial_probe_conj33.py "$D/base" --r4 > "$D/parity.json"
cmp "$D/parity.json" audit_R4.json
python3 -I -B adversarial_probe_conj33.py "$D/base" > "$D/original_probes.json"
python3 -I -B adversarial_probe_conj33.py "$D/fixed" --strict > "$D/fixed_probes.json"
python3 -I -B -W error e1_prefix.py > "$D/extended.json"
cmp "$D/extended.json" e1_prefix.json
