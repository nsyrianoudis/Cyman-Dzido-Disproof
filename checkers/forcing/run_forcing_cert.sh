#!/bin/bash
# run_forcing_cert.sh -- logged forcing run (certificate format v1, see CERT_FORMAT.md).
#   geng -C -d3 N M:M i/J  |  forcing_cert  |  gzip -1   for each shard i = 0..J-1, in parallel.
# Safety checks:
#   (i)   refuses an OUT directory that exists and is non-empty;
#   (ii)  no process-substitution race: the graph6 stream is hashed through a named pipe by a
#         sha256sum process that the shard explicitly waits for; the cert/nocert hashes are taken
#         from completed files;
#   (iii) the manifest records the geng count (">Z" line; geng is run WITHOUT -q) and the sha256 of
#         geng, forcing_cert, verify_cert.py, their sources, and this script;
#   (iv)  forcing_cert is run with no -3 and no -d (full search over all maximal matchings).
# Every pipeline component's exit status is checked; any failure marks the shard FAILED.
# Usage: run_forcing_cert.sh N M J OUTDIR      (env NICE, default 19)
set -euo pipefail
N=${1:?n} M=${2:?m} J=${3:?shards} OUT=${4:?outdir}
NICE_LVL=${NICE:-19}
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../.." && pwd)
GENG=${GENG:-$(command -v geng || true)}
if [ -z "${GENG}" ] || [ ! -x "$GENG" ]; then echo "run_forcing_cert.sh: geng not found (set GENG or PATH)." >&2; exit 1; fi
FC=$HERE/forcing_cert
VC=$HERE/verify_cert.py
if [ -e "$OUT" ] && [ -n "$(ls -A "$OUT" 2>/dev/null)" ]; then
  echo "run_forcing_cert: refusing non-empty OUT dir $OUT" >&2; exit 2
fi
mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd)
sha(){ sha256sum "$1" | awk '{print $1}'; }
{
  echo "format=forcing_cert v1 (CERT_FORMAT.md)"
  echo "n=$N m=$M shards=$J started=$(date)"
  echo "geng_cmd=$GENG -C -d3 $N $M:$M i/$J"
  echo "forcing_cert_cmd=$FC -u nocert.g6   (no -3, no -d)"
  echo "sha256_geng_bin=$(sha "$GENG")"
  if [ -f "${GENG_C:-}" ]; then echo "sha256_geng_c=$(sha "$GENG_C")"; fi
  echo "sha256_forcing_cert_bin=$(sha "$FC")"
  echo "sha256_forcing_cert_c=$(sha "$HERE/forcing_cert.c")"
  echo "sha256_verify_cert_py=$(sha "$VC")"
  echo "sha256_run_forcing_cert_sh=$(sha "$0")"
  echo "host=$(hostname) gcc=$(gcc --version | head -1)"
} > "$OUT/HEADER.txt"
cat "$OUT/HEADER.txt"
START=$(date +%s)
shard(){
  local i=$1 S=$OUT/shard$i
  mkdir -p "$S"
  local t0=$(date +%s)
  mkfifo "$S/g6.fifo"
  sha256sum < "$S/g6.fifo" | awk '{print $1}' > "$S/geng_graph6.sha256" &
  local shapid=$!
  set +e
  nice -n "$NICE_LVL" "$GENG" -C -d3 "$N" "$M:$M" "$i/$J" 2>"$S/geng.err" \
    | tee "$S/g6.fifo" \
    | nice -n "$NICE_LVL" "$FC" -u "$S/nocert.g6" 2>"$S/forcing.err" \
    | gzip -1 > "$S/certs.gz"
  local st=("${PIPESTATUS[@]}")
  wait "$shapid"; local shast=$?
  set -e
  rm -f "$S/g6.fifo"
  local status=OK
  for x in "${st[@]}" "$shast"; do [ "$x" = 0 ] || status=FAILED; done
  local gengZ=$(awk '/^>Z/{print $2}' "$S/geng.err")
  local certn=$(gzip -dc "$S/certs.gz" | wc -l)
  local nocertn=$(wc -l < "$S/nocert.g6")
  [ -n "$gengZ" ] || status=FAILED
  [ "$nocertn" = 0 ] || status="FAILED_NOCERT"
  [ "$gengZ" = "$certn" ] || status="FAILED_COUNT"
  {
    echo "shard=$i/$J"
    echo "status=$status"
    echo "pipestatus=${st[*]} sha256sum_status=$shast"
    echo "geng_count=$gengZ"
    echo "geng_Z_line=$(grep '^>Z' "$S/geng.err" || true)"
    echo "geng_graph6_sha256=$(cat "$S/geng_graph6.sha256")"
    echo "cert_lines=$certn"
    echo "cert_sha256=$(sha "$S/certs.gz")"
    echo "cert_bytes=$(wc -c < "$S/certs.gz")"
    echo "nocert_lines=$nocertn"
    echo "nocert_sha256=$(sha "$S/nocert.g6")"
    echo "forcing_stderr=$(tr '\n' ' ' < "$S/forcing.err")"
    echo "wall_s=$(( $(date +%s) - t0 ))"
    echo "finished=$(date)"
  } > "$S/manifest.txt"
  echo "shard $i/$J $status geng=$gengZ certs=$certn nocert=$nocertn"
}
pids=()
for i in $(seq 0 $((J-1))); do shard "$i" & pids+=($!); done
rc=0; for p in "${pids[@]}"; do wait "$p" || rc=1; done
END=$(date +%s)
{
  cat "$OUT/HEADER.txt"
  echo "wall_s=$((END-START)) finished=$(date)"
  tot=0; for i in $(seq 0 $((J-1))); do c=$(awk -F= '/^geng_count=/{print $2}' "$OUT/shard$i/manifest.txt"); tot=$((tot+${c:-0})); done
  echo "total_geng_count=$tot"
  for i in $(seq 0 $((J-1))); do echo "--- shard $i"; cat "$OUT/shard$i/manifest.txt"; done
} > "$OUT/MANIFEST.txt"
grep -q '^status=FAILED' "$OUT/MANIFEST.txt" && rc=1
echo "ALL DONE rc=$rc wall=$((END-START))s total=$(awk -F= '/^total_geng_count=/{print $2}' "$OUT/MANIFEST.txt") manifest=$OUT/MANIFEST.txt"
exit $rc
