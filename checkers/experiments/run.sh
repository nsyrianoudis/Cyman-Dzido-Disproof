#!/bin/bash
# run.sh N M MOD JOBS [CFLAG]
# Exhaustive check of all graphs from `geng CFLAG -d3 N M:M`.
# CFLAG: -c = connected (default); -C = biconnected.
# Writes results/n${N}_m${M}_mrh_{c|C}/ (override with OUTDIR=).
# Restartable: completed slices (slices/R.done) are skipped.
# Requires: geng from nauty 2.8.9 on PATH, or $GENG; a compiled mrh next to this script (or $MRH).
set -euo pipefail
N=$1; M=$2; MOD=$3; JOBS=$4; CF=${5:--c}
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../.." && pwd)
GENG=${GENG:-$(command -v geng || true)}
MRH=${MRH:-$HERE/mrh}
if [ -z "${GENG}" ] || [ ! -x "$GENG" ]; then
  echo "run.sh: geng not found. Install nauty 2.8.9 and set GENG to the geng binary, or put geng on PATH." >&2
  exit 1
fi
if [ ! -x "$MRH" ]; then
  echo "run.sh: mrh binary not found at $MRH. Build with: gcc -O3 -march=native -o mrh mrh.c" >&2
  exit 1
fi
OUT=${OUTDIR:-$ROOT/results/n${N}_m${M}_mrh_${CF#-}}; mkdir -p "$OUT/slices"
echo "geng $CF -d3 -q $N $M:$M RES/$MOD | mrh   (RES=0..$((MOD-1)), $JOBS parallel; nauty 2.8.9)" > "$OUT/cmd.txt"
date -Iseconds >> "$OUT/started.txt"
seq 0 $((MOD-1)) | xargs -P $JOBS -I{} "$HERE/slice.sh" $N $M {} $MOD "$OUT" $CF
python3 "$HERE/collect.py" "$OUT"
