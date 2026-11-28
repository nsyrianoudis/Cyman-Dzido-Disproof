#!/bin/bash
# run_forcing.sh n m J
# All 2-connected min-degree-3 graphs (geng -C -d3 n m:m), split J ways, through forcing.
# Graphs that receive no local forcing certificate are written to nocert_*.g6 and, if any,
# decided exactly by arrow2 (see checkers/arrow2.c).
# Requires: geng from nauty 2.8.9 ($GENG or PATH), a compiled forcing in this directory,
# and checkers/arrow2 if any graph is uncertified.
set -euo pipefail
n=$1; m=$2; J=${3:-6}
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../.." && pwd)
GENG=${GENG:-$(command -v geng || true)}
FORCING=${FORCING:-$HERE/forcing}
ARROW2=${ARROW2:-$HERE/../arrow2}
if [ -z "${GENG}" ] || [ ! -x "$GENG" ]; then
  echo "run_forcing.sh: geng not found (set GENG or PATH)." >&2; exit 1
fi
if [ ! -x "$FORCING" ]; then
  echo "run_forcing.sh: forcing binary not found at $FORCING" >&2; exit 1
fi
D=${OUTDIR:-$ROOT/results/n${n}_m${m}_meta_forcing}
mkdir -p "$D"
echo "for i in 0..$((J-1)): geng -C -d3 $n $m:$m \$i/$J | forcing ; then arrow2 on survivors" > "$D/cmd.txt"
s=$(date +%s)
for ((i=0;i<J;i++)); do
  ( "$GENG" -C -d3 $n $m:$m $i/$J 2>"$D/geng_$i.err" | "$FORCING" > "$D/nocert_$i.g6" 2> "$D/forcing_$i.err" ) &
done
wait
cat "$D"/nocert_*.g6 > "$D/nocert.g6"
{
  echo "n=$n m=$m wall=$(( $(date +%s)-s ))s"
  cat "$D"/geng_*.err | awk '/generated/{t+=$2} END{print "generated",t}'
  cat "$D"/forcing_*.err | awk '{r+=$3; c+=$5} END{print "forcing read",r,"no-certificate",c}' | tr -d ,
  if [ -s "$D/nocert.g6" ] && [ -x "$ARROW2" ]; then
    echo "arrow2 MRH among no-cert: $("$ARROW2" < "$D/nocert.g6" 2>/dev/null | wc -l)"
  else
    echo "arrow2 MRH among no-cert: 0"
  fi
} > "$D/stats.txt"
(cd "$D" && sha256sum nocert.g6 cmd.txt > sha256.txt)
cat "$D/stats.txt"
