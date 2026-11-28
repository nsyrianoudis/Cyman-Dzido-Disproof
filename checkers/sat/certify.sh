#!/bin/bash
# certify.sh CNF : two independent certificate checks of an UNSAT CNF.
#  (1) CaDiCaL -> text DRAT -> drat-trim (backward check)
#  (2) CaDiCaL -> LRAT      -> cake_lpr (CakeML formally verified checker)
# Records sha256 of the CNF and proofs, then compresses the proofs with xz.
# Usage: certify.sh path/to/x.cnf
# Tools are taken from PATH, or from $CADICAL, $DRATTRIM, $CAKELPR.
set -eu
CADICAL=${CADICAL:-cadical}
DRATTRIM=${DRATTRIM:-drat-trim}
CAKELPR=${CAKELPR:-cake_lpr}
cnf=$1; base=${cnf%.cnf}
now(){ python3 -c "import time;print(time.time())"; }
el(){ python3 -c "import time;print(round(time.time()-$1,2))"; }
s=$(now); "$CADICAL" --binary=false -q "$cnf" "$base.drat" > "$base.cadical.log" 2>&1; ec=$?
echo "cadical_drat_exit $ec wall_s $(el $s)" >> "$base.cadical.log"
s=$(now); "$DRATTRIM" "$cnf" "$base.drat" -t 400000 > "$base.drattrim.log" 2>&1
echo "drattrim_wall_s $(el $s)" >> "$base.drattrim.log"
s=$(now); "$CADICAL" --lrat=true --binary=false -q "$cnf" "$base.lrat" > "$base.cadical_lrat.log" 2>&1; ec=$?
echo "cadical_lrat_exit $ec wall_s $(el $s)" >> "$base.cadical_lrat.log"
s=$(now); "$CAKELPR" "$cnf" "$base.lrat" > "$base.cakelpr.log" 2>&1
echo "cakelpr_wall_s $(el $s)" >> "$base.cakelpr.log"
sha256sum "$cnf" "$base.drat" "$base.lrat" > "$base.sha256"
ls -l "$base.drat" "$base.lrat" >> "$base.sha256"
xz -f "$base.drat" "$base.lrat"
sha256sum "$base.drat.xz" "$base.lrat.xz" >> "$base.sha256"
cat "$base.cadical.log" "$base.drattrim.log" "$base.cadical_lrat.log" "$base.cakelpr.log" \
  | tr '\r' '\n' | grep -aE "s (NOT )?VERIFIED|^s UNSAT|exit|wall" | tr '\n' ' '; echo
