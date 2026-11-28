#!/usr/bin/env python3
"""collect.py OUTDIR: verify all slices done, sum stats, write stats.txt, arrow.g6 (sorted), sha256.txt."""
import sys,os,re,glob,hashlib,datetime
out=sys.argv[1]; cmd=open(f"{out}/cmd.txt").read()
mod=int(re.search(r"RES=0\.\.(\d+)",cmd).group(1))+1
tot={k:0 for k in ["read","nonHam","rejected_by_matching","MRH"]}; secs=0; missing=[]
for r in range(mod):
    p=f"{out}/slices/{r}.done"
    if not os.path.exists(p): missing.append(r); continue
    s=open(p).read()
    secs+=float(re.search(r"secs=([\d.]+)",s).group(1))
    for k in tot: tot[k]+=int(re.search(rf"\b{k} (\d+)",s).group(1))
g=sorted(set(l.strip() for r in range(mod) if os.path.exists(f"{out}/slices/{r}.g6") for l in open(f"{out}/slices/{r}.g6") if l.strip()))
open(f"{out}/arrow.g6","w").write("".join(x+"\n" for x in g))
st=f"slices {mod} missing {missing}\n" + " ".join(f"{k} {v}" for k,v in tot.items()) + f"\nsum_slice_cpu_wall_secs {secs:.1f}\ncollected {datetime.datetime.now().isoformat()}\n"
open(f"{out}/stats.txt","w").write(st)
h=hashlib.sha256(open(f"{out}/arrow.g6","rb").read()).hexdigest()
open(f"{out}/sha256.txt","w").write(f"{h}  arrow.g6\n")
print(out, st.replace("\n"," | "))
