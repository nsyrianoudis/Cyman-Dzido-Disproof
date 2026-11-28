# The Cyman–Dzido conjecture is false

Companion code and data for the paper

> Nicholas Syrianoudis, *The Cyman–Dzido conjecture on restricted size Ramsey numbers for \(P_3\) versus cycles is false*, 2026.

The preprint is in [`paper/`](paper/main.pdf) (`paper/main.tex`, `paper/refs.bib`). Nothing in this repository has been posted to arXiv or a journal yet.

For \(n\ge 4\), the restricted size Ramsey number \(a(n)=r^*(P_3,C_n)\) is the minimum number of edges of an \(n\)-vertex graph \(F\) such that every red/blue colouring of \(E(F)\) contains a red path on three vertices or a blue \(n\)-cycle. Equivalently, \(F-M\) is Hamiltonian for every matching \(M\) of \(F\) (the graph is *matching-robust Hamiltonian*, or MRH). Cyman and Dzido proved several exact values and bounds, and conjectured that \(a(n)=2n-2\) for every \(n\ge 10\) (Conjecture 8 of [arXiv:1706.08134](https://arxiv.org/abs/1706.08134); published in the *Electronic Journal of Graph Theory and Applications*, 2020). Their proofs are unaffected. This work shows that the conjecture is false.

## What the paper proves

- **Disproof.** \(a(n)\le 2n-3\) for every \(n\ge 17\). The two smallest counterexamples are an explicit 17-vertex graph with 31 edges and an explicit 18-vertex graph with 33 edges (graph6 codes in [`witnesses/`](witnesses/)).
- **Growth window.** \(\lceil 5n/3\rceil\le a(n)\) for every \(n\ge 7\), and \(a(n)\le\frac{20}{11}n+1\) for every \(n\ge 50\) (and for a list of smaller \(n\)). Thus \(\frac53\le\liminf a(n)/n\le\limsup a(n)/n\le\frac{20}{11}\).
- **Odd upper bound.** \(a(n)\le 2n-2\) for every odd \(n\ge 13\), which had been open.
- **Exact values.** \(a(10)=18\), \(a(11)=20\) and \(a(12)=22\): SAT proofs of the \(2n-3\) lower bound, checked by drat-trim (DRAT) and cake_lpr (LRAT). \(a(13)=24\), \(a(14)=26\) and \(a(15)=28\) are **computationally established by independent exhaustive searches**: two for \(n=13\) and \(n=15\), three implementations from two algorithm families for \(n=14\). All three were signed off by the project referee as "survives so far" (`reviews/a13.md` and `reviews/arrow1c-a14.md` §9 in the working tree). None of them is certified: the production runs produce no per-graph certificates. For \(n=14\) a certificate-logging forcing run has been generated, and its independent replay is in progress.
- **Ranges.** \(a(16)\in[27,30]\) and \(a(17)\in[29,31]\).

The upper bound \(a(n)\le 2n-3\) for \(n\ge 17\), the colouring \(\Leftrightarrow\) matching equivalence, and the lower bound \(\lceil 5n/3\rceil\) are formalized in Lean 4 with Mathlib, using only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The one external input is \(r(P_3,C_n)=n\) (Faudree–Lawrence–Parsons–Schelp, 1974), which is cited and not formalized.

Proofs and computations were reviewed by independent automated reviewing agents.

## License

Code (the Lean development, the checkers, and the scripts) is MIT-licensed. Data (witnesses, certificates, search summaries) and the paper text are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [`LICENSE`](LICENSE). Please cite this work as in [`CITATION.cff`](CITATION.cff). The DOI there is a placeholder until the archive is deposited on Zenodo.

## Layout

```
lean/            Lean 4 project (Mathlib pin in lake-manifest.json)
checkers/        C and Python MRH deciders, SAT encoder, forcing certificates
witnesses/       graph6 of every witness in the paper, plus sat_minima.csv
certificates/    SAT CNFs and hashes for a(10)–a(12); DRAT/LRAT proofs for a(10)
results/         summary/stats/sha256/cmd files for the n=13, 14 and 15 searches
paper/           main.tex, refs.bib, main.pdf
```

Nauty, Lean/Mathlib, CaDiCaL, drat-trim and cake_lpr are *not* bundled; they are standard tools, described below.

## How each claim maps to code and data

| Claim | Code | Data |
|---|---|---|
| Gadgets \(A\), \(B\), \(G_{12}\) are robust | Lean `CymanDzidoDisproof/KGadget{A,B,G12}.lean` (`decide +kernel`); also `checkers/verify_mrh.c` / `verify_mrh_g6.c` | `witnesses/gadget_A.g6`, `gadget_B.g6`, `gadget_G12.g6` (terminals in `witnesses/gadgets.txt`) |
| A cycle of robust gadgets is MRH (Theorem T) | `lean/CymanDzidoDisproof/TheoremT.lean`, `Glue.lean` | — |
| \(a(n)\le 2n-3\) for all \(n\ge 17\) | `lean/CymanDzidoDisproof/TheoremT.lean` (`exists_arrows_two_mul_sub_three`, `a17_le_31`, …) | `witnesses/n17_m31_G12A.g6`, `n18_m33.g6`, and the further cycle-gadget graphs through `n25_m47.g6` |
| \(a(24)\le 44=2n-4\), \(a(22)\le 40=2n-4\) | same gluing theorem | `witnesses/n24_m44.g6`, `n22_m40_G12G12.g6` |
| \(\lceil 5n/3\rceil\) lower bound | `lean/CymanDzido/LemmaA.lean` | — |
| Colouring condition \(\Leftrightarrow\) MRH | `lean/CymanDzidoDisproof/Robust.lean` (`arrowsP3Cn_iff_mrh`) | — |
| \(a(10)=18\), \(a(11)=20\), \(a(12)=22\) | `checkers/sat/cegar.py`, `cegar2.py`, `certify.sh`; witnesses checked by `verify_mrh` | `certificates/n10_m17.*`, `n11_m19.*`, `n12_m21_v2.*`; graphs in `witnesses/n10_m18.g6` etc. and `witnesses/sat/`; table `witnesses/sat_minima.csv` |
| \(a(13)=24\) | `checkers/arrow1.c`, `arrow2.c`, `experiments/mrh.c`, `forcing/forcing.c` | `results/n13_m23_*` (0 MRH among the 2-connected \(\delta\ge 3\) graphs with 23 edges; 17,234,985 such graphs) and `results/n13_m24_*` (3 MRH graphs with 24 edges); witnesses in `witnesses/n13_m24.g6` |
| \(a(14)=26\) | `arrow1 -c`, `forcing`, `experiments/mrh.c`: three independent implementations (two algorithm families) | `results/n14_m25_*` (0 MRH among 382,262,162 graphs with 25 edges); upper bound `witnesses/n14_m26_ladder.g6` |
| \(a(15)=28\) | `forcing` and `arrow1 -c`, two independent methods (two algorithm families), same `geng` universe | `results/n15_m27_*` (0 MRH among 9,346,574,203 graphs with 27 edges); upper bound `witnesses/n15_m28_odd.g6` |

`#print axioms` output for the disproof development is in [`lean/axioms-disproof.txt`](lean/axioms-disproof.txt). The corresponding commands are in [`lean/PrintAxiomsDisproof.lean`](lean/PrintAxiomsDisproof.lean). Every listed theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Building the Lean project

The toolchain pin is `leanprover/lean4:v4.33.0-rc2` ([`lean/lean-toolchain`](lean/lean-toolchain)). Mathlib is pinned to commit

```
51e6992efd06126df61a496bebf8f49482a4e129
```

in both [`lean/lakefile.toml`](lean/lakefile.toml) and [`lean/lake-manifest.json`](lean/lake-manifest.json). This snapshot of the project does not include a `.lake/` build cache (several gigabytes). After installing [elan](https://github.com/leanprover/elan) / Lean 4:

```sh
cd lean
lake exe cache get          # optional: download prebuilt Mathlib oleans
lake build
lake env lean PrintAxiomsDisproof.lean    # should match axioms-disproof.txt
```

Gadget robustness is checked by `decide +kernel` (no `native_decide`, no `sorry`). The generator `lean/gen/gen_kernel_gadgets.py` can regenerate `KGadgetA.lean`, `KGadgetB.lean` and `KGadgetG12.lean`.

## Building the checkers

```sh
cd checkers
make
```

This compiles `arrow1`, `arrow2`, `experiments/mrh`, `experiments/mrh32` (a 32-bit-safe variant used for the largest direct witness checks), `verify_mrh` (Held–Karp, edge-list input), `verify_mrh_g6` (independent lazy-branching checker, graph6 input), `forcing/forcing`, `forcing/forcing_cert`, `ind` and `sat/hitmatch.so`. There are no prebuilt binaries in the repository.

`arrow1c` in the recorded commands is `arrow1` invoked with the `-c` flag (a self-verifying local certificate prefilter; see the header of `checkers/arrow1.c`). It is not a separate source file. The flag `-f` (Lemma A prefilter) was not used for any \(n\ge 13\) search reported here.

To check a witness:

```sh
# graph6 on stdin, method 1 (enumerate Hamiltonian cycles, then a hitting matching)
./arrow1 -c < ../witnesses/n17_m31_G12A.g6

# all-maximal-matchings Held–Karp checker (n, m, then edge list)
python3 sat/g6_to_edges.py < ../witnesses/n17_m31_G12A.g6 | ./verify_mrh

# independent all-matchings checker used on the n=17 and n=18 single-edge deletions
./ind < ../witnesses/n17_m31_G12A.g6
```

`mrh -v` re-checks every rejection certificate with an independent Held–Karp subset DP.

## nauty 2.8.9 and `geng`

All exhaustive enumerations used [nauty](https://pallini.di.uniroma1.it/) version 2.8.9 (Nauty & Traces 2.8090). This repository does not ship nauty. Build it from the upstream 2.8.9 source and put `geng` on your `PATH`, or set `GENG` to the binary. The invocations, in the form recorded in `results/*/cmd.txt`, are:

```
geng -C -d3 -q N M:M RES/MOD     # 2-connected, min degree 3, exactly M edges, slice RES of MOD
geng -c -d3 -q N M:M RES/MOD     # connected rather than 2-connected
geng -C  -d3    N M:M i/J        # same, without -q, slice i of J  (forcing / arrow1c runs)
```

The `-C` / `-c` distinction does not change the set of MRH graphs (every MRH graph is 2-connected). It only changes the number of candidates. `geng`'s `res/mod` (or `i/J`) splitting partitions the generated class; per-part counts were summed and compared where a `-u` count was available.

The runners look up `geng` via `$GENG` or `PATH`:

```sh
export GENG=/path/to/nauty2_8_9/geng
```

## Reproducing the exhaustive searches

These runs are large. The n=13 search is quick; n=14 is hundreds of millions of graphs (hours on a few cores); n=15 is 9.35 billion graphs (a couple of hours on an 8-core machine in the original runs, or longer with fewer cores). Commands below are from the recorded `cmd.txt` files, expressed in terms of this repository's layout.

```sh
cd checkers
make
export GENG=/path/to/nauty2_8_9/geng

# n=13, m=23: no MRH graph. Several independent methods, two geng flags.
cd experiments
./run.sh 13 23 64 4 -C          # 17,234,985 graphs, MRH 0   -> results/n13_m23_mrh_C
./run.sh 13 23 64 4 -c          # 17,362,214 graphs, MRH 0   -> results/n13_m23_mrh_c
cd ..
./run_exh.sh 13 23 arrow1 3 -c  # same connected universe, ARROW 0
./run_exh.sh 13 23 arrow2 3 -c

# n=13, m=24: three MRH graphs, giving a(13)=24.
cd experiments
./run.sh 13 24 128 4 -c         # 122,795,707 graphs, MRH 3  -> results/n13_m24_mrh_c

# n=14, m=25: no MRH graph; with the 26-edge ladder, a(14)=26.
./run.sh 14 25 256 2 -C         # 382,262,162 graphs, MRH 0  -> results/n14_m25_mrh_C
cd ..
./run_exh.sh 14 25 arrow1c 4 -C
cd forcing
./run_forcing.sh 14 25 6        # first method: local forcing filter, 0 uncertified

# n=15, m=27: no MRH graph; with the 28-edge odd-family graph, a(15)=28.
cd ../forcing
./run_forcing.sh 15 27 6        # 9,346,574,203 graphs, no-certificate 0
cd ..
./run_exh.sh 15 27 arrow1c 4 -C # same universe, ARROW 0
```

A logged, independently verifiable variant of the forcing filter is `forcing/run_forcing_cert.sh` (format: `forcing/CERT_FORMAT.md`; verifier: `forcing/verify_cert.py`). The original n=14 and n=15 “meta forcing” counts in `results/` were produced by `forcing.c` itself, which emits no log of certificates; `forcing_cert.c` is the version intended for a checkable archive.

Small-n sanity check, which should recover \(a(n)=6,9,9,13,15,17,18,20,22\) for \(n=4,\dots,12\):

```sh
cd checkers/experiments
./small.sh
```

Recorded summaries, candidate counts and SHA-256 checksums of the (empty) “MRH found” files are in [`results/`](results/), with a short note in [`results/README.md`](results/README.md).

## Reproducing the SAT certificates

The encoder is in `checkers/sat/` (`cegar.py` / `cegar2.py`). It needs Python 3, [PySAT](https://pysathq.github.io/) with a CaDiCaL backend, and `hitmatch.so` (`make` in `checkers/` builds it). Checking a stored proof needs CaDiCaL 3.1.0, [drat-trim](https://github.com/marijnheule/drat-trim) and [cake_lpr](https://github.com/tanyongkiam/cake_lpr) on `PATH` (or `$CADICAL`, `$DRATTRIM`, `$CAKELPR`).

The n=10 DRAT and LRAT proofs are shipped, xz-compressed, in `certificates/`. To check them:

```sh
cd certificates
xz -dk n10_m17.drat.xz n10_m17.lrat.xz
drat-trim n10_m17.cnf n10_m17.drat
cake_lpr  n10_m17.cnf n10_m17.lrat
```

The n=11 and n=12 proofs are not in this repository: together they are several hundred megabytes even gzip-compressed (about 105 MB + 160 MB for n=11, and 24 MB + 54 MB for n=12). The CNFs, SHA-256 hashes of the CNFs and of the original proofs, and the solver/checker transcripts are included. The proof files are available on request from the author and will be deposited on Zenodo. Details are in [`certificates/README.md`](certificates/README.md).

## Witnesses

Graph6 files are in [`witnesses/`](witnesses/), with SHA-256 checksums in `witnesses/SHA256SUMS`. The paper’s headline counterexamples are:

```
n=17, m=31   PI??@owhc[Bo????G?]?Eo?o     witnesses/n17_m31_G12A.g6
n=18, m=33   Q?A]uo??A@kEWK????@?Bg?Y_@_  witnesses/n18_m33.g6
n=24, m=44   (Cyc(A,A,A,A))               witnesses/n24_m44.g6
gadget G12   K??EFB_f@wN?                 witnesses/gadget_G12.g6
```

Also included are the n=19–25 cycle-gadget graphs, the n=22 graph \(\mathrm{Cyc}(G_{12},G_{12})\) with 40 edges, the exact-value witnesses for \(n=10,\dots,15\), and the SAT model edge lists under `witnesses/sat/`.

## What is not included, and why

- **Nauty, Lean/Mathlib, SAT solvers and proof checkers.** Standard third-party tools; versions are recorded above.
- **The Lean `.lake/` cache and `archive-native/`.** Build artefacts, several gigabytes; rebuild with `lake`.
- **DRAT/LRAT proofs for a(11) and a(12).** Too large for a small public git repository; CNFs and hashes are here, proofs on request / Zenodo (see `certificates/README.md`).
- **Raw search logs, per-slice graph6 dumps, and forcing-certificate traces.** Tens of gigabytes. The searches that found no MRH graph produced empty output files, whose SHA-256 is that of the empty file (recorded in `results/`).
- **A public git remote or Zenodo DOI.** This tree is a local git repository with a single initial commit, ready to be pushed to a hosting site of the author’s choosing. The DOI in `CITATION.cff` is a placeholder.

## Citation

See [`CITATION.cff`](CITATION.cff). Author: Nicholas Syrianoudis, independent researcher, nsyrianoudis@gmail.com.
