# The Cyman–Dzido conjecture is false

Companion code and data for the paper

> Nicholas Syrianoudis, *The Cyman–Dzido conjecture on restricted size Ramsey numbers for \(P_3\) versus cycles is false*, 2026.

The preprint is in [`paper/`](paper/main.pdf) (`paper/main.tex`, `paper/refs.bib`). Nothing in this repository has been posted to arXiv or a journal yet.

For \(n\ge 4\), the restricted size Ramsey number \(a(n)=r^*(P_3,C_n)\) is the minimum number of edges of an \(n\)-vertex graph \(F\) such that every red/blue colouring of \(E(F)\) contains a red path on three vertices or a blue \(n\)-cycle. Equivalently, \(F-M\) is Hamiltonian for every matching \(M\) of \(F\) (the graph is *matching-robust Hamiltonian*, or MRH). Cyman and Dzido proved several exact values and bounds, and conjectured that \(a(n)=2n-2\) for every \(n\ge 10\) (Conjecture 8 of [arXiv:1706.08134](https://arxiv.org/abs/1706.08134); published in the *Electronic Journal of Graph Theory and Applications*, 2020). Their proofs are unaffected. This work shows that the conjecture is false.

## What the paper proves

- **Disproof.** \(a(n)\le 2n-3\) for every \(n\ge 17\). The two smallest counterexamples are an explicit 17-vertex graph with 31 edges and an explicit 18-vertex graph with 33 edges (graph6 codes in [`witnesses/`](witnesses/)).
- **Growth window.** \(\lceil 5n/3\rceil\le a(n)\) for every \(n\ge 7\), and \(a(n)\le\frac{20}{11}n+1\) for every \(n\ge 50\) (and for a list of smaller \(n\)). Thus \(\frac53\le\liminf a(n)/n\le\limsup a(n)/n\le\frac{20}{11}\).
- **Odd upper bound.** \(a(n)\le 2n-2\) for every odd \(n\ge 13\), which had been open.
- **Exact values.** \(a(10)=18\), \(a(11)=20\) and \(a(12)=22\): SAT proofs of the \(2n-3\) lower bound, checked by drat-trim (DRAT) and cake_lpr (LRAT), and independently replayed by an independent internal reviewer with checkers rebuilt from source. Only UNSAT of each CNF is formally checked; see [Reproducing the SAT certificates](#reproducing-the-sat-certificates) for what lies outside. \(a(13)=24\) and \(a(15)=28\) are **computationally established by independent exhaustive searches** (two each). \(a(14)=26\) is **certified**: a forcing run logged a replayable certificate for each of the 382,262,162 graphs (six shards, empty no-certificate files); an independent verifier replayed every certificate, reported 0 failures, checked that each shard's graph6 SHA-256 matches the manifest, and exited 0. The verifier and certificate-generator hashes match versions the independent internal reviewer rebuilt and tamper-tested; the reviewer did not re-run the replay itself. See [`results/n14_m25_forcing_cert_v1/`](results/n14_m25_forcing_cert_v1/).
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
| \(a(14)=26\) (certified) | `forcing/forcing_cert` + `forcing/verify_cert.py` (382,262,162 per-graph certificates, 0 failures on replay); also three independent exhaustive searches (`arrow1 -c`, `forcing`, `experiments/mrh.c`) | Manifest, log, checksums and pinned verifier: `results/n14_m25_forcing_cert_v1/` (certificate files themselves are large and are regenerated, not shipped); upper bound `witnesses/n14_m26_ladder.g6` |
| \(a(15)=28\) | `forcing` and `arrow1 -c`, two independent methods (two algorithm families), same `geng` universe | `results/n15_m27_*` (0 MRH among 9,346,574,203 graphs with 27 edges); upper bound `witnesses/n15_m28_odd.g6` |
| Conjectures S, S′ hold only in the sparse form (\(m\le 2n\)); the unrestricted forms are false | Four independent maximal-matching enumerations (382,624 maximal matchings, each \(F-M\) Hamiltonian); structure check `paper/check_cex22.py` | `witnesses/n22_m73_S_counterexample.g6` (n=22, m=73, s=12), built from two copies of `witnesses/block11_m24.g6` |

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

A logged, independently verifiable variant of the forcing filter is `forcing/run_forcing_cert.sh` (format: `forcing/CERT_FORMAT.md`; verifier: `forcing/verify_cert.py`). The n=14, m=25 certified run used this producer. The manifest, replay log, checksums and the exact verifier and generator sources whose SHA-256 values are pinned in the manifest are in [`results/n14_m25_forcing_cert_v1/`](results/n14_m25_forcing_cert_v1/). The certificate files themselves total about 4.9 GB and are not in this repository; the README in that directory says how to regenerate them and how to replay the check. The earlier n=14 and n=15 “meta forcing” counts in `results/` were produced by `forcing.c`, which emits no log of certificates.

Small-n sanity check, which should recover \(a(n)=6,9,9,13,15,17,18,20,22\) for \(n=4,\dots,12\):

```sh
cd checkers/experiments
./small.sh
```

Recorded summaries, candidate counts and SHA-256 checksums of the (empty) “MRH found” files are in [`results/`](results/), with a short note in [`results/README.md`](results/README.md).

## Reproducing the SAT certificates

The encoder is in `checkers/sat/` (`cegar.py` / `cegar2.py`). It needs Python 3, [PySAT](https://pysathq.github.io/) with a CaDiCaL backend, and `hitmatch.so` (`make` in `checkers/` builds it). Checking a stored proof needs CaDiCaL 3.1.0, [drat-trim](https://github.com/marijnheule/drat-trim) and [cake_lpr](https://github.com/tanyongkiam/cake_lpr) on `PATH` (or `$CADICAL`, `$DRATTRIM`, `$CAKELPR`).

**What the encoding contains.** (C) the Hamiltonian cycle 0 1 … (n−1) 0 is present (WLOG, since MRH graphs are Hamiltonian); (D) a dihedral lex-leader constraint for that cycle (WLOG); (K) a sequential-counter bound |E| ≤ m; (G) every vertex is incident to a chord, i.e. δ ≥ 3. (G) is a genuine extra clause, valid because δ ≥ 3 is necessary for MRH; it is *not* implied by (C) and (K). (H_M) for each matching M in a finite family Ms, F − M is Hamiltonian. A finite family only weakens “for all M”, so UNSAT stays sound.

**What is formally checked.** Only the unsatisfiability of each CNF is formally checked (drat-trim and the verified checker cake_lpr). Outside the formal proof are: the WLOG steps (C) and (D), which were validated by brute-force tests (exhaustive for K_7, sampled for K_8–K_9) but not formally; the choice of the matching family Ms; and the reduction to n-vertex graphs, which uses r(P3,C_n)=n (Theorem 2 of the paper; Faudree et al. 1974).

**Independent replay.** An independent internal reviewer rebuilt drat-trim and cake_lpr from source (the rebuilt cake_lpr is bit-identical to the binary used originally) and replayed the checks: both report VERIFIED for n=10, 11, 12 and for an n=8 sanity instance. The n=10 and n=11 CNFs regenerate byte-identically from the encoder, and negative controls (truncated proofs, proofs applied to a satisfiable or altered CNF) are rejected. The n=13 SAT run returned UNSAT but has no checked proof yet, so it is not relied on; a(13)=24 rests on exhaustive search.

**Completeness test.** With the cardinality block removed and edge variables fixed to a dihedrally normalised labelling, the final CNFs accept: all 50 MRH graphs with 2n−1 = 19 edges at n=10 and all 184 with 21 edges at n=11; separately, the 2 extremal 18-edge graphs (n=10) and the 4 extremal 20-edge graphs (n=11); and the 8 extremal 22-edge graphs at n=12. None is excluded.

**Hashes.** The uncompressed proofs were deleted after checking; only compressed copies remain. SHA-256 (verified by an independent internal reviewer, and re-verified on 2026-11-30 against the published release files):

| file | SHA-256 |
|---|---|
| `n10_m17.cnf` | `2f6a11ab164dabcfe52fac87bd0102ef76d52dd0aea60b6faf8cdcd8c4dae01a` |
| `n10_m17.drat.gz` | `e4c648a3bdac2e18642095c586b84eb5839271e0140f5c9adf08a5fec010fc09` |
| `n10_m17.lrat.gz` | `58c24d96ba515a6b88a322c1835346335e5a614d290ce7aa35ad042b8333cd5a` |
| `n11_m19.cnf` | `3a7a2c8b95393cceec68317adfad1a952e5678f336156fc1becc0b7d8735d2d3` |
| `n11_m19.drat.gz` | `5a7507bbeb2402f8873de992a0fa928e06c907ebea355a2a6c32413d0226724c` |
| `n11_m19.lrat.gz` | `64fed618abd95b1824c89c3686051f54d4dcb3200b5506150dd443a77c911df5` |
| `n12_m21_v2.cnf` | `56454700ef3a6292539042bd6a0537d627cecafca0623fc3a34d68e55b15c737` |
| `n12_m21_v2.drat.gz` | `1e7e59290842b75b09f9f58dfa23b4ef3b3a98f5bb4e1f8960f6d2462173afcc` |
| `n12_m21_v2.lrat.gz` | `bfaddcf69c46d80ad658dc5827fe55f47411e286cf4aebac92e356db011e11ab` |

The n=10 DRAT and LRAT proofs are shipped, xz-compressed, in `certificates/`. To check them:

```sh
cd certificates
xz -dk n10_m17.drat.xz n10_m17.lrat.xz
drat-trim n10_m17.cnf n10_m17.drat
cake_lpr  n10_m17.cnf n10_m17.lrat
```

All six gzip-compressed proofs in the table above (n=10, 11, 12; DRAT and LRAT) are published, under exactly those names, as assets of the GitHub release [`sat-proofs-v1`](https://github.com/nsyrianoudis/Cyman-Dzido-Disproof/releases/tag/sat-proofs-v1), together with a `SHA256SUMS` file. They are release assets rather than git files because the n=11 proofs exceed GitHub's 100 MB per-file limit (about 105 MB + 160 MB for n=11, and 24 MB + 54 MB for n=12). To check, for example, n=11:

```sh
cd certificates
gh release download sat-proofs-v1 -R nsyrianoudis/Cyman-Dzido-Disproof   # or download from the release page
sha256sum -c SHA256SUMS
gunzip -k n11_m19.drat.gz n11_m19.lrat.gz
drat-trim n11_m19.cnf n11_m19.drat
cake_lpr  n11_m19.cnf n11_m19.lrat
```

Details are in [`certificates/README.md`](certificates/README.md).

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
- **DRAT/LRAT proofs for a(11) and a(12) inside git.** Too large for git (one file exceeds GitHub's 100 MB limit); they are assets of the release [`sat-proofs-v1`](https://github.com/nsyrianoudis/Cyman-Dzido-Disproof/releases/tag/sat-proofs-v1) instead (see `certificates/README.md`).
- **Raw search logs, per-slice graph6 dumps, and forcing-certificate traces.** Tens of gigabytes. The searches that found no MRH graph produced empty output files, whose SHA-256 is that of the empty file (recorded in `results/`).
- **A Zenodo DOI.** The DOI in `CITATION.cff` is a placeholder until the archive is deposited on Zenodo.

## Citation

See [`CITATION.cff`](CITATION.cff). Author: Nicholas Syrianoudis, independent researcher, nsyrianoudis@gmail.com.
