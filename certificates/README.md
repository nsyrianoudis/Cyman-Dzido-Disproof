# SAT certificates for a(10), a(11) and a(12)

The lower bounds a(10) ≥ 18, a(11) ≥ 20 and a(12) ≥ 22 are encoded as unsatisfiable CNFs:
there is no matching-robust Hamiltonian graph on n vertices with at most 2n-3 edges.
Each CNF was produced by the CEGAR encoder in `checkers/sat/` (v1 positional encoding for
n = 10 and n = 11; v2 with 2-factor cuts for n = 12). CaDiCaL 3.1.0 produced a DRAT proof
and an LRAT proof. The DRAT proofs were checked by drat-trim and the LRAT proofs by the
CakeML checker cake_lpr.

## What is in this directory

| instance | meaning | CNF | proofs in this repository |
|---|---|---|---|
| `n10_m17` | no MRH graph on 10 vertices with ≤ 17 edges | `n10_m17.cnf` | `n10_m17.drat.xz`, `n10_m17.lrat.xz` |
| `n11_m19` | no MRH graph on 11 vertices with ≤ 19 edges | `n11_m19.cnf` | not included (see below) |
| `n12_m21_v2` | no MRH graph on 12 vertices with ≤ 21 edges | `n12_m21_v2.cnf` | not included (see below) |

Each `*.sha256` file records SHA-256 hashes of the CNF and of the original (uncompressed and
gzip-compressed) proofs, as computed when the certificates were generated. For n = 10 the
same file also records hashes of the xz-compressed proofs shipped here. The `*.log` files are
the solver and checker transcripts.

To check the n = 10 proofs:

    xz -dk n10_m17.drat.xz n10_m17.lrat.xz
    drat-trim n10_m17.cnf n10_m17.drat
    cake_lpr n10_m17.cnf n10_m17.lrat

Or rebuild and check from scratch with `checkers/sat/certify.sh` (requires CaDiCaL, drat-trim
and cake_lpr on `PATH`, or `$CADICAL`, `$DRATTRIM`, `$CAKELPR`).

## Why the n = 11 and n = 12 proofs are not included

The compressed proofs together are well over 100 MB:

- n = 11: `n11_m19.drat.gz` is 104640899 bytes and `n11_m19.lrat.gz` is 160228282 bytes
  (about 105 MB + 160 MB gzip-compressed).
- n = 12: `n12_m21_v2.drat.gz` is 24080281 bytes and `n12_m21_v2.lrat.gz` is 53691535 bytes
  (about 24 MB + 54 MB gzip-compressed).

The CNFs, SHA-256 hashes and checker transcripts are included so the proofs can be verified
once obtained. The proof files are available on request from the author
(nsyrianoudis@gmail.com) and will be deposited on Zenodo together with this repository
(DOI placeholder in `CITATION.cff`).

Upper bounds a(10) ≤ 18, a(11) ≤ 20 and a(12) ≤ 22 are the explicit graphs in
`witnesses/n10_m18.g6`, `witnesses/n11_m20.g6` and `witnesses/n12_m22.g6` (and the SAT
witnesses under `witnesses/sat/`).
