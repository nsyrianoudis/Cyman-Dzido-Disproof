# SAT certificates for a(10), a(11) and a(12)

The lower bounds a(10) ≥ 18, a(11) ≥ 20 and a(12) ≥ 22 are encoded as unsatisfiable CNFs:
there is no matching-robust Hamiltonian graph on n vertices with at most 2n-3 edges.
Each CNF was produced by the CEGAR encoder in `checkers/sat/` (v1 positional encoding for
n = 10 and n = 11; v2 with 2-factor cuts for n = 12). CaDiCaL 3.1.0 produced a DRAT proof
and an LRAT proof. The DRAT proofs were checked by drat-trim and the LRAT proofs by the
CakeML checker cake_lpr.

## What is in this directory

| instance | meaning | CNF | proofs |
|---|---|---|---|
| `n10_m17` | no MRH graph on 10 vertices with ≤ 17 edges | `n10_m17.cnf` | here: `n10_m17.drat.xz`, `n10_m17.lrat.xz`; release: `n10_m17.drat.gz`, `n10_m17.lrat.gz` |
| `n11_m19` | no MRH graph on 11 vertices with ≤ 19 edges | `n11_m19.cnf` | release: `n11_m19.drat.gz`, `n11_m19.lrat.gz` |
| `n12_m21_v2` | no MRH graph on 12 vertices with ≤ 21 edges | `n12_m21_v2.cnf` | release: `n12_m21_v2.drat.gz`, `n12_m21_v2.lrat.gz` |

"release" means the assets of the GitHub release [`sat-proofs-v1`](https://github.com/nsyrianoudis/Cyman-Dzido-Disproof/releases/tag/sat-proofs-v1).
The six `.gz` files there are exactly the files whose SHA-256 hashes are listed in Table 3 of the paper.
The release also carries `SHA256SUMS`.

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

## Where the n = 11 and n = 12 proofs are

The gzip-compressed proofs are too large to keep in git. `n11_m19.lrat.gz` is 160228282 bytes,
which exceeds GitHub's 100 MB per-file limit, and the four n = 11 and n = 12 files total about 342 MB.
They are therefore published as assets of the release [`sat-proofs-v1`](https://github.com/nsyrianoudis/Cyman-Dzido-Disproof/releases/tag/sat-proofs-v1), with
the n = 10 `.gz` proofs alongside them so that every file in the paper's hash table is in one place:

| file | bytes | SHA-256 |
|---|---|---|
| `n10_m17.drat.gz` | 3191648 | `e4c648a3bdac2e18642095c586b84eb5839271e0140f5c9adf08a5fec010fc09` |
| `n10_m17.lrat.gz` | 5746755 | `58c24d96ba515a6b88a322c1835346335e5a614d290ce7aa35ad042b8333cd5a` |
| `n11_m19.drat.gz` | 104640899 | `5a7507bbeb2402f8873de992a0fa928e06c907ebea355a2a6c32413d0226724c` |
| `n11_m19.lrat.gz` | 160228282 | `64fed618abd95b1824c89c3686051f54d4dcb3200b5506150dd443a77c911df5` |
| `n12_m21_v2.drat.gz` | 24080281 | `1e7e59290842b75b09f9f58dfa23b4ef3b3a98f5bb4e1f8960f6d2462173afcc` |
| `n12_m21_v2.lrat.gz` | 53691535 | `bfaddcf69c46d80ad658dc5827fe55f47411e286cf4aebac92e356db011e11ab` |

Each `.gz` file also decompresses to the uncompressed proof whose hash is recorded in the matching `*.sha256` file.
Downloading the release and checking it:

    gh release download sat-proofs-v1 -R nsyrianoudis/Cyman-Dzido-Disproof
    sha256sum -c SHA256SUMS
    gunzip -k n12_m21_v2.drat.gz n12_m21_v2.lrat.gz
    drat-trim n12_m21_v2.cnf n12_m21_v2.drat
    cake_lpr  n12_m21_v2.cnf n12_m21_v2.lrat

Upper bounds a(10) ≤ 18, a(11) ≤ 20 and a(12) ≤ 22 are the explicit graphs in
`witnesses/n10_m18.g6`, `witnesses/n11_m20.g6` and `witnesses/n12_m22.g6` (and the SAT
witnesses under `witnesses/sat/`).
