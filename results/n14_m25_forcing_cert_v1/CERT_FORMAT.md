# Forcing-certificate format v1 (frozen)

Producer: `meta-work/forcing_cert` (source `forcing_cert.c`). Verifier: `meta-work/verify_cert.py`, which is independent and shares no code with the producer. Driver: `meta-work/run_forcing_cert.sh`. Rules: proof-obstacles.md §3, Lemma FC0. Referee review: `reviews/forcing-cert-format.md`.

## Line format

One line per certified graph, four fields separated by single spaces, ending in `\n`:

```
<graph6> <M> <T> <X>
```

| field | grammar | meaning |
|---|---|---|
| graph6 | standard graph6, short form (n ≤ 62) | the graph G, exactly as geng printed it |
| M | `-` or `u-v(,u-v)*`, u < v, decimal without leading zeros | the matching M ⊆ E(G) |
| T | `-` or `Su-v(,Su-v)*`, S ∈ {F, D}, u < v | the propagation trace, in order |
| X | `d:v`, `f:v`, or `c:v0-v1-…-v(k−1)` | the contradiction reached |

The certificate file for a shard is the gzip (`-1`) of these lines, in geng output order. Graphs with no certificate go to a separate `nocert.g6` file, one graph6 per line.

## Semantics (what the verifier replays)

Start from H = G − M, with no forced edges. Apply the steps of T in order:

- `Fu-v` (rule i): uv ∈ E(H), uv is not yet forced, and u or v has current degree 2 in H. Mark uv forced.
- `Du-v` (rule ii): uv ∈ E(H), uv is not forced, and u or v already has two forced edges. Delete uv from H.

Then X must hold in the final state:

- `d:v`: deg_H(v) < 2.
- `f:v`: v has more than 2 forced edges.
- `c:…`: k distinct vertices with 3 ≤ k < n, each consecutive pair (and v(k−1)v0) a forced edge.

**Soundness (Lemma FC0).** Every Hamiltonian cycle Z of G − M contains every edge forced under (i) and avoids every edge deleted under (ii), by induction on the steps. Each X contradicts this. So a valid certificate means G − M is non-Hamiltonian, and therefore G is not MRH. The trace may contain more steps than strictly needed (whole propagation rounds are logged); that is harmless.

## Completeness of a run

A run (n, m, J) consists of shards i = 0..J−1, each `geng -C -d3 n m:m i/J | forcing_cert`. The claim "no MRH graph with n vertices and m edges" needs all of the following:

1. Every shard's certificate graph6 column equals that shard's geng stream, line by line: same strings, same order, same count, same SHA-256.
2. Every shard's `nocert.g6` is empty.
3. geng exits 0 and its `>Z` count equals the certificate count.
4. The geng binary's SHA-256 matches the pinned value.
5. The shard counts sum to the expected total.

The check is `verify_cert.py --run-dir DIR --n N --m M --expect-total T --geng-sha256 HEX`. The `-C -d3` pruning, and monotonicity in m, rest on separate arguments (reviewed in spec-check.md).

## Not covered

Branching certificates, FC′ cut certificates, and positive (MRH) claims are not covered. A non-empty `nocert.g6` means v1 cannot certify that graph. Stop and extend the format with a new review.

## Exit codes

- forcing_cert: 0 = ok; 2 = bad input (n > 31) or cannot open `-u` file; 3 = fatal internal limit (trace > 256 steps, cycle > 31 vertices). There is no silent truncation.
- verify_cert.py: 0 = verified; 1 = some failure; 2 = usage or I/O error.
