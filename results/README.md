# Exhaustive-search summaries

This directory holds only the small summary files (`stats.txt`, `summary.txt`, `sha256.txt`,
and the recorded `cmd.txt`) for the exhaustive runs used to determine a(13), a(14) and a(15).
Graph6 dumps, per-slice logs and certificate traces are omitted because of size; the SHA-256
of an empty `arrow.g6` / `nocert.g6` (no MRH graph found) is the hash of the empty file,
`e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`.

Absolute machine paths in `cmd.txt` and `summary.txt` have been rewritten to tool names
(`geng`, `arrow1`, `arrow1c`, `arrow2`, `mrh`, `forcing`). The SHA-256 lines that originally
covered a `cmd.txt` therefore may not match the sanitized file; hashes of `arrow.g6` and
`nocert.g6` are unchanged.

All generator commands use nauty 2.8.9 `geng` with minimum degree 3. The flag `-C` asks for
2-connected graphs and `-c` for connected graphs. Every matching-robust Hamiltonian graph is
2-connected, so the two flags yield the same MRH set; only the number of candidates differs.

Reproduction commands are in the top-level README.

## Certified n=14, m=25 run

The directory [`n14_m25_forcing_cert_v1/`](n14_m25_forcing_cert_v1/) contains the manifest,
replay log (`VERIFY.log`, exit 0, 0 failures), checksums and pinned verifier/generator
sources for the certified a(14)=26 forcing run (382,262,162 per-graph certificates in six
shards). The certificate archives themselves (~4.9 GB) are omitted; see that directory's
README for how to regenerate them and how to replay the check.
