# a(14)=26: certified forcing run (n=14, m=25)

This directory holds the manifest, replay log, checksums and pinned sources for the
certified lower bound used in the paper: there is no matching-robust Hamiltonian graph
on 14 vertices with 25 edges. Combined with the 26-edge witness
`witnesses/n14_m26_ladder.g6` and monotonicity, a(14)=26.

The per-graph certificate archives (`shard*/certs.gz`) total about 4.9 GB and are **not**
shipped in this repository. Their SHA-256 hashes are recorded in `MANIFEST.txt` and
repeated in `SHA256SUMS`. Empty `nocert.g6` files (0 bytes) from the original run are
included.

## What was checked

- Generator: nauty 2.8.9 `geng -C -d3 14 25:25 i/6` (six shards).
- Producer: `forcing_cert` (no `-3`, no `-d`), one certificate per generated graph.
- Totals, re-summed from the six shards: 66,378,007 + 65,234,226 + 64,828,397 + 69,282,754 + 50,542,730 + 65,996,048 = 382,262,162 certificates. Every `nocert.g6` is empty.
- Replay: `verify_cert.py --run-dir … --n 14 --m 25 --expect-total 382262162 --geng-sha256 11db13e8400781e38da85e0ee400ace3e35f52887b9b860eebdbbecfb9bcd9c9`.
  Log in `VERIFY.log`: each shard `OK … failures 0`, graph6 SHA-256 matching the manifest;
  final line `verify_cert run-dir: OK shards 6 total 382262162 expected 382262162`, exit 0.
- The SHA-256 values of `verify_cert.py` (`b2990db8…`) and `forcing_cert` (binary `7d24953a…`,
  source `47b825ab…`) are those of the copies the independent internal reviewer rebuilt and tamper-tested.
  The reviewer did not re-run the replay itself; trust for the replay rests on this hash-pinned
  verifier and on `VERIFY.log`.

Pinned SHA-256 (also in `MANIFEST.txt`):

```
sha256_geng_bin          11db13e8400781e38da85e0ee400ace3e35f52887b9b860eebdbbecfb9bcd9c9
sha256_geng_c            6dda2361ade7714fe92ae94295f3376a50fe4c2f772840a075c54df65fba2287
sha256_forcing_cert_bin  7d24953ad9636d2cf36e2c5c0a4d1f19b5b4e2c165826d2dc01cc3ee20a44fae
sha256_forcing_cert_c    47b825abba162947b9a06db9dd389df9476b34819e49eea03dd398b4e71cbd0e
sha256_verify_cert_py    b2990db850244b96726e147beadf2248df5cbddf2263d6978e5bbe8f80e5244f
sha256_run_forcing_cert_sh 79887cabf8423ec60dd5b67125c0edd4da3af843505820493a992f71d88e31b0
```

The copies of `verify_cert.py`, `forcing_cert.c` and `run_forcing_cert.sh` in this directory
are byte-identical to the pinned sources. The copies under `checkers/forcing/` are the same
programs with only comment and path adjustments for a public checkout (they look for `geng`
on `PATH`). Use the copies here if you want the hashes to match the manifest.

## Regenerating the certificates

You need nauty 2.8.9 `geng` (the run pinned the binary hash above) and a C compiler.

```sh
# from the repository root
cc -O2 -o /tmp/forcing_cert results/n14_m25_forcing_cert_v1/forcing_cert.c
# then either use checkers/forcing/run_forcing_cert.sh (looks up geng on PATH),
# or the pinned script, with GENG pointed at your geng binary:
GENG=$(command -v geng) \
  bash checkers/forcing/run_forcing_cert.sh 14 25 6 /tmp/n14_m25_forcing_cert_v1
```

The pinned `run_forcing_cert.sh` in this directory hard-codes a development path for `geng`;
prefer the script in `checkers/forcing/`, or edit the `GENG=` line. The output directory must
be empty. Expect several gigabytes of `certs.gz` and, uncontended, on the order of an hour
on six cores (the original run finished in 607 seconds wall time).

## Replaying a certificate directory

After the archives are present (regenerated, or copied back as `shard0/certs.gz`, …,
`shard5/certs.gz` with the SHA-256 values in `SHA256SUMS`):

```sh
python3 results/n14_m25_forcing_cert_v1/verify_cert.py \
  --run-dir results/n14_m25_forcing_cert_v1 \
  --n 14 --m 25 --expect-total 382262162 \
  --geng-sha256 11db13e8400781e38da85e0ee400ace3e35f52887b9b860eebdbbecfb9bcd9c9 \
  --jobs 4
```

The verifier shares no code with the producer. It re-enumerates each shard with `geng`,
checks each certificate line, and compares graph6 SHA-256 values with the manifest.
A complete replay of the original archives took about 2 hours 45 minutes under shared load.
The format is specified in `CERT_FORMAT.md`.
