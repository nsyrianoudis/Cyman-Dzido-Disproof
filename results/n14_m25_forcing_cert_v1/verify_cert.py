#!/usr/bin/env python3
"""verify_cert.py -- independent verifier for forcing_cert certificates (format v1).

Format and rules: meta-work/CERT_FORMAT.md (rules = proof-obstacles.md §3, Lemma FC0).
Shares no code with forcing.c / forcing_cert.c.

A certificate line  <graph6> <M> <T> <X>  is accepted iff: the graph6 string is strict;
M is a matching of G; replaying T from G-M, every step is legal at the moment it is applied;
and X is a genuine contradiction in the replayed state. Then G-M has no Hamiltonian cycle,
so G is not MRH.

Modes
  verify_cert.py [--n N --m M] [--geng CMD --geng-sha256 HEX] [--expect-count C] FILE...
      Verify certificate files. With --geng, also check COMPLETENESS: the graph6 column must
      equal geng's stdout line by line (same strings, order, count, SHA-256); geng must exit 0
      and its ">Z" count must equal the number of certificates.
  verify_cert.py --run-dir DIR --n N --m M --expect-total T --geng-sha256 HEX [--jobs K]
      Verify every shard 0..J-1 of a run_forcing_cert.sh output directory against its
      MANIFEST.txt (cert sha256, empty nocert, geng counts), re-running geng per shard,
      and check that the shard counts sum to T.
  verify_cert.py --selftest

Exit status: 0 = everything verified; 1 = some verification failure; 2 = usage or I/O error.
Never reports OK on zero certificates unless the expected count is explicitly 0.
"""
import argparse, gzip, hashlib, io, os, re, shlex, subprocess, sys
from concurrent.futures import ProcessPoolExecutor

# ---------------------------------------------------------------- parsing (strict)
def parse_g6(s):
    """Strict graph6 (n <= 62): exact length, chars 63..126, zero padding bits."""
    if not s or not all(63 <= ord(c) <= 126 for c in s):
        raise ValueError("graph6: empty or character outside 63..126")
    n = ord(s[0]) - 63
    if n > 62:
        raise ValueError("graph6: n > 62 (long form) not supported")
    nbits = n * (n - 1) // 2
    if len(s) != 1 + (nbits + 5) // 6:
        raise ValueError(f"graph6: length {len(s)} wrong for n={n}")
    bits = []
    for c in s[1:]:
        v = ord(c) - 63
        bits.extend((v >> i) & 1 for i in range(5, -1, -1))
    if any(bits[nbits:]):
        raise ValueError("graph6: non-zero padding bits")
    adj = [set() for _ in range(n)]
    k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                adj[i].add(j); adj[j].add(i)
            k += 1
    return n, adj

EDGE = re.compile(r"^(0|[1-9][0-9]?)-(0|[1-9][0-9]?)$")
STEP = re.compile(r"^([FD])(0|[1-9][0-9]?)-(0|[1-9][0-9]?)$")
VERT = re.compile(r"^(0|[1-9][0-9]?)$")

def parse_edge_list(field, n):
    if field == "-":
        return []
    out = []
    for tok in field.split(","):
        mt = EDGE.match(tok)
        if not mt:
            raise ValueError(f"bad edge token {tok!r}")
        u, v = int(mt.group(1)), int(mt.group(2))
        if not (u < v < n):
            raise ValueError(f"edge {tok} not u<v<n")
        out.append((u, v))
    return out

def parse_trace(field, n):
    if field == "-":
        return []
    out = []
    for tok in field.split(","):
        mt = STEP.match(tok)
        if not mt:
            raise ValueError(f"bad trace token {tok!r}")
        u, v = int(mt.group(2)), int(mt.group(3))
        if not (u < v < n):
            raise ValueError(f"trace edge {tok} not u<v<n")
        out.append((mt.group(1), u, v))
    return out

def parse_contra(field, n):
    if len(field) < 3 or field[1] != ":" or field[0] not in "dfc":
        raise ValueError(f"bad contradiction {field!r}")
    vs = field[2:].split("-") if field[0] == "c" else [field[2:]]
    for x in vs:
        if not VERT.match(x) or int(x) >= n:
            raise ValueError(f"bad vertex {x!r} in contradiction")
    vs = [int(x) for x in vs]
    return field[0], vs

# ---------------------------------------------------------------- graph class checks
def two_connected(n, adj):
    def connected_without(skip):
        start = next(v for v in range(n) if v != skip)
        seen, st = {start, skip}, [start]
        while st:
            for w in adj[st.pop()]:
                if w not in seen:
                    seen.add(w); st.append(w)
        return len(seen) == n
    return n >= 3 and all(connected_without(v) for v in range(n))

# ---------------------------------------------------------------- one certificate
def verify_line(line, want_n=None, want_m=None):
    """Return (g6, None) on success or (g6_or_None, error string)."""
    parts = line.split()
    if len(parts) != 4:
        return None, f"expected 4 fields, got {len(parts)}"
    g6, mf, tf, xf = parts
    n, adj0 = parse_g6(g6)
    m = sum(len(a) for a in adj0) // 2
    if want_n is not None and n != want_n:
        return g6, f"n={n}, expected {want_n}"
    if want_m is not None and m != want_m:
        return g6, f"m={m}, expected {want_m}"
    if want_n is not None:  # pinned class: geng -C -d3
        if min(len(a) for a in adj0) < 3:
            return g6, "min degree < 3"
        if not two_connected(n, adj0):
            return g6, "not 2-connected"
    M = parse_edge_list(mf, n)
    trace = parse_trace(tf, n)
    kind, xs = parse_contra(xf, n)

    used = set()
    for u, v in M:
        if v not in adj0[u]:
            return g6, f"M edge {u}-{v} is not an edge of G"
        if u in used or v in used:
            return g6, f"M is not a matching at {u}-{v}"
        used.update((u, v))
    adj = [set(a) for a in adj0]
    for u, v in M:
        adj[u].discard(v); adj[v].discard(u)
    forced = [set() for _ in range(n)]

    for typ, u, v in trace:
        if v not in adj[u]:
            return g6, f"step {typ}{u}-{v}: not an edge of the current graph"
        if typ == "F":                      # rule (i)
            if len(adj[u]) != 2 and len(adj[v]) != 2:
                return g6, f"step F{u}-{v}: no endpoint of current degree 2"
            if v in forced[u]:
                return g6, f"step F{u}-{v}: already forced"
            forced[u].add(v); forced[v].add(u)
        else:                               # rule (ii)
            if len(forced[u]) != 2 and len(forced[v]) != 2:
                return g6, f"step D{u}-{v}: no endpoint with two forced edges"
            if v in forced[u]:
                return g6, f"step D{u}-{v}: deletes a forced edge"
            adj[u].discard(v); adj[v].discard(u)

    if kind == "d":
        v = xs[0]
        return (g6, None) if len(adj[v]) < 2 else (g6, f"d:{v} but degree is {len(adj[v])}")
    if kind == "f":
        v = xs[0]
        return (g6, None) if len(forced[v]) > 2 else (g6, f"f:{v} but {len(forced[v])} forced edges")
    cyc, k = xs, len(xs)
    if not (3 <= k < n):
        return g6, f"cycle length {k} not in [3, n)"
    if len(set(cyc)) != k:
        return g6, "cycle repeats a vertex"
    for i in range(k):
        if cyc[(i + 1) % k] not in forced[cyc[i]]:
            return g6, f"cycle edge {cyc[i]}-{cyc[(i + 1) % k]} not forced"
    return g6, None

# ---------------------------------------------------------------- files
def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()

def verify_files(paths, n=None, m=None, geng_cmd=None, geng_sha=None, expect_count=None,
                 log=sys.stderr, max_print=20):
    """Return (ok, count, cert_graph6_sha256)."""
    errors, total, printed = 0, 0, 0
    def fail(msg):
        nonlocal errors, printed
        errors += 1
        if printed < max_print:
            log.write(f"FAIL {msg}\n"); printed += 1
    hcert = hashlib.sha256()
    proc, hgeng = None, hashlib.sha256()
    if geng_cmd:
        argv = shlex.split(geng_cmd)
        if geng_sha:
            try:
                got = sha256_file(argv[0])
            except OSError as e:
                fail(f"cannot hash geng binary {argv[0]}: {e}"); got = None
            if got is not None and got != geng_sha:
                fail(f"geng binary sha256 {got} != pinned {geng_sha}")
        try:
            proc = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        except OSError as e:
            fail(f"cannot run geng: {e}")
    for path in paths:
        try:
            fh = (io.TextIOWrapper(gzip.open(path, "rb"), encoding="ascii") if path.endswith(".gz")
                  else open(path, encoding="ascii"))
            with fh:
                for lineno, line in enumerate(fh, 1):
                    total += 1
                    g6 = None
                    try:
                        g6, err = verify_line(line.rstrip("\n"), n, m)
                    except Exception as e:      # any parse/index problem is a FAIL, not a crash
                        err = f"{type(e).__name__}: {e}"
                    if err:
                        fail(f"{path}:{lineno}: {err}")
                    first = line.split()[0] if line.split() else ""
                    hcert.update((first + "\n").encode("ascii", "replace"))
                    if proc:
                        raw = proc.stdout.readline()
                        if not raw:
                            fail(f"{path}:{lineno}: certificate beyond end of geng stream")
                            proc.stdout.close(); proc.wait(); proc = None
                            continue
                        hgeng.update(raw)
                        if raw.decode("ascii", "replace").rstrip("\n") != first:
                            fail(f"{path}:{lineno}: graph6 differs from geng line {lineno}")
        except Exception as e:                  # bad gzip, unreadable file, ...
            fail(f"{path}: {type(e).__name__}: {e}")
    certsha = hcert.hexdigest()
    if geng_cmd and proc is not None:
        rest = proc.stdout.read()
        if rest:
            fail(f"geng produced {rest.count(b'\n')} graphs with no certificate")
            hgeng.update(rest)
        err = proc.stderr.read().decode("ascii", "replace")
        rc = proc.wait()
        if rc != 0:
            fail(f"geng exited with status {rc}")
        z = re.search(r"^>Z (\d+) graphs", err, re.M)
        if not z:
            fail("geng printed no '>Z' count (run geng without -q)")
        elif int(z.group(1)) != total:
            fail(f"geng count {z.group(1)} != certificates {total}")
        if hgeng.hexdigest() != certsha:
            fail("graph6 SHA-256 of certificates differs from geng stream")
        log.write(f"verify_cert: geng {' '.join(shlex.split(geng_cmd)[1:])} count "
                  f"{z.group(1) if z else '?'} sha256 {hgeng.hexdigest()}\n")
    if expect_count is not None and total != expect_count:
        fail(f"{total} certificates, expected {expect_count}")
    if total == 0 and expect_count != 0:
        fail("no certificates (pass --expect-count 0 if that is intended)")
    ok = errors == 0
    log.write(f"verify_cert: {'OK' if ok else 'FAILED'} certificates {total} failures {errors} "
              f"graph6_sha256 {certsha}\n")
    return ok, total, certsha

# ---------------------------------------------------------------- run directory driver
def read_kv(path):
    d = {}
    with open(path) as f:
        for line in f:
            if "=" in line:
                k, v = line.rstrip("\n").split("=", 1)
                d.setdefault(k, v)
    return d

def _verify_shard(args):
    rundir, i, J, n, m, geng_bin, geng_sha = args
    sd = os.path.join(rundir, f"shard{i}")
    buf = io.StringIO()
    problems = []
    mf = os.path.join(sd, "manifest.txt")
    if not os.path.isfile(mf):
        return i, False, 0, f"shard{i}: missing manifest", ""
    man = read_kv(mf)
    cert = os.path.join(sd, "certs.gz")
    if not os.path.isfile(cert):
        problems.append("missing certs.gz")
    elif sha256_file(cert) != man.get("cert_sha256"):
        problems.append("certs.gz sha256 differs from manifest")
    nc = os.path.join(sd, "nocert.g6")
    if not os.path.isfile(nc) or os.path.getsize(nc) != 0:
        problems.append("nocert.g6 missing or NON-EMPTY (format does not cover those graphs: STOP)")
    if man.get("status") != "OK":
        problems.append(f"manifest status {man.get('status')}")
    try:
        expect = int(man.get("geng_count", ""))
    except ValueError:
        expect = None; problems.append("manifest has no geng_count")
    ok, cnt, sha = verify_files([cert], n, m, f"{geng_bin} -C -d3 {n} {m}:{m} {i}/{J}",
                                geng_sha, expect, log=buf)
    if sha != man.get("geng_graph6_sha256"):
        problems.append("graph6 sha256 differs from manifest geng_graph6_sha256")
    ok = ok and not problems
    return i, ok, cnt, "; ".join(problems), buf.getvalue()

def verify_run_dir(rundir, n, m, expect_total, geng_sha, jobs):
    head = read_kv(os.path.join(rundir, "MANIFEST.txt"))
    J = int(head["shards"]) if "shards" in head else int(re.search(r"shards=(\d+)", open(os.path.join(rundir, "MANIFEST.txt")).read()).group(1))
    geng_bin = re.search(r"geng_cmd=(\S+)", open(os.path.join(rundir, "MANIFEST.txt")).read()).group(1)
    if head.get("sha256_geng_bin") and head["sha256_geng_bin"] != geng_sha:
        print(f"FAIL manifest geng sha256 {head['sha256_geng_bin']} != pinned {geng_sha}")
        return 1
    tasks = [(rundir, i, J, n, m, geng_bin, geng_sha) for i in range(J)]
    total, allok = 0, True
    with ProcessPoolExecutor(max_workers=jobs) as ex:
        for i, ok, cnt, prob, log in ex.map(_verify_shard, tasks):
            sys.stdout.write(log)
            print(f"shard {i}/{J}: {'OK' if ok else 'FAILED'} certificates {cnt}" + (f" [{prob}]" if prob else ""))
            total += cnt; allok &= ok
    if total != expect_total:
        print(f"FAIL total {total} != expected {expect_total}"); allok = False
    print(f"verify_cert run-dir: {'OK' if allok else 'FAILED'} shards {J} total {total} expected {expect_total}")
    return 0 if allok else 1

# ---------------------------------------------------------------- self-test
def selftest():
    here = os.path.dirname(os.path.abspath(__file__))
    geng = os.path.abspath(os.path.join(here, "../tools/nauty2_8_9/geng"))
    fc = os.path.join(here, "forcing_cert")
    arrow2 = os.path.abspath(os.path.join(here, "../src/arrow2"))
    gsha = sha256_file(geng)
    tmp = os.path.join("/tmp", f"vc_selftest_{os.getpid()}")
    os.makedirs(tmp, exist_ok=True)
    fails = 0
    def check(name, cond):
        nonlocal fails
        print(f"selftest: {'ok  ' if cond else 'FAIL'} {name}")
        fails += 0 if cond else 1
    def certs_for(n, m):
        g = subprocess.run([geng, "-Cq", "-d3", str(n), f"{m}:{m}"], capture_output=True, text=True).stdout
        c = subprocess.run([fc], input=g, capture_output=True, text=True).stdout
        p = os.path.join(tmp, f"n{n}m{m}.certs"); open(p, "w").write(c)
        return g, c, p
    null = open(os.devnull, "w")
    for n, m in ((8, 13), (9, 15)):
        g, c, p = certs_for(n, m)
        ok, cnt, _ = verify_files([p], n, m, f"{geng} -C -d3 {n} {m}:{m}", gsha, None, log=null)
        check(f"n={n} m={m}: {cnt} certificates verify, complete vs geng", ok and cnt == len(g.split()))
        a2 = subprocess.run([arrow2], input=g, capture_output=True, text=True)
        check(f"n={n} m={m}: arrow2 ARROW 0", "ARROW 0" in a2.stderr)
    # soundness on known MRH graphs
    ext = os.path.abspath(os.path.join(here, "../results/referee_speccheck_n4-12/extremal_8_15.g6"))
    c = subprocess.run([fc], input=open(ext).read(), capture_output=True, text=True).stdout
    check("no certificate on the 10 MRH graphs n=8 m=15", c.strip() == "")
    # n=10 m=18 certified graphs are non-MRH
    g = subprocess.run([geng, "-Cq", "-d3", "10", "18:18"], capture_output=True, text=True).stdout
    c = subprocess.run([fc], input=g, capture_output=True, text=True).stdout
    p = os.path.join(tmp, "n10m18.certs"); open(p, "w").write(c)
    ok, cnt, _ = verify_files([p], 10, 18, None, None, None, log=null)
    check(f"n=10 m=18: all {cnt} certificates verify", ok and cnt == 18436)
    a2 = subprocess.run([arrow2], input="".join(l.split()[0] + "\n" for l in c.splitlines()), capture_output=True, text=True)
    check("n=10 m=18: arrow2 ARROW 0 on certified graphs", "ARROW 0" in a2.stderr)
    # line mutations
    base = open(os.path.join(tmp, "n8m13.certs")).readline().rstrip("\n")
    g6, M, T, X = base.split()
    muts = {
        "graph6 char changed": f"{g6[:-1]}{'A' if g6[-1] != 'A' else 'B'} {M} {T} {X}",
        "graph6 trailing junk": f"{g6}AA {M} {T} {X}",
        "M not a matching": f"{g6} 0-1,0-2 {T} {X}",
        "F flipped to D": f"{g6} {M} D{T[1:]} {X}",
        "empty trace": f"{g6} {M} - {X}",
        "contradiction vertex out of range": f"{g6} {M} {T} d:99",
        "trace vertex out of range": f"{g6} {M} F0-77 {X}",
        "three fields": f"{g6} {M} {T}",
        "garbage": "%%% ~~ !! ??",
    }
    for name, line in muts.items():
        try:
            _, err = verify_line(line, 8, 13)
        except Exception as e:
            err = f"{type(e).__name__}"
        check(f"mutation rejected: {name}", err is not None)
    # file-level attacks (each must FAIL)
    p9 = os.path.join(tmp, "n9m15.certs")
    lines = open(p9).read().splitlines(True)
    def attack(name, content, cmd, expect=None):
        q = os.path.join(tmp, "attack.certs"); open(q, "w").write(content)
        ok, _, _ = verify_files([q], 9, 15, cmd, gsha, expect, log=null)
        check(f"file attack rejected: {name}", not ok)
    good = f"{geng} -C -d3 9 15:15"
    attack("last line deleted", "".join(lines[:-1]), good)
    attack("middle line deleted", "".join(lines[:100] + lines[101:]), good)
    attack("duplicated line", "".join(lines[:5] + lines[4:]), good)
    attack("two lines swapped", "".join(lines[:3] + [lines[4], lines[3]] + lines[5:]), good)
    attack("empty file, geng=false", "", "/bin/false")
    attack("empty file, nonexistent geng", "", "/nonexistent/geng -C -d3 9 15:15")
    attack("empty file, geng class with no graphs", "", f"{geng} -C -d3 9 40:40")
    attack("empty file, no geng", "", None)
    attack("wrong geng m", "".join(lines), f"{geng} -C -d3 9 16:16")
    attack("wrong expect-count", "".join(lines), good, expect=len(lines) + 1)
    q = os.path.join(tmp, "attack.certs.gz")
    with gzip.open(q, "wb") as f:
        f.write("".join(lines).encode())
    data = open(q, "rb").read(); open(q, "wb").write(data[: len(data) // 2])
    ok, _, _ = verify_files([q], 9, 15, good, gsha, None, log=null)
    check("file attack rejected: truncated gzip", not ok)
    ok, _, _ = verify_files([p9], 9, 15, good, "0" * 64, None, log=null)
    check("file attack rejected: wrong pinned geng sha256", not ok)
    print("selftest: " + ("all checks passed" if fails == 0 else f"FAILED ({fails})"))
    return 0 if fails == 0 else 1

# ---------------------------------------------------------------- main
def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("files", nargs="*")
    ap.add_argument("--n", type=int); ap.add_argument("--m", type=int)
    ap.add_argument("--geng", dest="geng_cmd"); ap.add_argument("--geng-sha256")
    ap.add_argument("--expect-count", type=int); ap.add_argument("--expect-total", type=int)
    ap.add_argument("--run-dir"); ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--selftest", action="store_true")
    a = ap.parse_args()
    if a.selftest:
        sys.exit(selftest())
    if a.run_dir:
        if None in (a.n, a.m, a.expect_total, a.geng_sha256):
            ap.error("--run-dir needs --n --m --expect-total --geng-sha256")
        sys.exit(verify_run_dir(a.run_dir, a.n, a.m, a.expect_total, a.geng_sha256, a.jobs))
    if not a.files:
        ap.print_usage(); sys.exit(2)
    ok, _, _ = verify_files(a.files, a.n, a.m, a.geng_cmd, a.geng_sha256, a.expect_count)
    sys.exit(0 if ok else 1)

if __name__ == "__main__":
    main()
