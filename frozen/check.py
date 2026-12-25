"""Check of the frozen statements.  Run inside the repository, with the script taken from the base:
    f=$(mktemp) && git show BASE:frozen/check.py > "$f" && python3 -I "$f" BASE      exit 0 OK, 1 differences, other: not complete
    python3 -I frozen/check.py --write                          writes frozen/base.txt from the clean HEAD"""
import hashlib, json, os, subprocess, sys, tempfile

# Settings
PKG = "."                       # folder of the Lake package inside the repository
LIBS = ["MoT", "MoTWeld"]           # root modules of the package's own libraries
SKIP = ["mathlib", "batteries", "aesop", "Qq", "proofwidgets", "importGraph",   # pinned packages that are not opened
        "LeanSearchClient", "plausible", "Cli"]
DIR = "frozen"                  # holds statements.txt, base.txt, Probe.lean and this script


def stop(msg):
    print("INCOMPLETE:", msg)
    sys.exit(2)


def run(cmd, cwd, **kw):
    return subprocess.run(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, universal_newlines=True, **kw)


def git(cwd, *args, ok=True):
    r = run(["git"] + list(args), cwd)
    if r.returncode and ok:
        stop("git %s: %s" % (" ".join(args), r.stdout.strip()))
    return None if r.returncode else r.stdout


def show(top, commit, path):
    return git(top, "show", "%s:%s" % (commit, path), ok=False)


def name(parts):
    return ".".join("«%s»" % p if "." in str(p) else str(p) for p in parts)


def listed(text):
    return list(dict.fromkeys(l.strip() for l in (text or "").splitlines() if l.strip() and not l.startswith("--")))


def pins(top, commit):
    """Toolchain, and each entry of the manifest."""
    tc, man = show(top, commit, path("lean-toolchain")), show(top, commit, path("lake-manifest.json"))
    if tc is None or man is None:
        stop("no lean-toolchain or lake-manifest.json at " + commit)
    out = {"lean-toolchain": tc.strip()}
    for p in json.loads(man)["packages"]:
        out["package " + p["name"]] = json.dumps(p, sort_keys=True)
    return out


def path(f):
    return os.path.normpath(os.path.join(PKG, f))


def probe(top, head, probe_commit, names):
    """Compiles nothing: asks Lake whether all is up to date, then runs the probe of `probe_commit`."""
    pkg = os.path.join(top, PKG)
    for p in json.loads(show(top, head, path("lake-manifest.json")))["packages"]:
        d = os.path.join(pkg, ".lake", "packages", p["name"].strip("«»"))   # Lake's folder has no «»
        if p.get("type") == "git":
            if (git(d, "rev-parse", "HEAD") or "").strip() != p["rev"] or git(d, "status", "--porcelain", "-uno"):
                stop("checked-out package %s is not the pinned revision" % p["name"])
    files = git(top, "ls-files", "--", *[path(l + e) for l in LIBS for e in (".lean", "/*.lean")]).split("\n")
    mods = [os.path.relpath(f, PKG)[:-5].replace("/", ".") for f in files if f.endswith(".lean")]
    if not mods:
        stop("no module of %s is tracked" % ", ".join(LIBS))
    built = run(["lake", "build", "--no-build"] + ["+" + m for m in mods], pkg)
    if built.returncode:
        stop("the package is not compiled at this commit (lake build):\n" + built.stdout[-2000:])
    code = show(top, probe_commit, path(DIR + "/Probe.lean"))
    if code is None:
        stop("no Probe.lean at " + probe_commit)
    with tempfile.TemporaryDirectory() as tmp:
        def put(f, text):
            with open(os.path.join(tmp, f), "w", encoding="utf8") as h:
                h.write(text)
            return os.path.join(tmp, f)
        args = [put("mods", "\n".join(mods)), put("names", "\n".join(names)),
                put("skip", "\n".join(os.path.join(pkg, ".lake", "packages", s) for s in SKIP)), os.path.join(tmp, "out")]
        try:
            r = run(["lake", "env", "lean", "--run", put("Probe.lean", code)] + args, pkg,
                    timeout=float(os.environ.get("FROZEN_TIMEOUT", "3600")))
        except subprocess.TimeoutExpired:
            stop("the probe did not finish in time")
        if r.returncode:
            stop("the probe failed:\n" + r.stdout[-2000:])
        with open(args[-1], encoding="utf8") as h:
            return read(h, names)


def read(lines, names):
    """Records of the probe, with an SHA-256 for every subterm and every constant."""
    sub, cons, states, sorry, axioms, end = {}, {}, [], [], [], None
    kids = {"a": (1, 2), "l": (1, 2), "p": (1, 2), "t": (1, 2, 3), "j": (3,)}

    def sha(x):
        return hashlib.sha256(json.dumps(x).encode()).hexdigest()
    for line in lines:
        r = json.loads(line)
        if end is not None:
            stop("records after END")
        if r[0] == "e":
            node = r[2:]
            for k in kids.get(node[0], ()):
                node[k] = sub[node[k]]
            sub[r[1]] = sha(node)
        elif r[0] == "C":
            _, n, kind, lvls, typ, val, extra, parent = r
            cons[name(n)] = (kind, sha([kind, lvls, sub[typ], None if val is None else sub[val], extra]), name(parent))
        elif r[0] == "F":
            states.append((r[2], r[3], r[4]))      # in the order of `names`
        elif r[0] == "T":
            sorry.append(name(r[1]))
        elif r[0] == "A":
            axioms.append(name(r[1]))
        elif r[0] == "END":
            end = r[1:]
    if end != [len(cons), len(names)] or len(states) != len(names):
        stop("the output of the probe is cut off")
    return cons, dict(zip(names, states)), sorry, axioms


def chain(cons, n):
    out = [n]
    while cons.get(out[-1], ("", "", ""))[2] and len(out) < 8:
        out.append(cons[out[-1]][2])
    return " <- ".join(out)


def faults(frozen, sorry, axioms):
    out = ["frozen name not found: " + n for n, f in frozen.items() if f[0] is None]
    out += ["frozen name comes from a skipped library: " + n for n, f in frozen.items() if f[0] and not f[2]]
    out += ["sorryAx in a definition or statement that a frozen statement uses: " + n for n in sorry]
    return out + ["axiom declared: " + n for n in axioms]


def main(args):
    if len(args) != 1:
        stop("give the base commit, or --write")
    top = git(os.getcwd(), "rev-parse", "--show-toplevel").strip()
    head = git(top, "rev-parse", "HEAD").strip()

    def clean():
        dirty = git(top, "status", "--porcelain")
        if dirty or git(top, "rev-parse", "HEAD").strip() != head:
            stop("the tree is not clean at one commit:\n" + (dirty or "HEAD moved"))
    clean()
    now = listed(show(top, head, path(DIR + "/statements.txt")))
    if args[0] == "--write":
        if not now:
            stop("statements.txt is empty")
        cons, frozen, sorry, axioms = probe(top, head, head, now)
        bad = faults(frozen, sorry, axioms)
        if bad:
            print("\n".join(bad))
            sys.exit(1)
        clean()
        with open(os.path.join(top, path(DIR + "/base.txt")), "w", encoding="utf8") as h:
            for n in now:
                h.write(json.dumps(["F", n, frozen[n][0]]) + "\n")
            for n in sorted(cons):
                h.write(json.dumps(["C", n, cons[n][0], cons[n][1]]) + "\n")
        print("written: %d statements, %d constants. Commit base.txt; that commit is the new base." % (len(now), len(cons)))
        return
    base = git(top, "rev-parse", "--verify", args[0] + "^{commit}").strip()
    diffs = []
    old, new = pins(top, base), pins(top, head)
    diffs += ["pinned: %s differs from the base" % k for k in sorted(set(old) | set(new)) if old.get(k) != new.get(k)]
    for f in ("check.py", "Probe.lean", "base.txt"):
        if show(top, base, path(DIR + "/" + f)) != show(top, head, path(DIR + "/" + f)):
            diffs.append("%s/%s differs from the base (a change of the base is a commit of its own)" % (DIR, f))
    if any(d.startswith("pinned") for d in diffs):
        report(diffs + ["(statements were not compared: what they are built on differs)"], head, base)
    records = [json.loads(l) for l in (show(top, base, path(DIR + "/base.txt")) or "").splitlines()]
    bf = {r[1]: r[2] for r in records if r[0] == "F"}
    bc = {r[1]: (r[2], r[3]) for r in records if r[0] == "C"}
    if not bf or set(bf) != set(listed(show(top, base, path(DIR + "/statements.txt")))):
        stop("base.txt at the base does not belong to statements.txt at the base")
    diffs += ["frozen name deleted from statements.txt: " + n for n in bf if n not in now]
    cons, frozen, sorry, axioms = probe(top, head, base, list(bf) + [n for n in now if n not in bf])
    clean()
    diffs += faults(frozen, sorry, axioms)
    for n, kind in bf.items():
        if frozen[n][0] not in (None, kind):
            diffs.append("kind of %s changed: %s -> %s" % (n, kind, frozen[n][0]))
    for n, (kind, digest) in sorted(bc.items()):
        if n not in cons:
            diffs.append("no longer found where the base had it: %s %s" % (kind, n))
        elif cons[n][:2] != (kind, digest):
            diffs.append("changed: %s %s" % (cons[n][0], chain(cons, n)))
    for n in now:
        kind, ax, _ = frozen[n]
        state = "proved" if not ax and kind == "theorem" else "not proved (%s)" % ", ".join(ax) if ax else kind or "missing"
        print("%s%s: %s" % ("new, " if n not in bf else "", n, state))
    report(diffs, head, base)


def report(diffs, head, base):
    for d in diffs:
        print("DIFFERENCE", d)
    print("%s  checked %s against base %s" % ("FAILED" if diffs else "OK", head, base))
    sys.exit(1 if diffs else 0)


try:
    main(sys.argv[1:])
except Exception as e:
    stop("%s: %s" % (type(e).__name__, e))
