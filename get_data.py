"""Completes the proof with data of Alpern, Du, Han and Leone.

This repository does not contain their data. This script reads it from their own
release, applies the changes in changes.npz to their main table, and writes the 36
Lean files that need it (RA.lean, RP0.lean to RP7.lean and RC0.lean to RC26.lean).
Every file is compared with the SHA-256 of the file that was checked in Lean.

    python3 get_data.py                 reads about 34 MB from the release on GitHub
    python3 get_data.py ARCHIVE.zip     uses a downloaded copy of line-v2-verification.zip

Needs Python 3.9 or later with NumPy.
"""
import base64, hashlib, io, json, os, sys, urllib.request, zipfile
import numpy as np

URL = "https://github.com/Duke1968/rendezvous-line-verification/releases/download/v2.0.0/line-v2-verification.zip"
HERE = os.path.dirname(os.path.abspath(__file__))


class Remote(io.RawIOBase):
    """A file on the web of which only the needed parts are read."""

    def __init__(self, url):
        with urllib.request.urlopen(urllib.request.Request(url, method="HEAD")) as a:
            self.url, self.size = a.geturl(), int(a.headers["Content-Length"])
        self.pos = 0

    def seekable(self): return True
    def readable(self): return True
    def tell(self): return self.pos

    def seek(self, k, whence=0):
        self.pos = k + (0 if whence == 0 else self.pos if whence == 1 else self.size)
        return self.pos

    def readinto(self, b):
        n = min(len(b), self.size - self.pos)
        if n <= 0: return 0
        q = urllib.request.Request(self.url, headers={"Range": "bytes=%d-%d" % (self.pos, self.pos + n - 1)})
        with urllib.request.urlopen(q) as a:
            if a.status != 206: raise SystemExit("The server sent the whole file. Download it and give its name.")
            d = a.read()
        b[:len(d)] = d
        self.pos += len(d)
        return len(d)


def load(source):
    f = open(source, "rb") if source else io.BufferedReader(Remote(URL), 1 << 22)
    with zipfile.ZipFile(f) as z:
        def get(name):
            p = [n for n in z.namelist() if n.split("/")[-1] == name]
            return np.load(io.BytesIO(z.read(p[0])))
        table, extra, edges = get("signed_action.npz"), get("all_words.npz"), get("signed_action_edges.npz")
        words = [(int(u), int(h)) for u, h in table["cs"].tolist() + extra["extra"].tolist()]
        edges = {k: edges[k].tolist() for k in edges.files}
        return words, edges, {k: table[k] for k in table.files}, {k: extra[k] for k in extra.files}


def bits(u, h): return "".join("0" if (u >> k) & 1 else "1" for k in reversed(range(h - 1)))


def pack(rows):
    return base64.b64encode(b"".join(int(x).to_bytes(3, "big") for r in rows for x in r)).decode()


def square(v, n):
    a = np.zeros((n, n))
    i, j = np.tril_indices(n)
    a[i, j] = v
    a[j, i] = v
    return a


def factor(a):
    """Rounded Cholesky factor. It uses only single multiplications, subtractions, divisions
    and square roots in a fixed order, so every computer gives the same whole numbers."""
    a = a * (4 / 2.0 ** 35)
    n = len(a)
    a[np.arange(n), np.arange(n)] += 2.0 ** -16
    for k in range(n):
        d = np.sqrt(np.maximum(a[k, k], 2.0 ** -20))
        a[k, k] = d
        c = a[k + 1:, k] / d
        a[k + 1:, k] = c
        for lo in range(k + 1, n, 256):
            hi = min(n, lo + 256)
            t = np.multiply.outer(c[lo - k - 1:], c[lo - k - 1:hi - k - 1])
            np.subtract(a[lo:, lo:hi], t, out=a[lo:, lo:hi])
    return np.rint(np.tril(a) * 2.0 ** 20).astype(np.int64)


def columns(f, lo, hi):
    v = np.concatenate([f[k:, k] for k in range(lo, hi)]) + 8388608
    b = np.stack([v >> 16, (v >> 8) & 255, v & 255], 1).astype(np.uint8)
    return base64.b64encode(b.tobytes()).decode()


def add(f, change):
    i, j = np.tril_indices(len(f))
    f[i, j] += change
    return f


def pieces(words, edges, table, extra, change):
    """All texts that depend on the data, by name."""
    out = {}
    w = [bits(u, h) for u, h in words]
    parent = [(u >> (h - 17), 17) if h > 17 else (u, h) for u, h in words]
    first = lambda p: p[0] >> (p[1] - 10) if p[1] >= 10 else -1
    kids = {}
    for i, p in enumerate(parent): kids.setdefault(p, []).append(i)
    shared = sorted({first(p) for p, c in kids.items() if len(c) > 1})
    main = sorted(kids, key=lambda p: bits(*p), reverse=True)
    out["main"] = " ".join(bits(*p) for p in main)
    place = {p: i for i, p in enumerate(kids)}
    n0 = len(main) - len(extra["W"])
    a = np.block([[square(table["P"], n0), extra["W"].T], [extra["W"], extra["A"]]]).astype(float)
    ix = [place[p] for p in main]
    f = factor(a[np.ix_(ix, ix)])
    if change is None: out["F"] = f
    else:
        f = add(f, change["main"])
        cut = change["cut"].tolist()
        for t in range(len(cut) - 1): out["table%d" % t] = columns(f, cut[t], cut[t + 1])
    blocks = []
    for p in main:
        k = first(p) if first(p) in shared else None
        if k is not None and blocks and blocks[-1][0] == k: blocks[-1][1].append(p)
        else: blocks.append((k, [p]))
    out["sizes"] = ", ".join(str(len(b)) for _, b in blocks)
    inner = []
    for K, (k, ps) in enumerate(blocks):
        old = sorted(i for p in ps for i in kids[p])
        new = sorted(old, key=lambda i: w[i], reverse=True)
        at = {i: t for t, i in enumerate(new)}
        plus, minus = [], []
        if k is not None:
            for i, j, q in edges[str(shared.index(k))]:
                a, b = at[old[i]], at[old[j]]
                if a < b: plus.append((a, b, q))
                else: minus.append((a, b, q))
            back = {i: t for t, i in enumerate(old)}
            ix = [back[i] for i in new]
            f = factor(square(table[str(shared.index(k))], len(old)).astype(float)[np.ix_(ix, ix)])
            if change is None: out["Y%d" % K] = f
            else: out["class%d" % K] = columns(add(f, change["class%d" % K]), 0, len(f))
        for p in ps: inner.append(" ".join(w[i][len(bits(*p)):] for i in new if parent[i] == p))
        out["words%d" % K] = " ".join(w[i] for i in new)
        out["count%d" % K] = ", ".join(str(len(kids[p])) for p in ps)
        out["plus%d" % K] = pack(sorted(plus))
        out["minus%d" % K] = pack(sorted(minus))
    out["inner"] = ";".join(inner)
    return out


def fill(text, part):
    """Replaces <<name>> by the text of that name."""
    a = text.split("<<")
    return a[0] + "".join(part[s.split(">>", 1)[0]] + s.split(">>", 1)[1] for s in a[1:])


def main():
    print("Reading the data of Alpern, Du, Han and Leone ...", flush=True)
    data = load(sys.argv[1] if len(sys.argv) > 1 else None)
    print("Calculating (about half a minute) ...", flush=True)
    part = pieces(*data, np.load(os.path.join(HERE, "changes.npz")))
    good = json.load(open(os.path.join(HERE, "templates", "sha256.json")))
    for name, h in good.items():
        t = fill(open(os.path.join(HERE, "templates", name + ".txt"), encoding="utf-8").read(), part).encode()
        if hashlib.sha256(t).hexdigest() != h: raise SystemExit(name + " differs from the checked file")
        open(os.path.join(HERE, name), "wb").write(t)
    print("PASS: %d files written, all identical to the checked files" % len(good))


if __name__ == "__main__":
    main()
