"""Search for short decompositions of the structure tensors of F_2[G] and F_3[G] for |G| <= 32.

    gcc -O2 -o census-groups-32-flip census-groups-32-flip.c
    python3 census-groups-32-search.py P SECONDS

For every group, in order of size, the candidates are the naive decomposition (one term for each pair of group
elements); the sum over the blocks of F_p[G], with each simple block written as a matrix algebra M_k(F_q) over
its endomorphism field and multiplied by a matrix algorithm tensored with a field multiplication algorithm, and
each other block searched in its own basis; the tensor product of the decompositions of the two factors of a
direct product H x K; and, for a normal subgroup N, the decomposition from the cosets of N, which uses
[G:N]^2 times the decomposition of F_p[N]. The shortest candidate is shortened by random walks in the flip graph
of Kauers and Moosbauer (census-groups-32-flip.c), stopping at the lower bound. The decompositions are written to
decompositions-fP.json.gz in the basis of GAP's sorted list of the elements of SmallGroup(n, i), each term as the
digit strings of its three vectors.
"""
import ast
import gzip
import importlib.util
import itertools
import os
import pickle
import subprocess
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
FLIP = HERE / "census-groups-32-flip"
spec = importlib.util.spec_from_file_location("census", HERE / "census-groups-32.py")
census = importlib.util.module_from_spec(spec)
spec.loader.exec_module(census)
# linear algebra over F_p, group algebras, blocks, and simple modules from the generator
globals().update({k: v for k, v in vars(census).items() if not k.startswith('_')})

NORMAL_PROGRAM = r"""
# For each group of order at most 32 and each proper nontrivial normal subgroup N: the SmallGroups id of N and,
# for each element of SmallGroup(id) in sorted order, the index in G of its preimage under an isomorphism.
L := function(l) return Concatenation("[", JoinStringsWithSeparator(List(l, String), ","), "]"); end;
SetPrintFormattingStatus("*stdout*", false);
for n in [1..32] do
  for i in [1..NumberSmallGroups(n)] do
    G := SmallGroup(n, i);
    els := AsSSortedList(G);
    parts := [];
    for N in NormalSubgroups(G) do
      if Size(N) > 1 and Size(N) < n then
        id := IdGroup(N);
        S := SmallGroup(id);
        iso := IsomorphismGroups(S, N);
        sels := AsSSortedList(S);
        Add(parts, Concatenation("[", L(id), ",", L(List(sels, s -> Position(els, Image(iso, s)) - 1)), "]"));
      fi;
    od;
    Print(Concatenation("{'n':", String(n), ",'i':", String(i), ",'normal':[", JoinStringsWithSeparator(parts, ","), "]}"), "\n");
  od;
od;
QUIT;

"""



def tensor_of_table(T):
    n = len(T)
    X = np.zeros((n, n, n), dtype=np.int64)
    for a in range(n):
        for b in range(n):
            X[a, b, T[a, b]] = 1
    return X


def naive(X):
    """One term per nonzero entry."""
    out = []
    n1, n2, n3 = X.shape
    for a, b, c in zip(*np.nonzero(X)):
        u = np.zeros(n1, dtype=np.int64); u[a] = 1
        v = np.zeros(n2, dtype=np.int64); v[b] = 1
        w = np.zeros(n3, dtype=np.int64); w[c] = X[a, b, c]
        out.append((u, v, w))
    return out


def evaluate(terms, shape, p):
    X = np.zeros(shape, dtype=np.int64)
    for u, v, w in terms:
        X = (X + np.einsum('i,j,k->ijk', u, v, w)) % p
    return X


def check(terms, X, p):
    return np.array_equal(evaluate(terms, X.shape, p), X % p)


def matmul_tensor(n, m, k):
    """<n, m, k>: (n x m) times (m x k), entries row-major."""
    X = np.zeros((n * m, m * k, n * k), dtype=np.int64)
    for i in range(n):
        for j in range(m):
            for l in range(k):
                X[i * m + j, j * k + l, i * k + l] = 1
    return X


def run_flip(terms, shape, p, seconds, seed=1, target=0):
    lines = ['%d %d %d %d %d' % (p, shape[0], shape[1], shape[2], len(terms))]
    for u, v, w in terms:
        lines.append(' '.join(''.join(str(int(x) % p) for x in vec) for vec in (u, v, w)))
    res = subprocess.run([str(FLIP), str(p), str(seconds), str(seed), str(target)],
                         input='\n'.join(lines) + '\n', capture_output=True, text=True, check=True)
    rows = res.stdout.split('\n')
    r = int(rows[0].split()[4])
    out = []
    for line in rows[1:1 + r]:
        a, b, c = line.split()
        out.append(tuple(np.array([int(ch) for ch in s], dtype=np.int64) for s in (a, b, c)))
    return out


def pair_naive(X):
    """One term e_a (x) e_b (x) X[a, b, :] for each pair with a nonzero fibre."""
    n1, n2, n3 = X.shape
    out = []
    for a in range(n1):
        for b in range(n2):
            if X[a, b].any():
                u = np.zeros(n1, dtype=np.int64); u[a] = 1
                v = np.zeros(n2, dtype=np.int64); v[b] = 1
                out.append((u, v, X[a, b].copy()))
    return out


def kron(D1, D2, p):
    return [(np.kron(u1, u2) % p, np.kron(v1, v2) % p, np.kron(w1, w2) % p)
            for u1, v1, w1 in D1 for u2, v2, w2 in D2]


def transport(D, A, B, C, p):
    """Terms for x, y -> C(phi(Ax, By)) from a decomposition D of phi."""
    return [((A.T @ u) % p, (B.T @ v) % p, (C @ w) % p) for u, v, w in D]


def search(D, X, p, seconds, seeds=(1,), target=0):
    best = D
    for s in seeds:
        if len(best) <= target:
            break
        E = run_flip(best, X.shape, p, seconds, seed=s, target=target)
        if len(E) < len(best):
            assert check(E, X, p)
            best = E
    return best


# ---------------------------------------------------------------- atoms

def karatsuba(m):
    """Decomposition over the integers of the product of polynomials with m coefficients."""
    if m == 1:
        return [(np.array([1]), np.array([1]), np.array([1]))]
    h = (m + 1) // 2
    l = m - h
    out = []
    def emb(vec, size, offset, total):
        r = np.zeros(total, dtype=np.int64)
        r[offset:offset + size] = vec[:size]
        return r
    Dh = karatsuba(h)
    Dl = karatsuba(l)
    N = 2 * m - 1
    # a0 b0 at offset 0, minus at offset h
    for u, v, w in Dh:
        out.append((emb(u, h, 0, m), emb(v, h, 0, m), emb(w, 2 * h - 1, 0, N) - emb(w, 2 * h - 1, h, N)))
    # a1 b1 at offset 2h, minus at offset h
    for u, v, w in Dl:
        out.append((emb(u, l, h, m), emb(v, l, h, m), emb(w, 2 * l - 1, 2 * h, N) - emb(w, 2 * l - 1, h, N)))
    # (a0 + a1)(b0 + b1) at offset h, with a1 padded to h coefficients
    for u, v, w in Dh:
        uu = emb(u, h, 0, m) + emb(u, l, h, m)
        vv = emb(v, h, 0, m) + emb(v, l, h, m)
        out.append((uu, vv, emb(w, 2 * h - 1, h, N)))
    return out


def poly_tensor(m):
    X = np.zeros((m, m, 2 * m - 1), dtype=np.int64)
    for i in range(m):
        for j in range(m):
            X[i, j, i + j] = 1
    return X


def field_tensor(mu, p):
    """Multiplication of F_p[t]/(mu) in the basis 1, t, ..., t^(e-1); mu monic, low coefficients first."""
    e = len(mu) - 1
    red = np.zeros((e, 2 * e - 1), dtype=np.int64)
    for s in range(2 * e - 1):
        v = np.zeros(2 * e - 1, dtype=np.int64); v[s] = 1
        for deg in range(2 * e - 2, e - 1, -1):
            c = v[deg]
            if c:
                v[deg - e:deg + 1] = (v[deg - e:deg + 1] - c * np.array(mu)) % p
        red[:, s] = v[:e]
    X = np.einsum('ijs,ks->ijk', poly_tensor(e), red) % p
    return X, red


class Atoms:
    def __init__(self, p, budget=20):
        self.p = p
        self.budget = budget
        self.mm = {}
        self.fields = {}
        self.polys = {}

    def matmul(self, k):
        p = self.p
        if k not in self.mm:
            X = matmul_tensor(k, k, k)
            if k == 1:
                D = pair_naive(X)
            elif k == 4:
                D2 = self.matmul(2)
                D = kron(D2, D2, p)
                # the Kronecker square uses the entry order ((i1 i2), (j1 j2)); reorder to row-major 4 x 4
                perm = np.zeros(16, dtype=np.int64)
                for i1, j1, i2, j2 in itertools.product(range(2), repeat=4):
                    perm[(i1 * 2 + j1) * 4 + (i2 * 2 + j2)] = (2 * i1 + i2) * 4 + (2 * j1 + j2)
                P = np.zeros((16, 16), dtype=np.int64)
                for a in range(16):
                    P[perm[a], a] = 1
                D = [(P @ u % p, P @ v % p, P @ w % p) for u, v, w in D]
                if not check(D, X, p):
                    D = pair_naive(X)
                D = search(D, X, p, self.budget * 3, seeds=(1, 2, 3), target=47 if p == 2 else 0)
            else:
                D = search(pair_naive(X), X, p, self.budget, seeds=(1, 2, 3), target={2: 7, 3: 23}.get(k, 0))
            assert check(D, X, p)
            self.mm[k] = D
        return self.mm[k]

    def poly(self, m):
        """Decomposition of the product of polynomials with m coefficients over F_p."""
        p = self.p
        if m not in self.polys:
            X = poly_tensor(m)
            K = [(u % p, v % p, w % p) for u, v, w in karatsuba(m)]
            D = K if len(K) < m * m else pair_naive(X)
            target = 2 * m - 1 if p + 1 >= 2 * m - 1 else 0
            if m <= 12:
                D = search(D, X, p, self.budget, seeds=(1, 2), target=target)
            assert check(D, X, p)
            self.polys[m] = D
        return self.polys[m]

    def field(self, mu):
        p = self.p
        key = tuple(int(c) for c in mu)
        if key not in self.fields:
            X, red = field_tensor(key, p)
            e = len(key) - 1
            D = [(u, v, red @ w % p) for u, v, w in self.poly(e)]
            target = 2 * e - 1 if p >= 2 * e - 2 else 0
            D = search(D, X, p, self.budget, seeds=(1, 2), target=target)
            assert check(D, X, p)
            self.fields[key] = D
        return self.fields[key]


# ---------------------------------------------------------------- linear algebra helpers

def minpoly(M, p):
    """Minimal polynomial of a square matrix over F_p, low coefficients first, monic."""
    d = len(M)
    powers = [np.eye(d, dtype=np.int64)]
    while True:
        powers.append(powers[-1] @ M % p)
        S = np.array([P.flatten() for P in powers]).T
        null = nullspace(S, p)
        if len(null):
            c = null[0]
            top = max(i for i in range(len(c)) if c[i])
            inv = pow(int(c[top]), p - 2, p)
            c = c[:top + 1] * inv % p
            return c


def endomorphisms(rep, gens_rho, p):
    """Basis of the matrices commuting with every generator image."""
    d = rep['d']
    cols = []
    for a in range(d):
        for b in range(d):
            E = np.zeros((d, d), dtype=np.int64); E[a, b] = 1
            cols.append(np.concatenate([(M @ E - E @ M).flatten() % p for M in gens_rho]))
    S = np.array(cols).T
    null = nullspace(S, p)
    return [v.reshape(d, d) for v in null]


def simple_block(A, e_block, rep, atoms, rng, gens=None):
    """Decomposition of x, y -> (x e)(y e) for a simple block through its matrix algebra over F_q."""
    p, n, d = A.p, A.n, rep['d']
    gens_rho = [rep['rho'][g] for g in (gens if gens is not None else range(n))]
    D = endomorphisms(rep, gens_rho, p)
    e = len(D)
    assert e == rep['e']
    while True:
        Th = sum(int(rng.integers(p)) * B for B in D) % p
        mu = minpoly(Th, p)
        if len(mu) - 1 == e:
            break
    # an F_q-basis of the row space F_p^d, with F_q = F_p[Th] acting on the right
    rows, basis = [], []
    for i in range(d):
        v = np.zeros(d, dtype=np.int64); v[i] = 1
        if rows and rank(np.array(rows + [v]), p) == len(rows):
            continue
        basis.append(v)
        w = v
        for j in range(e):
            rows.append(w)
            w = w @ Th % p
        if len(rows) == d:
            break
    k = len(basis)
    Q = np.array(rows)
    Qi = inverse(Q, p)
    Phi = np.zeros((k * d, n), dtype=np.int64)
    for g in range(n):
        Phi[:, g] = np.concatenate([b @ rep['rho'][g] @ Qi % p for b in basis])
    # output map: coordinates of M_k(F_q) back to the block
    Bb = rowspace(np.array([A.mul(A.unit(g), e_block) for g in range(n)]), p)
    assert len(Bb) == k * d
    PB = Phi @ Bb.T % p
    PBi = inverse(PB, p)
    Psi = Bb.T @ PBi % p
    mm = atoms.matmul(k)
    fd = atoms.field(mu) if e > 1 else [(np.array([1]), np.array([1]), np.array([1]))]
    Dk = kron(mm, fd, p)
    return transport(Dk, Phi, Phi, Psi, p)


def block_basis(A, e_block):
    p, n = A.p, A.n
    Bb = rowspace(np.array([A.mul(A.unit(g), e_block) for g in range(n)]), p)
    dB = len(Bb)
    # coordinates of g e in the basis Bb
    Z = np.zeros((dB, n), dtype=np.int64)
    for g in range(n):
        Z[:, g] = solve(Bb.T, A.mul(A.unit(g), e_block), p)
    X = np.zeros((dB, dB, dB), dtype=np.int64)
    for i in range(dB):
        for j in range(dB):
            X[i, j] = solve(Bb.T, A.mul(Bb[i], Bb[j]), p)
    return Bb, Z, X


# ---------------------------------------------------------------- group constructions

def crossed(T, N, DN, p):
    """Decomposition from a normal subgroup N (element indices, DN in the order of N) and its cosets."""
    n = len(T)
    Nset = set(N)
    pos = {g: s for s, g in enumerate(N)}
    ident = N[[all(T[a, b] == b for b in range(n)) for a in N].index(True)]
    inv = [next(b for b in range(n) if T[a, b] == ident) for a in range(n)]
    reps, covered = [], set()
    for g in range(n):
        if g not in covered:
            reps.append(g)
            covered.update(int(T[g, h]) for h in N)
    out = []
    for gi in reps:
        for gj in reps:
            gk_c = int(T[gi, gj])
            gk = next(r for r in reps if int(T[inv[r], gk_c]) in Nset)
            c = int(T[inv[gk], gk_c])
            for a, b, w in DN:
                u = np.zeros(n, dtype=np.int64)
                v = np.zeros(n, dtype=np.int64)
                ww = np.zeros(n, dtype=np.int64)
                for s, h in enumerate(N):
                    # u[g_i h] = alpha[g_j^-1 h g_j]
                    conj = int(T[T[inv[gj], h], gj])
                    u[int(T[gi, h])] = a[pos[conj]]
                    v[int(T[gj, h])] = b[s]
                    ww[int(T[T[gk, c], h])] = w[s]
                out.append((u, v, ww))
    return out


def relabel(D, perm, n, p):
    """D on a basis indexed by s, moved to the basis index perm[s] of a space of dimension n."""
    out = []
    for u, v, w in D:
        uu = np.zeros(n, dtype=np.int64); vv = np.zeros(n, dtype=np.int64); ww = np.zeros(n, dtype=np.int64)
        uu[perm] = u; vv[perm] = v; ww[perm] = w
        out.append((uu % p, vv % p, ww % p))
    return out


def best_for(args):
    G, done = args
    p = P
    rng = np.random.default_rng(G['n'] * 1000 + G['i'])
    atoms = Atoms(p, budget=BUDGET)
    atoms.mm = ATOMS.mm
    T, n = G['T'], G['n']
    X = tensor_of_table(T)
    if n == 1:
        D = [(np.array([1]), np.array([1]), np.array([1]))]
        return (n, G['i']), D, {'naive': 1}
    cands = {'naive': pair_naive(X)}
    A = GroupAlgebra(T, p)
    reps = representation(G, T, p)
    idem = blocks(A, G['classes'])
    info = []
    for e in idem:
        mods = [i for i, r in enumerate(reps) if np.array_equal(apply_rep(r, e, p), np.eye(r['d'], dtype=np.int64))]
        Bb = None
        dB = rank(np.array([A.mul(A.unit(g), e) for g in range(n)]), p)
        simple = len(mods) == 1 and dB == reps[mods[0]]['d'] ** 2 // reps[mods[0]]['e']
        info.append((e, mods, dB, simple))
    if len(idem) > 1 or info[0][3]:
        terms = []
        for e, mods, dB, simple in info:
            if simple:
                terms += simple_block(A, e, reps[mods[0]], atoms, rng, gens=G['modgens%d' % p])
            else:
                Bb, Z, XB = block_basis(A, e)
                DB = search(pair_naive(XB), XB, p, BUDGET, seeds=(1, 2))
                terms += transport(DB, Z, Z, Bb.T, p)
        cands['blocks'] = terms
    # direct products
    nl = normals[(n, G['i'])]
    best_direct = None
    for (id1, m1), (id2, m2) in itertools.combinations(nl, 2):
        if id1[0] * id2[0] != n or len(set(m1) & set(m2)) != 1:
            continue
        L = len(done[tuple(id1)]) * len(done[tuple(id2)])
        if best_direct is None or L < best_direct[0]:
            best_direct = (L, id1, m1, id2, m2)
    if best_direct:
        L, id1, m1, id2, m2 = best_direct
        K = kron(done[tuple(id1)], done[tuple(id2)], p)
        perm = [int(T[a, b]) for a in m1 for b in m2]
        cands['direct'] = relabel(K, perm, n, p)
    best_cross = None
    for idN, mN in nl:
        L = (n // idN[0]) ** 2 * len(done[tuple(idN)])
        if best_cross is None or L < best_cross[0]:
            best_cross = (L, idN, mN)
    if best_cross:
        L, idN, mN = best_cross
        cands['crossed'] = crossed(T, list(mN), done[tuple(idN)], p)
    sizes = {k: len(v) for k, v in cands.items()}
    for k, v in cands.items():
        assert check(v, X, p), (n, G['i'], k)
    key = min(cands, key=lambda k: len(cands[k]))
    D = cands[key]
    D = search(D, X, p, BUDGET * (2 if n >= 16 else 1), seeds=(1, 2, 3), target=LOWER[(n, G['i'])])
    assert check(D, X, p)
    sizes['final'] = len(D)
    return (n, G['i']), D, sizes



def normal_subgroups():
    out = subprocess.run(["gap", "-q"], input=NORMAL_PROGRAM, capture_output=True, text=True, check=True).stdout
    data = {}
    for line in out.splitlines():
        if line.startswith("{"):
            d = ast.literal_eval(line)
            data[(d["n"], d["i"])] = d["normal"]
    return data


def lower_bounds(groups, p):
    out = {}
    for G in groups:
        n, T = G["n"], G["T"]
        A = GroupAlgebra(T, p)
        reps = representation(G, T, p)
        dims = radical_powers(A, radical(A, reps))
        L = len(dims)
        bl = max(n + dims[m] + dims[k] - (dims[m + k - 1] if m + k - 1 < L else 0)
                 for m in range(1, L) for k in range(1, L))
        out[(n, G["i"])] = max(2 * n - len(reps), bl)
    return out


def main():
    global P, BUDGET, ATOMS, LOWER, normals
    P, BUDGET = int(sys.argv[1]), float(sys.argv[2])
    groups = census.export_groups()
    normals = normal_subgroups()
    LOWER = lower_bounds(groups, P)
    ATOMS = Atoms(P, budget=BUDGET)
    for k in (1, 2, 3, 4):
        ATOMS.matmul(k)
    done, methods = {}, {}
    import multiprocessing
    with multiprocessing.get_context("fork").Pool(24) as pool:
        for n in range(1, 33):
            batch = [(G, done) for G in groups if G["n"] == n]
            for key, D, sizes in pool.map(best_for, batch):
                done[key] = D
                start = min((k for k in sizes if k != "final"), key=lambda k: sizes[k])
                methods[key] = start + ("+flip" if sizes["final"] < sizes[start] else "")
    write(done, methods, groups, P)


def write(done, methods, groups, p):
    import json
    names = {"naive": "naive", "blocks": "blocks", "direct": "direct-product", "crossed": "normal-subgroup"}
    tables = {(G["n"], G["i"]): G["T"].tolist() for G in groups}
    out = {"field": p, "description": "For each group n.i, the multiplication table of SmallGroup(n, i) on the "
           "indices of GAP's sorted list of its elements, and a decomposition of the structure tensor of F_%d[G]: "
           "each term is three strings of digits, the coefficients of u, v, and w, for the term "
           "(x, y) -> (u . x)(v . y) w of the product." % p, "groups": {}}
    for (n, i), D in sorted(done.items()):
        base, _, flip = methods[(n, i)].partition("+")
        out["groups"]["%d.%d" % (n, i)] = {"method": names[base] + ("+flip" if flip else ""), "table": tables[(n, i)],
            "terms": [["".join(str(int(x) % p) for x in vec) for vec in (u, v, w)] for u, v, w in D]}
    (HERE / ("decompositions-f%d.json.gz" % p)).write_bytes(
        gzip.compress(json.dumps(out, separators=(",", ":")).encode(), mtime=0))


if __name__ == "__main__":
    sys.exit(main())
