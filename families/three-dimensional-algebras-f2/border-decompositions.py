#!/usr/bin/env python3
"""Border decompositions certifying border rank 4 in the census of three-dimensional algebras over
the field with two elements.

The census gives a tensor class with tensor rank at least 5 the border rank 4 when its largest
degree-one Koszul flattening has rank 7 or 8; the Koszul flattenings give the lower bound 4 in every
characteristic. This program certifies the upper bound for each such class by an explicit border
decomposition of its representative T, the least code of the class (column tensor_equivalence_code,
bit 9k + 3i + j the coefficient of e_k in e_i e_j): four terms a(eps) (x) b(eps) (x) c(eps), with
a(eps) = a_0 + eps a_1 + ..., whose sum is eps^h T + O(eps^(h+1)), over F_2 or over F_4. It searches
the tensors that lie in the tangent space of the rank-one tensors at a point a (x) b (x) c plus two
rank-one tensors, T = (1/eps)[(a + eps a')(b + eps b')(c + eps c') - abc + eps uvw + eps u'v'w'],
and the tensors in the sum of the tangent spaces at two points, over F_2; then four terms of order
two at a common point over F_2 (border_second_order); then a rank-one tensor uvw over F_2 whose
removal leaves Koszul flattenings of rank at most 6, with a SAT search for three terms of order 1
for T - uvw over F_2, F_8, or F_4 (border_remainder); and last SAT searches for four terms of orders
1 and 2. The SAT searches need the package python-sat. Elements of F_4 and F_8 are integers whose binary digits, least
significant first, are the coefficients of a polynomial in t modulo t^2 + t + 1 or t^3 + t + 1.

    python3 border-decompositions.py            # search and write border-decompositions-f2.json.gz
    python3 border-decompositions.py --check    # re-check every stored decomposition
"""
import argparse
import csv
import gzip
import itertools
import json
import sys
from functools import lru_cache
from multiprocessing import Pool
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
TABLE = HERE / 'census-3d-f2.csv.gz'
OUT = HERE / 'border-decompositions-f2.json.gz'


MODULI = {2: (2, ()), 3: (3, ()), 4: (2, (1, 1)), 8: (2, (1, 1, 0)), 16: (2, (1, 1, 0, 0)),
          9: (3, (1, 0)), 27: (3, (2, 2, 0))}   # t^2+t+1, t^3+t+1, t^4+t+1, t^2+1, t^3+2t+2


class GF:
    def __init__(self, q):
        p, low = MODULI[q]
        m = max(1, len(low))
        self.q, self.p, self.m = q, p, m

        def digits(a):
            return [(a // p ** i) % p for i in range(m)]

        def enc(v):
            return sum(int(c) * p ** i for i, c in enumerate(v))
        add = np.zeros((q, q), dtype=np.int64)
        mul = np.zeros((q, q), dtype=np.int64)
        for a in range(q):
            for b in range(q):
                add[a, b] = enc([(x + y) % p for x, y in zip(digits(a), digits(b))])
                prod = [0] * (2 * m - 1)
                for i, x in enumerate(digits(a)):
                    for j, y in enumerate(digits(b)):
                        prod[i + j] = (prod[i + j] + x * y) % p
                for d in range(2 * m - 2, m - 1, -1):
                    for j, c in enumerate(low):
                        prod[d - m + j] = (prod[d - m + j] - prod[d] * c) % p
                mul[a, b] = enc(prod[:m])
        self.add, self.mul = add, mul
        self.neg = np.array([int(np.nonzero(add[a] == 0)[0][0]) for a in range(q)])
        self.inv = np.array([0] + [int(np.nonzero(mul[a] == 1)[0][0]) for a in range(1, q)])
        self.sub = add[:, self.neg]

    def dot(self, x, y):
        s = 0
        for a, b in zip(x, y):
            s = self.add[s, self.mul[a, b]]
        return s

    def rref(self, M):
        a = np.array(M, dtype=np.int64)
        rows, cols = a.shape
        r, piv = 0, []
        for c in range(cols):
            nz = [i for i in range(r, rows) if a[i, c]]
            if not nz:
                continue
            a[[r, nz[0]]] = a[[nz[0], r]]
            a[r] = self.mul[self.inv[a[r, c]], a[r]]
            for k in range(rows):
                if k != r and a[k, c]:
                    a[k] = self.sub[a[k], self.mul[a[k, c], a[r]]]
            piv.append(c)
            r += 1
            if r == rows:
                break
        return a[:r], piv

    def rank(self, M):
        return len(self.rref(M)[1])

    def solve(self, basis, v):
        B = np.array(basis, dtype=np.int64)
        aug = np.concatenate([B.T, np.array(v).reshape(-1, 1)], axis=1)
        red, piv = self.rref(aug)
        k = B.shape[0]
        if k in piv:
            return None
        x = np.zeros(k, dtype=np.int64)
        for i, c in enumerate(piv):
            x[c] = red[i, k]
        return x

    def combine(self, x, B):
        """x @ B over the field."""
        out = np.zeros(B.shape[1], dtype=np.int64)
        for c, row in zip(x, B):
            out = self.add[out, self.mul[c, row]]
        return out

    def reducer(self, basis):
        red, piv = self.rref(basis)

        def reduce(V):
            V = np.array(V, dtype=np.int64)
            for i, c in enumerate(piv):
                V = self.sub[V, self.mul[V[:, c][:, None], red[i][None, :]]]
            return V
        return reduce


@lru_cache(maxsize=None)
def gf_field(q):
    """The field with q elements."""
    return GF(q)


def gf_vectors(n, F, normalized):
    out = []
    for v in itertools.product(range(F.q), repeat=n):
        nz = [x for x in v if x]
        if nz and (not normalized or nz[0] == 1):
            out.append(np.array(v, dtype=np.int64))
    return out


def gf_outer(F, a, b, c):
    ab = F.mul[a[:, None], b[None, :]]
    return F.mul[ab[:, :, None], c[None, None, :]]


def gf_tensor_sum(F, terms, shape):
    S = np.zeros(shape, dtype=np.int64)
    for a, b, c in terms:
        S = F.add[S, gf_outer(F, a, b, c)]
    return S


def gf_tangent(F, a, b, c):
    n1, n2, n3 = len(a), len(b), len(c)
    I = lambda n, x: np.eye(n, dtype=np.int64)[x]
    return np.array([gf_outer(F, I(n1, x), b, c).reshape(-1) for x in range(n1)]
                    + [gf_outer(F, a, I(n2, y), c).reshape(-1) for y in range(n2)]
                    + [gf_outer(F, a, b, I(n3, z)).reshape(-1) for z in range(n3)], dtype=np.int64)


def border_tangent(F, T, r, max_points=None):
    """An order-one border decomposition T = tangent at a point + (r - 2) rank-one tensors over F."""
    T = np.array(T, dtype=np.int64)
    n1, n2, n3 = T.shape
    A, B, Cn = gf_vectors(n1, F, True), gf_vectors(n2, F, True), gf_vectors(n3, F, True)
    Call = gf_vectors(n3, F, False)
    ones = [(a, b, c) for a in A for b in B for c in Call]
    R = np.array([gf_outer(F, *x).reshape(-1) for x in ones], dtype=np.int64)
    t = T.reshape(-1)
    k = r - 2
    count = 0
    for a in A:
        for b in B:
            for c in Cn:
                count += 1
                if max_points and count > max_points:
                    return None
                reduce = F.reducer(gf_tangent(F, a, b, c))
                rt = reduce(t[None])[0]
                if k == 0:
                    if not rt.any():
                        return border_assemble(F, T, (a, b, c), [])
                    continue
                RR = reduce(R)
                if k == 1:
                    hit = np.nonzero((RR == rt[None]).all(axis=1))[0]
                    if len(hit):
                        return border_assemble(F, T, (a, b, c), [ones[hit[0]]])
                    continue
                key = lambda V: [hash(row.tobytes()) for row in V]
                lookup = {}
                for i, h in enumerate(key(RR)):
                    lookup.setdefault(h, i)
                D = F.sub[rt[None, :], RR]
                for i, h in enumerate(key(D)):
                    j = lookup.get(h)
                    if j is not None and (RR[j] == D[i]).all():
                        return border_assemble(F, T, (a, b, c), [ones[i], ones[j]])
    return None


def border_assemble(F, T, point, extra):
    a, b, c = point
    rest = T.copy()
    for u, v, w in extra:
        rest = F.sub[rest, gf_outer(F, u, v, w)]
    x = F.solve(gf_tangent(F, a, b, c), rest.reshape(-1))
    n1, n2 = len(a), len(b)
    a1, b1, c1 = x[:n1], x[n1:n1 + n2], x[n1 + n2:]
    z = np.zeros_like
    terms = [((a, a1), (b, b1), (c, c1)), ((F.neg[a], z(a)), (b, z(b)), (c, z(c)))]
    for u, v, w in extra:
        terms.append(((z(u), u), (v, z(v)), (w, z(w))))
    return dict(h=1, terms=terms)


def border_expand(F, cert, shape):
    out = {}
    for fa, fb, fc in cert['terms']:
        for i, a in enumerate(fa):
            for j, b in enumerate(fb):
                for k, c in enumerate(fc):
                    e = i + j + k
                    out[e] = F.add[out.get(e, np.zeros(shape, dtype=np.int64)), gf_outer(F, a, b, c)]
    return out


def border_check(F, T, cert):
    T = np.array(T, dtype=np.int64)
    ex = border_expand(F, cert, T.shape)
    h = cert['h']
    zero = np.zeros(T.shape, dtype=np.int64)
    return all(not ex.get(e, zero).any() for e in range(h)) and bool((ex.get(h, zero) == T).all())


def border_two_tangents(F, T):
    """An order-one border decomposition with four terms: T in the sum of the tangent spaces at
    two points."""
    T = np.array(T, dtype=np.int64)
    n1, n2, n3 = T.shape
    points = [(a, b, c) for a in gf_vectors(n1, F, True) for b in gf_vectors(n2, F, True)
              for c in gf_vectors(n3, F, True)]
    tangents = [gf_tangent(F, *P) for P in points]
    t = T.reshape(-1)
    for i, P1 in enumerate(points):
        reduce = F.reducer(tangents[i])
        rt = reduce(t[None])[0]
        for j in range(i + 1, len(points)):
            x = F.solve(reduce(tangents[j]), rt)
            if x is not None:
                t2 = F.combine(x, tangents[j])
                t1 = F.sub[t, t2]
                terms = []
                for (a, b, c), tt in ((P1, t1), (points[j], t2)):
                    y = F.solve(gf_tangent(F, a, b, c), tt)
                    a1, b1, c1 = y[:n1], y[n1:n1 + n2], y[n1 + n2:]
                    z = np.zeros_like
                    terms += [((a, a1), (b, b1), (c, c1)), ((F.neg[a], z(a)), (b, z(b)), (c, z(c)))]
                return dict(h=1, terms=terms)
    return None


EXTENSION = {2: 4, 3: 9}


def border_certificate(T, p, length):
    """An order-one border decomposition of the given length over F_p, or over F_{p^2} when none is
    found over F_p, as (q, certificate), or None."""
    for q, kinds in ((p, ('tangent', 'two')), (EXTENSION[p], ('tangent',))):
        F = gf_field(q)
        for kind in kinds:
            if kind == 'two' and length != 4:
                continue
            cert = border_tangent(F, T, length) if kind == 'tangent' else border_two_tangents(F, T)
            if cert is not None:
                assert border_check(F, T, cert) and len(cert['terms']) == length
                return q, cert
    return None


def border_second_order(T):
    """An order-two border decomposition over F_2 with four terms at a common point a (x) b (x) c:
    the terms (a + eps x_j + eps^2 x_j') (x) (b + eps y_j + eps^2 y_j') (x) (c + eps z_j + eps^2 z_j'),
    where the first-order data w_j = (x_j, y_j, z_j) sum to a kernel element of the tangent map
    (so that orders 0 and 1 cancel) and sum_j (x_j y_j c + x_j b z_j + a y_j z_j) lies in T plus the
    tangent space at a (x) b (x) c, the rest being supplied by the second-order data of one term."""
    F = gf_field(2)
    T = np.array(T, dtype=np.int64) % 2
    V = [np.array(v, dtype=np.int64) for v in itertools.product(range(2), repeat=3)]
    NZ = [v for v in V if v.any()]
    W = np.array([np.concatenate(v) for v in itertools.product(V, repeat=3)], dtype=np.int64)
    wcode = (W * (1 << np.arange(9))).sum(-1)
    pw = 1 << np.arange(27, dtype=np.int64)
    P1, P2 = [x.reshape(-1) for x in np.meshgrid(np.arange(512), np.arange(512), indexing='ij')]
    for a in NZ:
        for b in NZ:
            for c in NZ:
                X, Y, Z = W[:, :3], W[:, 3:6], W[:, 6:]
                q = (np.einsum('ni,nj,k->nijk', X, Y, c) + np.einsum('ni,j,nk->nijk', X, b, Z)
                     + np.einsum('i,nj,nk->nijk', a, Y, Z)).reshape(512, -1) % 2
                reduce = F.reducer(gf_tangent(F, a, b, c))
                qc = reduce(q) @ pw
                tc = int(reduce(T.reshape(1, -1))[0] @ pw)
                kernel = [int((np.concatenate([al * a, be * b, ga * c]) % 2 * (1 << np.arange(9))).sum())
                          for al in (0, 1) for be in (0, 1) for ga in (0, 1) if (al + be + ga) % 2 == 0]
                wsum, qsum = wcode[P1] ^ wcode[P2], qc[P1] ^ qc[P2]
                key = (wsum.astype(np.int64) << 27) | qsum
                order = np.argsort(key, kind='stable')
                skey = key[order]
                for k in kernel:
                    target = ((wsum ^ k).astype(np.int64) << 27) | (qsum ^ tc)
                    pos = np.minimum(np.searchsorted(skey, target), len(skey) - 1)
                    hit = np.nonzero(skey[pos] == target)[0]
                    if len(hit):
                        i = hit[0]
                        j = order[pos[i]]
                        ws = [W[P1[i]], W[P2[i]], W[P1[j]], W[P2[j]]]
                        rest = T.reshape(-1).copy()
                        for w in ws:
                            rest = (rest + q[int(np.nonzero(wcode == (w * (1 << np.arange(9))).sum())[0][0])]) % 2
                        y = F.solve(gf_tangent(F, a, b, c), rest)
                        terms = []
                        for n, w in enumerate(ws):
                            second = (y[:3], y[3:6], y[6:]) if n == 0 else (np.zeros(3, dtype=np.int64),) * 3
                            terms.append(((a, w[:3], second[0]), (b, w[3:6], second[1]), (c, w[6:], second[2])))
                        cert = dict(h=2, terms=terms)
                        assert border_check(F, T, cert)
                        return cert
    return None


CONFLICTS = 5 * 10 ** 6
BINARY = {2: (1, ()), 4: (2, (1, 1)), 8: (3, (1, 1, 0))}


def border_sat(T, q, h, r=4):
    """A border decomposition with r terms of order h over F_q (q = 2, 4, or 8) found by a SAT solver
    (python-sat) within CONFLICTS conflicts, or None; None also when python-sat is not installed."""
    try:
        from pysat.formula import IDPool
        from pysat.solvers import Cadical153
    except ImportError:
        return None
    pool, clauses, done = IDPool(), [], set()
    m, low = BINARY[q]
    red, cur = [], [1] + [0] * (m - 1)
    for e in range(2 * m - 1):  # red[e]: the coefficients of t^e reduced by the modulus
        red.append(cur[:])
        top, cur = cur[-1], [0] + cur[:-1]
        if top:
            cur = [(x + y) % 2 for x, y in zip(cur, low)]

    def X(t, f, d, i, b):
        return pool.id(('x', t, f, d, i, b))

    def AND(lits):
        v = pool.id(('and',) + tuple(sorted(lits)))
        if v not in done:
            done.add(v)
            clauses.extend([[-v, l] for l in lits] + [[v] + [-l for l in lits]])
        return v

    def XOR_eq(lits, value):
        if not lits:
            if value:
                clauses.append([])
            return
        acc = lits[0]
        for l in lits[1:]:
            nv = pool.id(('xor', acc, l))
            if nv not in done:
                done.add(nv)
                clauses.extend([[-nv, acc, l], [-nv, -acc, -l], [nv, -acc, l], [nv, acc, -l]])
            acc = nv
        clauses.append([acc] if value else [-acc])

    def mul(A, B):
        prod = lambda U, V: [tuple(sorted(set(x + y))) for x in U for y in V]
        out = [[] for _ in range(m)]
        for i in range(m):
            for j in range(m):
                P = prod(A[i], B[j])
                for k in range(m):
                    if red[i + j][k]:
                        out[k] += P
        return out

    for e in range(h + 1):
        for i, j, k in itertools.product(range(3), repeat=3):
            bits = [[] for _ in range(m)]
            for t in range(r):
                for da in range(e + 1):
                    for db in range(e + 1 - da):
                        lit = lambda f, d, x: [[(X(t, f, d, x, bb),)] for bb in range(m)]
                        P = mul(mul(lit(0, da, i), lit(1, db, j)), lit(2, e - da - db, k))
                        for bb in range(m):
                            bits[bb] += P[bb]
            for bb in range(m):
                count = {}
                for mono in bits[bb]:
                    count[mono] = count.get(mono, 0) + 1
                lits = [AND(list(mono)) if len(mono) > 1 else mono[0] for mono, c in count.items() if c % 2]
                XOR_eq(lits, int(T[i, j, k]) if (e == h and bb == 0) else 0)
    solver = Cadical153(bootstrap_with=clauses)
    solver.conf_budget(CONFLICTS)
    if not solver.solve_limited():
        return None
    model = set(l for l in solver.get_model() if l > 0)
    terms = [tuple(tuple(np.array([sum(1 << bb for bb in range(m) if X(t, f, d, i, bb) in model)
                                   for i in range(3)], dtype=np.int64) for d in range(h + 1))
                   for f in range(3)) for t in range(r)]
    cert = dict(h=h, terms=terms)
    assert border_check(gf_field(q), T, cert)
    return cert


REMAINDERS = 4


def border_remainder(T):
    """A rank-one tensor u (x) v (x) w over F_2 such that T - uvw has all degree-one Koszul
    flattenings of rank at most 6 (among the first REMAINDERS such tensors), and a border
    decomposition of T - uvw with three terms of order 1 over F_2, F_8, or F_4; together with
    eps uvw they give four terms for T."""
    T = np.array(T, dtype=np.int64) % 2
    vs = [np.array(v, dtype=np.int64) for v in itertools.product(range(2), repeat=3) if any(v)]
    candidates = [(u, v, w) for u in vs for v in vs for w in vs
                  if max(koszul_rank((T + np.einsum('i,j,k->ijk', u, v, w)) % 2, m) for m in range(3)) <= 6]
    for u, v, w in candidates[:REMAINDERS]:
        S = (T + np.einsum('i,j,k->ijk', u, v, w)) % 2
        for q in (2, 8, 4):
            cert = border_sat(S, q, 1, r=3)
            if cert is not None:
                z = np.zeros(3, dtype=np.int64)
                cert['terms'].append(((z, u), (v, z), (w, z)))
                assert border_check(gf_field(q), T, cert)
                return q, cert
    return None


def koszul_rank(T, mode):
    """Rank over F_2 of the degree-one Koszul flattening of a 3 x 3 x 3 tensor along a mode."""
    sl = np.moveaxis(T, mode, 0)
    pairs = {(0, 1): 0, (0, 2): 1, (1, 2): 2}
    M = np.zeros((9, 9), dtype=np.int64)
    for x in range(3):
        for j in range(3):
            for i in range(3):
                if i != x:
                    w = pairs[(min(x, i), max(x, i))]
                    for k in range(3):
                        M[w * 3 + k, x * 3 + j] ^= int(sl[i, j, k])
    return gf_field(2).rank(M % 2)


def certify(T):
    """(q, certificate) by the searches in turn: one tangent space plus two rank-one tensors over F_2,
    two tangent spaces over F_2, the second-order search over F_2, SAT searches for four terms of
    order 1 over F_2 and F_4, border_remainder, and a SAT search of order 2 over F_2."""
    F2 = gf_field(2)
    for search in (lambda: border_tangent(F2, T, 4), lambda: border_two_tangents(F2, T),
                   lambda: border_second_order(T)):
        cert = search()
        if cert is not None:
            return 2, cert
    for q, h in ((2, 1), (4, 1)):
        cert = border_sat(T, q, h)
        if cert is not None:
            return q, cert
    found = border_remainder(T)
    if found is not None:
        return found
    cert = border_sat(T, 2, 2)
    return None if cert is None else (2, cert)


def tensor(code):
    v = int(code, 16)
    T = np.zeros((3, 3, 3), dtype=np.int64)
    for k in range(3):
        for i in range(3):
            for j in range(3):
                if (v >> (9 * k + 3 * i + j)) & 1:
                    T[i, j, k] = 1
    return T


def classes():
    """The classes with border rank 4 and tensor rank at least 5, and every class with its values."""
    with gzip.open(TABLE, 'rt', newline='') as fh:
        rows = list(csv.DictReader(fh))
    values = {}
    for r in rows:
        values.setdefault(r['tensor_equivalence_code'], (int(r['tr']), int(r['br_lower']), int(r['br_upper'])))
    need = sorted(c for c, (tr, lo, up) in values.items() if up == 4 and tr >= 5)
    return need, values


def _search(code):
    return code, certify(tensor(code))


def to_json(q, cert):
    return {'field': q, 'h': cert['h'],
            'terms': [[[''.join(str(int(x)) for x in v) for v in f] for f in t] for t in cert['terms']]}


def from_json(entry):
    return dict(h=entry['h'], terms=[tuple(tuple(np.array([int(ch) for ch in v], dtype=np.int64) for v in f)
                                           for f in t) for t in entry['terms']])


def check():
    need, values = classes()
    with gzip.open(OUT, 'rt') as fh:
        stored = json.load(fh)
    bad = [c for c in need if c not in stored or len(stored[c]['terms']) != 4
           or not border_check(gf_field(stored[c]['field']), tensor(c), from_json(stored[c]))]
    print(f'{len(need)} classes with border rank 4 and tensor rank at least 5, '
          f'{len(stored)} border decompositions stored, {len(bad)} failed')
    return not bad and len(stored) == len(need)


def main():
    parser = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    parser.add_argument('--check', action='store_true', help='only re-check the stored decompositions')
    parser.add_argument('--jobs', type=int, default=8)
    args = parser.parse_args()
    if args.check:
        sys.exit(0 if check() else 1)
    need, _ = classes()
    with Pool(args.jobs) as pool:
        found = dict(pool.map(_search, need, chunksize=1))
    missing = [c for c in need if found[c] is None]
    entries = {c: to_json(*found[c]) for c in need if found[c] is not None}
    data = json.dumps(entries, separators=(',', ':')) + '\n'
    with gzip.GzipFile(OUT, 'wb', mtime=0) as raw:
        raw.write(data.encode('utf-8'))
    print(f'{len(entries)} of {len(need)} classes certified; without a certificate: {missing}')
    sys.exit(0 if check() and not missing else 1)


if __name__ == '__main__':
    main()
