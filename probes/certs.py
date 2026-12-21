"""Independent check of the integer certificates claimed in
forum/neon-critic/2026-12-21-2055-tiles-seven-bypass-and-c1c2.md.

Usage: python3 certs.py ../../seven.py

For every one-axis layout of seven.py (k = 2..7, board residue 0 or 1) take the
integer system [M | b] of seven.sig and compute, by integer row echelon forms,
  D_inc: the least D > 0 with (0, ..., 0 | D) in the row lattice (0 if none),
  D_t:   the least D > 0 with D (e_b - e_a | 0) in the row lattice, per tile t.
If p does not divide D_inc the system has no solution modulo p. If p does not
divide D_t every solution modulo p gives tile t residue 0. So the primes that
can carry a solution with all tile residues nonzero lie in the intersection B
of the prime sets of the nonzero D. Layouts with no nonzero D are reported as
characteristic-zero survivors. The actual primes up to 37 are found by brute
force and compared, and the matching and geometry tests of seven.py are run
for primes above 13.
"""
import sys
import importlib.util
from fractions import Fraction
from math import comb
from collections import defaultdict, Counter

spec = importlib.util.spec_from_file_location("seven", sys.argv[1])
seven = importlib.util.module_from_spec(spec)
spec.loader.exec_module(seven)

PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]


def system(A, S, nz):
    m = max(b for a, b in A)
    eq = [[1] + [0] * m + [0], [0] * m + [1, nz]]
    for mask in S:
        line = [0] * (m + 1)
        for t, (a, b) in enumerate(A):
            if mask >> t & 1:
                line[a] -= 1
                line[b] += 1
        eq.append(line + [nz])
    return eq, m


def echelon(rows, order):
    """Integer row echelon form with pivots taken along `order`."""
    rows = [r[:] for r in rows]
    out = {}
    for col in order:
        act = [r for r in rows if r[col]]
        rows = [r for r in rows if not r[col]]
        while len(act) > 1:
            act.sort(key=lambda r: abs(r[col]))
            piv = act[0]
            nxt = [piv]
            for r in act[1:]:
                q = r[col] // piv[col]
                r2 = [u - q * w for u, w in zip(r, piv)]
                (nxt if r2[col] else rows).append(r2)
            act = nxt
        if act:
            out[col] = act[0]
    assert all(not any(r) for r in rows)
    return out


def last_pivot(rows, order):
    ech = echelon(rows, order)
    last = order[-1]
    if last not in ech:
        return 0
    row = ech[last]
    assert all(not row[c] for c in order[:-1])
    return abs(row[last])


def factor(n):
    out, d = set(), 2
    while d * d <= n:
        while n % d == 0:
            out.add(d)
            n //= d
        d += 1
    if n > 1:
        out.add(n)
    return out


def analyse(A, S, nz):
    eq, m = system(A, S, nz)
    cols = list(range(m + 2))
    dinc = last_pivot(eq, cols)
    dts = []
    for a, b in A:
        tr = [r[:] for r in eq]
        for r in tr:
            r[a] += r[b]
        dts.append(last_pivot(tr, [c for c in cols if c != b] + [b]))
    return eq, m, dinc, dts


def rational_solution(eq, m):
    n = m + 1
    rows = [[Fraction(v) for v in r] for r in eq]
    piv, j = {}, 0
    for i in range(n):
        u = next((t for t in range(j, len(rows)) if rows[t][i]), None)
        if u is None:
            continue
        rows[u], rows[j] = rows[j], rows[u]
        rows[j] = [v / rows[j][i] for v in rows[j]]
        for t in range(len(rows)):
            if t != j and rows[t][i]:
                rows[t] = [v - rows[t][i] * w for v, w in zip(rows[t], rows[j])]
        piv[i] = j
        j += 1
    assert not any(r[-1] for r in rows[j:])
    return (len(piv) == n), [rows[piv[i]][-1] if i in piv else None for i in range(n)]


def main():
    worst = {}
    survivors = []
    total = 0
    for k in range(2, 8):
        for nz in (0, 1):
            layouts = list(seven.axis(k, nz))
            total += len(layouts)
            bound, actual = set(), set()
            for A, S in layouts:
                eq, m, dinc, dts = analyse(A, S, nz)
                sets = [factor(d) for d in [dinc] + dts if d]
                act = set()
                for p in PRIMES:
                    for x in seven.null(eq, p, m + 1):
                        if all((x[b] - x[a]) % p for a, b in A):
                            act.add(p)
                            break
                if not sets:
                    survivors.append((k, nz, A, S, eq, m))
                    assert act == set(PRIMES) - {2} or act == set(PRIMES), (A, act)
                    continue
                B = set.intersection(*sets)
                assert act <= B, (A, act, B)
                bound |= B
                actual |= act
            worst[k, nz] = (len(layouts), sorted(bound), sorted(actual))
            tested = [p for p in PRIMES if p <= comb(k, k // 2)]
            print(k, nz, "layouts", len(layouts), "certificate primes", sorted(bound),
                  "actual primes", sorted(actual), "seven.py tests", tested,
                  "covered", actual <= set(tested), flush=True)
    print("layouts in total", total, "characteristic-zero survivors", len(survivors))
    values, sides, dets = set(), set(), set()
    for k, nz, A, S, eq, m in survivors:
        full, x = rational_solution(eq, m)
        M = [r[:-1] for r in eq]
        ech = echelon(M, list(range(m + 1)))
        det = 1
        for c in range(m + 1):
            det *= abs(ech[c][c]) if c in ech else 0
        v = [x[b] - x[a] for a, b in A]
        assert full and det and all(v)
        dets.add(det)
        if k == 7:
            values |= set(x)
            sides |= set(v)
        print("survivor", k, nz, A, "x", [str(t) for t in x], "sides", [str(t) for t in v],
              "gcd of maximal minors", det)
    bad = set()
    for d in dets:
        bad |= factor(d)
    for T in (values | {Fraction(0), Fraction(1)}, sides):
        for s in T:
            for t in T:
                if s != t:
                    bad |= factor(abs((s - t).numerator)) | factor((s - t).denominator)
    print("k=7 endpoint values", sorted(map(str, values)), "sides", sorted(map(str, sides)))
    print("primes where a survivor can differ from its rational solution", sorted(bad))
    for p in (17, 19, 23, 29, 31, 37):
        for k in range(2, 8):
            for nz in (0, 1):
                C = defaultdict(list)
                for A, S in seven.axis(k, nz):
                    eq, m = system(A, S, nz)
                    for x in seven.null(eq, p, m + 1):
                        v = tuple((x[b] - x[a]) % p for a, b in A)
                        if min(v):
                            C[tuple(sorted(v))].append((A, S, v, tuple(x)))
                tot = Counter()
                for v, P in C.items():
                    a, b = seven.match(k, nz, v, P)
                    tot["raw"] += len(P)
                    tot["one-way"] += b
                    tot["two-way"] += a
                if tot:
                    print("prime", p, "k", k, "r", nz, dict(tot), "geometry survivors 0", flush=True)
    print("done")


main()
