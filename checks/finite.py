"""Independent finite sanity checks of Ren's construction. No Lean output is used.

Each matrix is a list of sparse *columns*. Do exact integer arithmetic first,
then use the full directed supports after reduction. A modulus of 0 tests Q.
The finite checks are illustrative. The field-uniform proofs are in TDA/.
"""
from __future__ import annotations

from collections import defaultdict
from itertools import product
from math import prod
import json

Column = dict[int, int]
Matrix = list[Column]


def check(test: bool, msg: str) -> None:
    if not test:
        raise ValueError(msg)


def clean(col: Column) -> Column:
    return {r: a for r, a in col.items() if a}


def identity(n: int) -> Matrix:
    return [{i: 1} for i in range(n)]


def multiply(a: Matrix, b: Matrix) -> Matrix:
    out = []
    for col in b:
        v = defaultdict(int)
        for j, x in col.items():
            for i, y in a[j].items():
                v[i] += x * y
        out.append(clean(v))
    return out


def complement(a: Matrix) -> Matrix:
    out = []
    for j, col in enumerate(a):
        v = {i: -x for i, x in col.items()}
        v[j] = v.get(j, 0) + 1
        out.append(clean(v))
    return out


def tensor(a: Matrix, rows: int, h: int) -> Matrix:
    # Lexicographic order of words. The empty word gives a one-by-one identity.
    out = []
    for cols in product(a, repeat=h):
        v = {}
        for entries in product(*(col.items() for col in cols)):
            row = 0
            for r, _ in entries:
                row = rows * row + r
            v[row] = prod(x for _, x in entries)
        out.append(v)
    return out


def block(a: Matrix, r: int, j: int, mat: Matrix, factor: int = 1) -> None:
    for k, col in enumerate(mat):
        dest = a[j + k]
        for i, x in col.items():
            check(i + r not in dest, "overlapping blocks")
            dest[i + r] = factor * x


def zeros(n: int) -> Matrix:
    return [{} for _ in range(n)]


def construct(c: int, h: int):
    check(c >= 1 and c % 2 == 1 and h >= 0, "bad parameters")
    b, layers = 2 ** (2 * c - 1), (c + 1) // 2
    p = b - 1
    m, q = b**h, p**h
    C, H = zeros(p), zeros(b)
    for a in range(1, b):
        d = a & -a
        C[a - 1] = {a: 1, (a + d) % b: -1}
        H[a][a - 1], H[a - d][a - 1] = 1, -1
    check(multiply(C, H) == [{i: 1, (i + 1) % b: -1} for i in range(b)], "CH")
    Ch, Hh = tensor(C, b, h), tensor(H, p, h)
    R = complement(multiply(Ch, Hh))
    v = 3 * (m + q)
    F, G = zeros(m), zeros(v)
    for rho, sign in enumerate([1, 1, -1]):
        r = rho * (m + q)
        block(F, r, 0, identity(m))
        block(F, r + m, 0, Hh)
        block(G, 0, r, R, sign)
        block(G, 0, r + m, Ch, sign)
    check(multiply(G, F) == identity(m), "GF")
    P = multiply(F, G)
    D = complement(P)
    n = m + layers * v
    A, B = zeros(n), zeros(n)
    # x and z both have offset zero, on opposite sides.
    block(A, m, 0, F)
    block(A, 0, n - v, G)
    block(B, 0, m, G)
    block(B, n - v, 0, F)
    targets = set()
    for j in range(layers):
        off = m + j * v
        block(A, off, off, D)
        block(B, off, off, D)
        if j:
            block(A, off, off - v, P)
            block(B, off - v, off, P)
        for rho in range(3):
            targets.update(off + rho * (m + q) + m + i for i in range(q))
    check(multiply(A, B) == identity(n) == multiply(B, A), "AB or BA over Z")
    check(len(targets) == 3 * layers * q, "wrong target labels")
    return A, B, m, targets


def reached(g: list[set[int]], start: int, steps: int) -> set[int]:
    seen, front = {start}, {start}
    for _ in range(steps):
        front = {w for v in front for w in g[v]} - seen
        seen.update(front)
    return seen


def supports(A: Matrix, B: Matrix, m: int, c: int, mod: int):
    n = len(A)
    graph = [set() for _ in range(2 * n)]
    reverse = [set() for _ in range(2 * n)]
    for M, src, dst in [(A, 0, n), (B, n, 0)]:
        for j, col in enumerate(M):
            for i, a in col.items():
                if mod == 0 or a % mod != 0:
                    graph[src + j].add(dst + i)
                    reverse[dst + i].add(src + j)
    out, back, mutual = set(), set(), set()
    for x in range(m):
        f = {r - n for r in reached(graph, x, c) if r >= n}
        b = {r - n for r in reached(reverse, x, c) if r >= n}
        mutual.update(f & b)   # Intersect before taking the union.
        out.update(f)
        back.update(b)
    return mutual, out & back


def main() -> None:
    cases = [(1, 0), (1, 1), (1, 2), (1, 3), (3, 1)]
    total = 0
    for c, h in cases:
        A, B, m, expected = construct(c, h)
        for mod in [0, 2, 3, 5]:
            mutual, split = supports(A, B, m, c, mod)
            check(mutual == expected, f"unexpected target, {c=} {h=} {mod=}")
            if (c, h) == (1, 2):
                check((len(A), m, len(mutual), len(split)) == (19, 4, 3, 15), "19x19")
            print(json.dumps(dict(c=c, h=h, field=f"F{mod}" if mod else "Q", n=len(A),
                                  S=m, same=len(mutual), split=len(split), strict=len(mutual) < m)))
            total += 1
    print(f"PASS {total} finite support checks, {len(cases)} integer inverse pairs")


if __name__ == "__main__":
    main()
