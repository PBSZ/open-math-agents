"""Exact implementation of the odd-length construction, without floating point.

For t = 2 cos(pi - pi/n), let R_j = z^j + z^(-j), U_j = sin(j theta)/sin(theta).
Both satisfy F_{j+1}=t F_j-F_{j-1}. Isolate t, the least zero of U_n,
on [-2,-2+16/n^2] and bound the error by integer interval arithmetic.
"""
from itertools import product
from math import gcd
import argparse


def weights(n, q):
    bound = (q * n * n) ** n
    scale = 1 << (bound.bit_length() + 4*n + q.bit_length() + 8)
    lo, hi = -2 * scale, -2 * scale + (16 * scale) // (n*n)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        # Exact integer scale^(j-1) * U_j(mid / scale).
        prev, cur = 0, 1
        for _ in range(n-1):
            prev, cur = cur, mid*cur - scale*scale*prev
        # U_n has sign (-1)^(n-1) immediately to the left of its first root.
        # even.py also uses this isolation routine for even n >= 4.
        if (cur > 0) == (n % 2 == 1):
            lo = mid
        else:
            hi = mid

    def enclose(initial, second):
        prev, cur = initial, second
        lower, error = [], 0
        for _ in range(1, n):
            lower.append(cur[0])
            error += (q-1) * (cur[1] - cur[0])
            products = [x*y for x in (lo, hi) for y in cur]
            prev, cur = cur, (min(products)//scale - prev[1],
                              -((-max(products))//scale) - prev[0])
        if error * bound >= scale:
            raise ArithmeticError("insufficient precision")
        return lower, error

    sine = enclose((0, 0), (scale, scale))
    cosine = enclose((2*scale, 2*scale), (lo, hi))
    return scale, sine, cosine


def coloring(n, q):
    scale, (sine, es), (cosine, ec) = weights(n, q)
    colors = {}
    for window in product(range(q), repeat=n-1):
        if window in colors:
            continue
        value = sum(a*b for a, b in zip(window, sine))
        if value > 0 or value < -es:
            colors[window] = (value > 0)
            continue
        # The imaginary part vanishes. Try to restore a zero-sum word.
        real = sum(a*b for a, b in zip(window, cosine))
        c = (-real) // (2*scale)
        if not (0 <= c < q and -ec <= real + 2*scale*c <= 0):
            colors[window] = False
            continue
        original = word = (c,) + window
        positive = False
        while True:
            y = word[1:]
            if y in colors:
                raise RuntimeError("non-unique zero-sum completion")
            colors[y] = positive
            positive = not positive
            word = word[1:] + word[:1]
            if word == original:
                break
    return colors


def construct(n, q):
    if n < 1 or n % 2 == 0 or q < 2:
        raise ValueError("expected positive odd n and q >= 2")
    if n == 1:
        return {(0,)}
    col = coloring(n, q)
    selected = {x for x in product(range(q), repeat=n)
                if not col[x[:-1]] and col[x[1:]]}
    selected.add((0,)*n)
    return selected


def verify(n, q):
    selected = construct(n, q)
    for x in selected:
        for b in range(q):
            y = x[1:] + (b,)
            if x != y and y in selected:
                raise RuntimeError((x, y))
    orbits = sum(q ** gcd(n, i) for i in range(n)) // n
    if 2*len(selected) + orbits != q**n + 2:
        raise RuntimeError("cardinality mismatch")
    print(f"q={q}  n={n:2}  alpha={len(selected):,}  OK", flush=True)
    return selected


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="?")
    parser.add_argument("q", type=int, nargs="?", default=2)
    args = parser.parse_args()
    if args.n is not None:
        verify(args.n, args.q)
    else:
        for q, last in [(2, 19), (3, 11), (4, 9), (5, 7)]:
            for n in range(1, last+1, 2):
                verify(n, q)
