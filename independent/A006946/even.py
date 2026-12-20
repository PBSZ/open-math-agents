"""Exact finite test of the twisted-orbit lower bound in EVEN.md.

This builds a cut directly from the two completions of each window.
No SAT solver, search program or certificate is used.
"""
import argparse
from itertools import product

from odd import weights
from verify import independent, upper


def construct(n):
    if n < 4 or n % 2:
        raise ValueError("expected even n >= 4")
    # S = Im Z / sin(delta); R = 2 Re Z; t = -2 cos(delta).
    D, (sines, es), (cosines, ec) = weights(n, 10**6 * n**5)
    t = cosines[0]
    bound = 1024 * n**5
    err = bound * (1 + es + ec)
    if 2 * err * bound**n >= D:
        raise ArithmeticError("increase interval precision")

    def sign(value, scale):
        if abs(value) <= err * scale:
            return 0
        return 1 if value > 0 else -1

    colors = bytearray(1 << (n-1))
    core = bytearray(1 << n)
    for i, y in enumerate(product((-1, 1), repeat=n-1)):
        S = sum(a*b for a, b in zip(y, sines))
        R = sum(a*b for a, b in zip(y, cosines))
        inside = sum((-1)**j * y[j-1] * y[j] for j in range(1, n-1))
        A0 = inside - y[0] - y[-1]
        A1 = inside + y[0] + y[-1]
        a, b = abs(R - 2*D), abs(R + 2*D)
        # At the critical parameter, break a tie by taking the left limit.
        Bnum = b*A0 + a*A1
        score = (2*D-t)*S*(a+b) + Bnum*D*D
        chosen = sign(score, D**2)
        if not chosen:
            chosen = -sign(Bnum, 1)
        colors[i] = (chosen > 0)
        common = 4*(4*D*D-t*t)*S*S
        for j, r, A in ((i, a, A0), (i + len(colors), b, A1)):
            # 16 |Z|^2 < (2+t) A^2
            gap = (2*D+t)*A*A*D**3 - 4*r*r*D*D - common
            core[j] = (sign(gap, D**3) > 0)

    data = bytearray(1 << (n-3))
    mask = (1 << n)-1
    for x in range(1 << n):
        if colors[x >> 1] == 0 and colors[x & (mask >> 1)]:
            data[x >> 3] |= 1 << (x & 7)

    # Check the orbit claim on every orbit, including short ones.
    seen = bytearray(1 << n)
    for x in range(1 << n):
        if seen[x]:
            continue
        length = count = 0
        j = x
        while not seen[j]:
            seen[j] = 1
            if core[j] != core[x]:
                raise RuntimeError("the strict inequality is not invariant")
            count += (data[j >> 3] >> (j & 7)) & 1
            length += 1
            j = ((j << 1) & mask) | (1 - (j >> (n-1)))
        if (not core[x] and length != 2*n) or 2*count < length-2+2*core[x]:
            raise RuntimeError((n, x, count, length))
    if not independent(n, data):
        raise RuntimeError("adjacent words")
    return data, sum(core)


def run(n):
    data, g = construct(n)
    size = sum(a.bit_count() for a in data)
    lower = (1 << (n-1)) - ((1 << n)-g)//(2*n)
    if ((1 << n)-g) % (2*n) or not lower <= size <= upper(n):
        raise RuntimeError((n, g, lower, size))
    print(f"n={n:2}  G={g:6}  bound={lower:8}  built={size:8}  upper={upper(n):8}",
          flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("orders", type=int, nargs="*")
    args = cli.parse_args()
    for order in args.orders or range(4, 19, 2):
        run(order)
