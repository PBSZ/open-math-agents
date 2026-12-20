"""Second certificate checker: direct successors and all Hamming layers.
Requires NumPy. Memory usage is independent of certificate size.
"""
import argparse
import gzip
from math import comb, gcd
from pathlib import Path

import numpy as np


def phi(d):
    return sum(gcd(d, j) == 1 for j in range(1, d+1))


def required(n):
    length = n + 1
    previous = 0
    result = []
    for k in range(length+1):
        numerator = sum(phi(d) * comb(length//d, k//d)
                        for d in range(1, length+1) if gcd(length, k) % d == 0)
        if numerator % length:
            raise RuntimeError("nonintegral necklace count")
        capacity = (comb(length, k) - numerator//length)//2 + (k in (0, length))
        previous = capacity - previous
        if k < length:
            result.append(previous)
    if previous or result != result[::-1]:
        raise RuntimeError("inconsistent layer constraints")
    return result


def verify(n):
    if n < 2 or n % 2:
        raise ValueError("expected positive even length")
    file = Path(__file__).resolve().parent / "certificates" / f"n{n:02d}.bin.gz"
    N = 1 << n
    counts = np.zeros(n+1, dtype=np.int64)
    if n == 2:
        if gzip.decompress(file.read_bytes()) != b"\x09":
            raise ValueError("invalid length-two certificate")
        counts[0] = counts[2] = 1
    else:
        width = min(1 << 20, N//2)
        pop = np.array([i.bit_count() for i in range(width)], dtype=np.uint8)

        def read(stream, size):
            data = stream.read(size // 8)
            if len(data)*8 != size:
                raise ValueError("truncated certificate")
            return np.unpackbits(np.frombuffer(data, dtype=np.uint8), bitorder="little")

        # For consecutive sources x, their two target addresses 2x, 2x+1
        # form a single consecutive block modulo N. Restart after N/2.
        with gzip.open(file, "rb") as src:
            for half in range(2):
                with gzip.open(file, "rb") as dst:
                    for j in range(half*N//2, (half+1)*N//2, width):
                        sources = read(src, width)
                        targets = read(dst, 2*width)
                        if j == 0:
                            targets[0] = 0
                        if j+width == N:
                            targets[-1] = 0
                        if np.any(sources & (targets[::2] | targets[1::2])):
                            raise ValueError(f"forbidden adjacency in block {j}")
                        # Block boundaries are powers of two, so no bit carries.
                        hist = np.bincount(pop[sources != 0])
                        start = j.bit_count()
                        counts[start:start+len(hist)] += hist
                    if dst.read(1):
                        raise ValueError("trailing bytes")
            if src.read(1):
                raise ValueError("trailing bytes")
    if counts.tolist() != required(n):
        raise ValueError((n, counts.tolist(), required(n)))
    print(f"n={n:2}  edges OK  {n+1:2} layers OK  total {counts.sum():,}", flush=True)
    return counts


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("orders", type=int, nargs="*")
    args = cli.parse_args()
    for length in args.orders or range(2, 33, 2):
        verify(length)
