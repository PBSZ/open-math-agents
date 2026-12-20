"""Independent verifier for A006946 witnesses. Standard Python 3.10+ only.

Bit x (low bit first) selects the unsigned n-bit integer x. For a middle
word y, a forbidden shift has the form ay -> yb, for bits a and b.
"""
import argparse
import gzip
from math import gcd
from pathlib import Path


BASE = Path(__file__).resolve().parent


def necklaces(n, q=2):
    return sum(q ** gcd(i, n) for i in range(n)) // n


def upper(n):
    length = n if n % 2 else n + 1
    return 1 + ((1 << length) - necklaces(length)) // (2 if n % 2 else 4)


def pack(value):
    """For each of eight consecutive y, test whether y0 or y1 was selected."""
    return sum(1 << i for i in range(8) if value & (3 << (2 * i)))


PACK = bytes(map(pack, range(65536)))


def independent(n, data):
    if n < 1:
        return False
    size = 1 << n
    if len(data) != (size + 7) // 8 or data[-1] >> ((size - 1) % 8 + 1):
        return False

    def chosen(i):
        return (data[i >> 3] >> (i & 7)) & 1

    if n < 4:
        return all(x == y or not chosen(x) or not chosen(y)
                   for x in range(size) for b in (0, 1)
                   for y in [(2 * x + b) % size])

    h = size // 2
    # Check the two constant words separately, then remove their self-loops.
    if chosen(0) and (chosen(1) or chosen(h)):
        return False
    if chosen(size - 1) and (chosen(h - 1) or chosen(size - 2)):
        return False
    bits = bytearray(data)
    bits[0] &= 0xfe
    bits[-1] &= 0x7f
    half = h // 8
    for j in range(half):
        left = bits[j] | bits[half + j]  # ay
        if left and left & PACK[bits[2*j] | (bits[2*j+1] << 8)]:  # yb
            return False
    return True


def check(n, data):
    if not independent(n, data):
        raise ValueError(f"n={n}: invalid bitset or adjacent distinct words")
    card = sum(x.bit_count() for x in memoryview(data).cast("B" if n < 6 else "Q"))
    if card != upper(n):
        raise ValueError(f"n={n}: got {card}, expected {upper(n)}")
    return card


def oracle(n, mask):
    words = [format(i, f"0{n}b") for i in range(1 << n) if (mask >> i) & 1]
    return all(x == y or x[1:] != y[:-1] for x in words for y in words)


def tests():
    for n in range(1, 5):
        count = best = ways = 0
        for mask in range(1 << (1 << n)):
            data = mask.to_bytes(((1 << n) + 7) // 8, "little")
            valid = independent(n, data)
            if valid != oracle(n, mask):
                raise RuntimeError((n, mask))
            if valid:
                count += 1
                if mask.bit_count() > best:
                    best, ways = mask.bit_count(), 0
                ways += mask.bit_count() == best
        if best != upper(n):
            raise RuntimeError(f"small optimum failed at n={n}")
        print(f"n={n}  valid={count}  maximum={best}  maximizers={ways}")
    for n, invalid in [(1, b"\x04"), (2, b"\x19"), (3, b""),
                       (4, b"\x02\x01"), (4, b"\x01\x80\x00")]:
        if independent(n, invalid):
            raise RuntimeError(f"invalid input accepted at n={n}")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--test", action="store_true")
    cli.add_argument("--raw", nargs=2, metavar=("N", "FILE"))
    cli.add_argument("orders", type=int, nargs="*")
    args = cli.parse_args()
    if args.test:
        tests()
    if args.raw:
        n, path = args.raw
        print(n, check(int(n), Path(path).read_bytes()))
        return
    for n in args.orders or range(2, 33, 2):
        path = BASE / "certificates" / f"n{n:02}.bin.gz"
        with gzip.open(path, "rb") as stream:
            data = stream.read(((1 << n) + 7) // 8 + 1)
        print(f"n={n:2}  alpha={check(n, data):,}  OK", flush=True)


if __name__ == "__main__":
    main()
