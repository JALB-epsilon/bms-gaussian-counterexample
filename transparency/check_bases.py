#!/usr/bin/env python3
"""Exact arithmetic checks for Figure 1 and the other-prime companion note.

Run with Python 3.9 or later. These finite computations check identities
at the specified moduli. The general estimates are proved in Other_bases.md.
"""
from collections import Counter
from fractions import Fraction as F


def require(condition, data):
    if not condition:
        raise ValueError(data)


def figure():
    atoms = (F(3, 5), F(7, 25), F(22, 25))
    expected = ((216, F(504, 5), F(1584, 5)), (0, 144, 144), (0, 0, 0))
    for multiplier, angles in zip((1, 5, 25), expected):
        phases = tuple(360 * ((a * multiplier) % 1) for a in atoms)
        require(phases == angles, ("Figure 1", multiplier, phases))


def shell(prime, block, depth):
    b = prime**block
    modulus = b**depth
    members = [u for u in range(modulus) if u % b]
    require(len(members) == (b - 1) * (modulus // b), (b, depth, "size"))
    counts = Counter((u + v) % modulus for u in members for v in members)
    for y in range(modulus):
        # The first summand avoids 0 and y modulo b. They coincide when b divides y.
        first_digits = b - 1 if y % b == 0 else b - 2
        require(counts[y] == first_digits * (modulus // b), (b, depth, y, "pairs"))
        # Sum X^(yu) at a primitive root of order prime^(block*depth).
        # Subtract the claimed integer value and factor the remaining
        # polynomial into multiples of 1 + X^(m/p) + ... + X^((p-1)m/p).
        coeff = [0] * modulus
        for u in members:
            coeff[y * u % modulus] += 1
        coeff[0] -= modulus * int(y == 0) - (modulus // b) * int(y % (modulus // b) == 0)
        stride = modulus // prime
        require(coeff[stride:] == coeff[:-stride], (b, depth, y, "character"))
    return modulus


def cutoffs(b):
    m = b**6
    outer = ((3 * m + 1) // 2, 2 * m)
    inner = ((m + 2 * b - 1) // (2 * b), 5 * m // (6 * b))
    require(0 < inner[0] < inner[1] < F(m, b) < m < outer[0] < outer[1],
            (b, "site interval"))
    norm_bound = sum(F(j + i, j - i) for i, j in (inner, outer))
    require(norm_bound < 20, (b, "kernel bound", norm_bound))
    if b == 5:
        require(inner == ((m + 9) // 10, m // 6), (b, "original cutoff"))


def main():
    figure()
    tested = sum(shell(b, 1, depth) for b in (2, 3) for depth in (1, 2))
    for prime, block in [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (23, 1)]:
        cutoffs(prime**block)
        for depth in (1, 2):
            tested += shell(prime, block, depth)
    print("Figure 1, eight cutoff examples and", tested,
          "character sums with representation counts passed.")


if __name__ == "__main__":
    main()
