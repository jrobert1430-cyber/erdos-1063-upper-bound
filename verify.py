#!/usr/bin/env python3
"""Independent verification script for the Erdős Problem #1063 upper bound.

Verifies:
1. For every k in [27, 500], there exists a prime p with k/2 < p <= 2*(k-1)/3.
2. For every k in [27, 50], the explicit witness (n, i0) constructed in
   Erdos1063UpperBound.lean satisfies:
   - 2*k <= n < 2 * lcm(1, ..., k-1) + k
   - (n - i0) does NOT divide math.comb(n, k)
   - every other (n - i) for 0 <= i < k, i != i0 DOES divide math.comb(n, k).
"""

import math
import sys


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def find_prime_in_interval(k: int) -> int | None:
    lo = k // 2 + 1
    hi = (2 * (k - 1)) // 3
    for p in range(lo, hi + 1):
        if is_prime(p):
            return p
    return None


def main() -> int:
    # 1. Verify prime existence in (k/2, 2*(k-1)/3] for all 27 <= k <= 500
    for k in range(27, 501):
        p = find_prime_in_interval(k)
        assert p is not None, f"No prime in (k/2, 2*(k-1)/3] for k={k}"
        assert k < 2 * p and 3 * p <= 2 * (k - 1)

    # 2. Exact math.comb verification of the explicit witness for all 27 <= k <= 50
    for k in range(27, 51):
        p = find_prime_in_interval(k)
        assert p is not None
        L = math.lcm(*range(1, k))
        assert (k * L) % p == 0
        M = (k * L) // p
        r = M % p
        assert 1 <= r < p
        if r <= (p - 1) // 2:
            n, i0 = M, 0
        else:
            n, i0 = M + (k - 1), k - 1

        assert 2 * k <= n < 2 * L + k, f"Bounds failed at k={k}"
        C = math.comb(n, k)
        non_divisors = [i for i in range(k) if C % (n - i) != 0]
        assert non_divisors == [i0], (
            f"Exact all-but-one failed at k={k}: expected [{i0}], got {non_divisors}"
        )

    print("PASS: Prime interval verified for k=27..500; exact math.comb witness verified for k=27..50.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
