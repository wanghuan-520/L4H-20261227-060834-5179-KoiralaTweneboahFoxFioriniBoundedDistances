from math import isqrt, prod


SHIFTS = (3, 5, 7, 9, 11)
DIVISORS = (17, 19, 23, 29, 31)
MODULUS = 6 * prod(DIVISORS)
RESIDUE = 14390303
LIMIT = 10000


def primes_through(limit):
    prime = bytearray(b"\1") * (limit + 1)
    prime[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p*p::p] = b"\0" * (((limit - p*p)//p) + 1)
    return [p for p in range(2, limit + 1) if prime[p]]


def is_prime(n, primes):
    if n < 2:
        return False
    for p in primes:
        if p*p > n:
            return True
        if n % p == 0:
            return n == p
    raise ValueError("insufficient trial division bound")


def main():
    assert MODULUS == 40072026
    assert all((2*RESIDUE+h) % p == 0 for h, p in zip(SHIFTS, DIVISORS))
    assert all(all(x % p for x in (RESIDUE, RESIDUE+6, 2*RESIDUE+1, 2*RESIDUE+13))
               for p in (2, 3, *DIVISORS))
    small = primes_through(isqrt(2*(RESIDUE+MODULUS*LIMIT)+13) + 1)
    matches = []
    for t in range(LIMIT + 1):
        q = MODULUS*t + RESIDUE
        if all(is_prime(x, small) for x in (q, q+6, 2*q+1, 2*q+13)):
            a, b = 2*q+1, 2*q+13
            assert all(not is_prime(r, small) for r in range(a+1, b))
            matches.append((t, q, a, b))
    print(f"tested {LIMIT + 1} progression indices; matches={len(matches)}")
    for row in matches:
        print(row)


if __name__ == "__main__":
    main()
