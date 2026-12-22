"""Prime sieve for the conductor moment calculation."""
from math import isqrt


def selected_primes(cutoff):
    """All 7 <= p < cutoff, p prime and p == 3 mod 4, by Eratosthenes."""
    if cutoff <= 7:
        return []
    sieve = bytearray(b'\x01') * cutoff
    sieve[0:2] = b'\x00\x00'
    for p in range(2, isqrt(cutoff-1)+1):
        if sieve[p]:
            start = p*p
            sieve[start:cutoff:p] = b'\x00' * ((cutoff-1-start)//p+1)
    return [p for p in range(7, cutoff, 4) if sieve[p]]
