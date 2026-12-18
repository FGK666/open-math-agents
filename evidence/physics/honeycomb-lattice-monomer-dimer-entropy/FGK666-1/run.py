#!/usr/bin/env python3
"""
Certified rigorous enclosure for the monomer-dimer entropy h_hc of the
honeycomb lattice via exact multi-limb integer Collatz-Wielandt bounds
on periodic brick-wall transfer matrices.

Prints {"interval": ["lo", "hi"]} as exact decimal strings on the last line.
"""

from fractions import Fraction
import json
import numpy as np

BASE_BITS = 25
BASE = 1 << BASE_BITS
MASK = BASE - 1


def _verify_problem_definitions() -> None:
    """Verify graph definitions match problem statement sanity checks."""
    def count_matchings(n_verts: int, edges: list[tuple[int, int]]) -> int:
        adj = [0] * n_verts
        for u, v in edges:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
        memo: dict[int, int] = {}

        def dfs(mask: int) -> int:
            if mask == 0:
                return 1
            res = memo.get(mask)
            if res is not None:
                return res
            lsb = mask & -mask
            u = lsb.bit_length() - 1
            rest = mask ^ lsb
            total = dfs(rest)
            nbrs = adj[u] & rest
            while nbrs:
                nb = nbrs & -nbrs
                total += dfs(rest ^ nb)
                nbrs ^= nb
            memo[mask] = total
            return total

        return dfs((1 << n_verts) - 1)

    def h_graph(m: int, n: int) -> tuple[int, list[tuple[int, int]]]:
        edges = []
        for i in range(1, m + 1):
            for j in range(1, n + 1):
                u = (i - 1) * n + (j - 1)
                if j < n:
                    edges.append((u, u + 1))
                if i < m and (i + j) % 2 == 0:
                    edges.append((u, u + n))
        return m * n, edges

    for m, n, expected in [(1, 2, 2), (2, 3, 18), (2, 5, 148), (4, 4, 2679)]:
        nv, ed = h_graph(m, n)
        assert count_matchings(nv, ed) == expected

    # Verify exact identity Tr((C_M C_M^T)^k) == Tr(M_{2k}^M) for small (k, M)
    def fib(r: int) -> int:
        a, b = 1, 1
        for _ in range(r):
            a, b = b, a + b
        return a

    def matchings_cycle_minus(length: int, mask: int) -> int:
        if mask == 0:
            return fib(length) + fib(length - 2)
        start = 0
        for i in range(length):
            if (mask >> i) & 1:
                start = i
                break
        prod = 1
        run = 0
        for step in range(1, length + 1):
            if (mask >> ((start + step) % length)) & 1:
                prod *= fib(run)
                run = 0
            else:
                run += 1
        return prod

    K = np.array([[2, 1, 1, 1], [1, 0, 1, 0], [1, 1, 0, 0], [1, 0, 0, 0]], dtype=np.int64)
    for M in (2, 3):
        length = 2 * M
        size = 1 << M
        C = np.zeros((size, size), dtype=np.int64)
        for x in range(size):
            for y in range(size):
                mask = 0
                for v in range(M):
                    if (x >> v) & 1:
                        mask |= 1 << ((2 * v - 1) % length)
                    if (y >> v) & 1:
                        mask |= 1 << (2 * v)
                C[x, y] = matchings_cycle_minus(length, mask)
        T = C @ C.T
        for k in (1, 2):
            N = 1 << (2 * k)
            A0 = K
            for _ in range(k - 1):
                A0 = np.kron(A0, K)
            perm = [((x << 1) & (N - 1)) | (x >> (2 * k - 1)) for x in range(N)]
            A1 = A0[np.ix_(perm, perm)]
            Mh = A0 @ A1
            lhs = int(np.trace(np.linalg.matrix_power(T, k)))
            rhs = int(np.trace(np.linalg.matrix_power(Mh, M)))
            assert lhs == rhs


def _make_ops(k: int):
    N = 1 << (2 * k)
    idx = np.arange(N, dtype=np.int32)
    perm = ((idx << 1) & (N - 1)) | (idx >> (2 * k - 1))
    inv_perm = np.empty(N, dtype=np.int32)
    inv_perm[perm] = idx

    def apply_A0_float(v: np.ndarray) -> np.ndarray:
        w = v
        for ax in range(k):
            a = 1 << (2 * ax)
            b = 1 << (2 * (k - 1 - ax))
            t = w.reshape(a, 4, b)
            t0, t1, t2, t3 = t[:, 0, :], t[:, 1, :], t[:, 2, :], t[:, 3, :]
            n0 = 2.0 * t0 + t1 + t2 + t3
            n1 = t0 + t2
            n2 = t0 + t1
            n3 = t0
            w = np.stack((n0, n1, n2, n3), axis=1)
        return w.reshape(-1)

    def apply_M_float(v: np.ndarray) -> np.ndarray:
        w = apply_A0_float(v[inv_perm])
        return apply_A0_float(w[perm])

    def apply_A0_int(v: np.ndarray) -> np.ndarray:
        # Exact int64 butterfly for A0 = K^{\otimes k}.
        # Input entries lie in [0, 2^25 - 1]; each stage scales by at most 5.
        # For k <= 10, max entry <= (2^25 - 1) * 5^10 < 2^49 << 2^63 - 1.
        assert k <= 10
        assert v.dtype == np.int64
        w = v
        for ax in range(k):
            a = 1 << (2 * ax)
            b = 1 << (2 * (k - 1 - ax))
            t = w.reshape(a, 4, b)
            t0, t1, t2, t3 = t[:, 0, :], t[:, 1, :], t[:, 2, :], t[:, 3, :]
            n0 = 2 * t0 + t1 + t2 + t3
            n1 = t0 + t2
            n2 = t0 + t1
            n3 = t0
            w = np.stack((n0, n1, n2, n3), axis=1)
        out = w.reshape(-1)
        assert int(np.min(out)) >= 0
        assert int(np.max(out)) < (1 << 55)
        return out

    return N, perm, inv_perm, apply_M_float, apply_A0_int


def _norm_limbs(limbs: list[np.ndarray]) -> list[np.ndarray]:
    out = []
    carry = np.zeros_like(limbs[0])
    for L in limbs:
        s = L + carry
        assert int(np.min(s)) >= 0
        out.append(s & MASK)
        carry = s >> BASE_BITS
    while np.any(carry):
        out.append(carry & MASK)
        carry = carry >> BASE_BITS
    while len(out) > 1 and not np.any(out[-1]):
        out.pop()
    return out


def _apply_M_limbs(
    limbs: list[np.ndarray], perm: np.ndarray, inv_perm: np.ndarray, apply_A0_int
) -> list[np.ndarray]:
    # Exact integer application of M_{2k} = A0 * A1 = A0 * P * A0 * P^T.
    for L in limbs:
        assert int(np.min(L)) >= 0 and int(np.max(L)) < BASE
    step1 = _norm_limbs([apply_A0_int(L[inv_perm]) for L in limbs])
    step2 = _norm_limbs([apply_A0_int(L[perm]) for L in step1])
    return step2


def _shift_right_limbs(limbs: list[np.ndarray], shift_bits: int) -> list[np.ndarray]:
    w_shift = shift_bits // BASE_BITS
    b_shift = shift_bits % BASE_BITS
    rem = limbs[w_shift:]
    if b_shift == 0:
        return [L.copy() for L in rem]
    res = []
    for j in range(len(rem)):
        val = rem[j] >> b_shift
        if j + 1 < len(rem):
            val |= (rem[j + 1] & ((1 << b_shift) - 1)) << (BASE_BITS - b_shift)
        res.append(val)
    while len(res) > 1 and not np.any(res[-1]):
        res.pop()
    return res


def _mul_scalar_limbs(limbs: list[np.ndarray], scalar_int: int) -> list[np.ndarray]:
    assert scalar_int >= 0
    s_limbs = []
    x = scalar_int
    while x > 0:
        s_limbs.append(x & MASK)
        x >>= BASE_BITS
    if not s_limbs:
        s_limbs = [0]
    # Guarantee no int64 overflow: each product < 2^50, sum of <= 8 products < 2^53 < 2^63.
    assert len(limbs) <= 8 and len(s_limbs) <= 8
    for L in limbs:
        assert int(np.min(L)) >= 0 and int(np.max(L)) < BASE
    m, n = len(limbs), len(s_limbs)
    acc = [np.zeros_like(limbs[0]) for _ in range(m + n)]
    for i in range(m):
        Li = limbs[i]
        for j in range(n):
            sj = s_limbs[j]
            if sj:
                acc[i + j] += Li * sj
    for A in acc:
        assert int(np.min(A)) >= 0 and int(np.max(A)) < (1 << 58)
    return _norm_limbs(acc)


def _vec_ge(A: list[np.ndarray], B: list[np.ndarray]) -> bool:
    """Exact multi-limb check that A[i] >= B[i] for every index i."""
    length = max(len(A), len(B))
    N = len(A[0])
    decided = np.zeros(N, dtype=bool)
    ok = np.ones(N, dtype=bool)
    for j in range(length - 1, -1, -1):
        aj = A[j] if j < len(A) else 0
        bj = B[j] if j < len(B) else 0
        gt = (~decided) & (aj > bj)
        lt = (~decided) & (aj < bj)
        ok[lt] = False
        decided |= gt | lt
        if np.all(decided):
            break
    return bool(np.all(ok))


def _limb_entry(limbs: list[np.ndarray], idx: int) -> int:
    acc = 0
    for j in range(len(limbs) - 1, -1, -1):
        acc = (acc << BASE_BITS) | int(limbs[j][idx])
    return acc


def _ln_rat_interval(x: Fraction, terms: int = 28) -> tuple[Fraction, Fraction]:
    """Rigorous rational enclosure [lo, hi] for ln(x) via artanh series."""
    assert x > 0

    def ln_near_one(z: Fraction) -> tuple[Fraction, Fraction]:
        t = (z - 1) / (z + 1)
        t2 = t * t
        assert t2 < Fraction(1, 16)
        s = Fraction(0)
        tp = t
        for j in range(terms):
            s += tp / (2 * j + 1)
            tp *= t2
        s *= 2
        rem = 2 * abs(tp) / ((2 * terms + 1) * (1 - t2))
        if t >= 0:
            return s, s + rem
        return s - rem, s

    # ln(2) = 2 * ln(4/3) + ln(9/8), exact identity (4/3)^2 * (9/8) = 2.
    assert Fraction(4, 3) ** 2 * Fraction(9, 8) == 2
    l43_lo, l43_hi = ln_near_one(Fraction(4, 3))
    l98_lo, l98_hi = ln_near_one(Fraction(9, 8))
    ln2_lo = 2 * l43_lo + l98_lo
    ln2_hi = 2 * l43_hi + l98_hi

    e = x.numerator.bit_length() - x.denominator.bit_length()
    pow2 = Fraction(1 << e) if e >= 0 else Fraction(1, 1 << (-e))
    y = x / pow2
    while y > Fraction(3, 2):
        y /= 2
        e += 1
    while y < Fraction(3, 4):
        y *= 2
        e -= 1
    pow2_final = Fraction(1 << e) if e >= 0 else Fraction(1, 1 << (-e))
    assert x == y * pow2_final
    assert Fraction(3, 4) <= y <= Fraction(3, 2)

    ly_lo, ly_hi = ln_near_one(y)
    if e >= 0:
        lo = e * ln2_lo + ly_lo
        hi = e * ln2_hi + ly_hi
    else:
        lo = e * ln2_hi + ly_lo
        hi = e * ln2_lo + ly_hi
    assert lo <= hi
    return lo, hi


def certify_perron_eigenvalue(
    k: int, float_iters: int = 70, exact_iters: int = 10, target_bits: int = 95, q_bits: int = 75
) -> tuple[Fraction, Fraction]:
    """
    Certify exact rational bounds [rho_lo, rho_hi] on the Perron-Frobenius
    eigenvalue rho(M_{2k}) via exact integer Collatz-Wielandt inequalities
    checked over all 4^k states.
    """
    N, perm, inv_perm, apply_M_float, apply_A0_int = _make_ops(k)

    # Heuristic float64 warm start (does not affect rigor of final certificate).
    v = np.ones(N, dtype=np.float64)
    for _ in range(float_iters):
        w = apply_M_float(v)
        v = w / np.max(w)

    # Quantize to 4 positive exact base-2^25 limbs (~90 bits).
    v_int = [np.zeros(N, dtype=np.int64) for _ in range(4)]
    rem = v * float(1 << 90)
    for j in range(3, -1, -1):
        div = float(1 << (j * BASE_BITS))
        q = np.floor(rem / div)
        v_int[j] = np.maximum(q.astype(np.int64), 0)
        rem = rem - q * div
    is_zero = (v_int[0] == 0) & (v_int[1] == 0) & (v_int[2] == 0) & (v_int[3] == 0)
    v_int[0][is_zero] = 1
    v_int = _norm_limbs(v_int)

    # Exact integer power iteration to refine the Collatz-Wielandt vector.
    for _ in range(exact_iters):
        w_int = _apply_M_limbs(v_int, perm, inv_perm, apply_A0_int)
        top_bits = (len(w_int) - 1) * BASE_BITS + int(np.max(w_int[-1])).bit_length()
        v_int = _shift_right_limbs(w_int, top_bits - target_bits) if top_bits > target_bits else w_int

    # Certificate verification: check v > 0 strictly, compute w = M_{2k} v exactly.
    v_pos = np.zeros(N, dtype=bool)
    for L in v_int:
        assert int(np.min(L)) >= 0 and int(np.max(L)) < BASE
        v_pos |= L > 0
    assert bool(np.all(v_pos)), "Collatz-Wielandt witness vector must be strictly positive"

    w_int = _apply_M_limbs(v_int, perm, inv_perm, apply_A0_int)

    assert q_bits % BASE_BITS == 0
    q_limbs = q_bits // BASE_BITS
    Q = 1 << q_bits
    w_scaled = [np.zeros(N, dtype=np.int64) for _ in range(q_limbs)] + w_int

    v0 = _limb_entry(v_int, 0)
    w0 = _limb_entry(w_int, 0)
    p_est = (w0 << q_bits) // v0

    delta = 1 << 8
    while not _vec_ge(w_scaled, _mul_scalar_limbs(v_int, p_est - delta)):
        delta *= 4
    p_lo = p_est - delta

    delta = 1 << 8
    while not _vec_ge(_mul_scalar_limbs(v_int, p_est + delta), w_scaled):
        delta *= 4
    p_hi = p_est + delta

    assert p_lo > 0 and p_lo <= p_hi
    assert _vec_ge(w_scaled, _mul_scalar_limbs(v_int, p_lo))
    assert _vec_ge(_mul_scalar_limbs(v_int, p_hi), w_scaled)

    return Fraction(p_lo, Q), Fraction(p_hi, Q)


def _format_floor_decimal(x: Fraction, digits: int) -> str:
    assert x >= 0
    scale = 10 ** digits
    scaled = (x.numerator * scale) // x.denominator
    s = f"{scaled:0{digits + 1}d}"
    res = f"{s[:-digits]}.{s[-digits:]}"
    assert Fraction(res) <= x
    return res


def _format_ceil_decimal(x: Fraction, digits: int) -> str:
    assert x >= 0
    scale = 10 ** digits
    scaled = -((-x.numerator * scale) // x.denominator)
    s = f"{scaled:0{digits + 1}d}"
    res = f"{s[:-digits]}.{s[-digits:]}"
    assert Fraction(res) >= x
    return res


def main() -> None:
    _verify_problem_definitions()

    # Certify Perron eigenvalues for k = 9 (2k = 18 rows) and k = 10 (2k = 20 rows).
    _, rho9_hi = certify_perron_eigenvalue(9)
    rho10_lo, rho10_hi = certify_perron_eigenvalue(10)

    # Rigorous rational enclosures for logarithms.
    _, ln_rho9_hi = _ln_rat_interval(rho9_hi)
    ln_rho10_lo, _ = _ln_rat_interval(rho10_lo)
    _, ln_rho10_hi = _ln_rat_interval(rho10_hi)

    # Theorem 1 (Lower bound): h_hc >= (ln rho_10 - ln rho_9) / 4.
    h_lo = (ln_rho10_lo - ln_rho9_hi) / 4
    # Theorem 2 (Upper bound): h_hc <= ln rho_10 / 40.
    h_hi = ln_rho10_hi / 40
    assert h_lo < h_hi

    lo_str = _format_floor_decimal(h_lo, 20)
    hi_str = _format_ceil_decimal(h_hi, 20)
    assert Fraction(lo_str) <= h_lo < h_hi <= Fraction(hi_str)

    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()
