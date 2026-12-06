#!/usr/bin/env python3
"""
High-precision (120-digit Decimal + exact integer math.comb) independent auditor
for the October 12, 2026 HQC specification (Section 6.1, Tables 6, 7, 8, 14, 16).

Checks:
  - Proposition 6.1.1 (exact p_tilde)
  - Proposition 6.1.2 (exact p_star) vs Table 14
  - Proposition 6.1.3 (Simple RM DFR bound)
  - Proposition 6.1.4 (Improved RM DFR bound, exact A_w) vs Table 14
  - Theorem 6.1 (Model 1 concatenated DFR with Prop 6.1.3 and Prop 6.1.4) vs Table 16 (Model 2)
  - Section 6.1.5 deterministic tie-breaking > k1 coupling bound (Model 1)
"""

import math
from decimal import Decimal, getcontext

getcontext().prec = 120

LN2 = Decimal(2).ln()


def log2_dec(x: Decimal) -> float:
    if x <= 0:
        return float("-inf")
    return float(x.ln() / LN2)


def prop_6_1_1_exact(n: int, w: int, wr: int) -> Decimal:
    """Exact p_tilde from Proposition 6.1.1."""
    denom = math.comb(n, w) * math.comb(n, wr)
    num = 0
    for ell in range(1, min(w, wr) + 1, 2):
        num += math.comb(n, ell) * math.comb(n - ell, w - ell) * math.comb(n - w, wr - ell)
    return Decimal(num) / Decimal(denom)


def prop_6_1_2_exact(n: int, w: int, wr: int, we: int):
    """Exact p_tilde and p_star from Propositions 6.1.1 & 6.1.2."""
    pt = prop_6_1_1_exact(n, w, wr)
    one = Decimal(1)
    two_pt_q = Decimal(2) * pt * (one - pt)
    same = (one - pt) ** 2 + pt ** 2
    we_frac = Decimal(we) / Decimal(n)
    p_star = two_pt_q * (one - we_frac) + same * we_frac
    return pt, p_star


def prop_6_1_3_bound(di: int, p: Decimal) -> Decimal:
    """Simple RM union bound (Proposition 6.1.3)."""
    one_m_p = Decimal(1) - p
    s = Decimal(0)
    for j in range(di // 2, di + 1):
        s += Decimal(math.comb(di, j)) * (p ** j) * (one_m_p ** (di - j))
    return Decimal(255) * s


def prop_6_1_4_bound(n2p: int, di: int, p: Decimal):
    """
    Improved RM bound (Proposition 6.1.4):
      A_w = min(C(n2p, w),
                (255/2)*C(di, di/2)*C(di, w - di/2)
                + 255 * sum_{j=di/2+1}^{di} C(di, j)*C(di, w - j)
                + (1/2)*C(255, 2) * sum_{j=0}^{di/2} C(di/2, j)*C(3*di/2, w - di + j))
    Returns (p_i, P_tie_bound) where P_tie_bound sums the tie term (Eq. 6) capped at C(n2p, w).
    """
    assert n2p == 2 * di
    half_di = di // 2
    three_half_di = 3 * half_di
    c255_2 = math.comb(255, 2)
    one_m_p = Decimal(1) - p

    pi = Decimal(0)
    p_tie = Decimal(0)

    # Precompute C(di, j) and C(half_di, j)
    c_di = [math.comb(di, j) for j in range(di + 1)]
    c_hdi = [math.comb(half_di, j) for j in range(half_di + 1)]

    for w in range(half_di, n2p + 1):
        cap = math.comb(n2p, w)
        # Compute 2 * raw_A_w as an exact integer
        term_tie_2 = 0
        if 0 <= w - half_di <= di:
            term_tie_2 = 255 * c_di[half_di] * c_di[w - half_di]

        term_b_2 = 0
        j_lo = max(half_di + 1, w - di)
        j_hi = min(di, w)
        for j in range(j_lo, j_hi + 1):
            term_b_2 += c_di[j] * c_di[w - j]
        term_b_2 *= 510  # 2 * 255

        term_a2_2 = 0
        # Exact Eq. (7): sum_{j=0}^{di/2} C(di/2, j)^3 * C(di/2, w - di + j)
        j2_lo = max(0, di - w)
        j2_hi = min(half_di, half_di + di - w)
        for j in range(j2_lo, j2_hi + 1):
            term_a2_2 += (c_hdi[j] ** 3) * c_hdi[w - di + j]
        term_a2_2 *= c255_2  # 2 * (1/2) * C(255, 2)

        raw_2 = term_tie_2 + term_b_2 + term_a2_2
        if raw_2 >= 2 * cap:
            a_w = Decimal(cap)
        else:
            a_w = Decimal(raw_2) / Decimal(2)

        prob_w = (p ** w) * (one_m_p ** (n2p - w))
        pi += a_w * prob_w

        # Eq. (6) tie bound: min(C(n2p, w), 255 * C(di, di/2) * C(di, w - di/2))
        tie_w = min(cap, term_tie_2)
        p_tie += Decimal(tie_w) * prob_w

    return pi, p_tie


def theorem_6_1_dfr(n1: int, t1: int, pi: Decimal) -> Decimal:
    """Concatenated code DFR under Model 1 (Theorem 6.1)."""
    one_m_pi = Decimal(1) - pi
    s = Decimal(0)
    for ell in range(t1 + 1, n1 + 1):
        s += Decimal(math.comb(n1, ell)) * (pi ** ell) * (one_m_pi ** (n1 - ell))
    return s


def main():
    params = [
        # (name, n, n1, k1, t1, n2p, di, w, wr, we, spec_pstar, spec_t14, spec_t16_m2)
        ("HQC-1", 17669, 46, 16, 15, 384, 192, 67, 76, 76, 0.3449, -9.82, -127.9),
        ("HQC-3", 35851, 56, 24, 16, 640, 320, 101, 114, 114, 0.3636, -13.65, -196.4),
        ("HQC-5", 57637, 90, 32, 29, 640, 320, 132, 150, 150, 0.3750, -10.72, -257.0),
    ]

    print("=" * 98)
    print("HQC 2026-10-12 Specification Exact 120-Digit Independent Audit (Section 6.1)")
    print("=" * 98)

    for name, n, n1, k1, t1, n2p, di, w, wr, we, spec_pstar, spec_t14, spec_t16_m2 in params:
        pt, p_star = prop_6_1_2_exact(n, w, wr, we)
        pi_613 = prop_6_1_3_bound(di, p_star)
        pi_614, p_tie = prop_6_1_4_bound(n2p, di, p_star)
        dfr_m1_613 = theorem_6_1_dfr(n1, t1, pi_613)
        dfr_m1_614 = theorem_6_1_dfr(n1, t1, pi_614)
        tie_coupling = Decimal(math.comb(n1, k1 + 1)) * (p_tie ** (k1 + 1))

        print(f"\n--- {name} (n={n}, n1={n1}, k1={k1}, t1={t1}, dRM=[{n2p},8,{di}], w={w}, wr=we={wr}) ---")
        print(f"  Prop 6.1.1 p_tilde       = {float(pt):.10f}")
        print(f"  Prop 6.1.2 p_star        = {float(p_star):.10f}   (Spec Table 14: {spec_pstar:.4f})")
        print(f"  Prop 6.1.3 log2(p_i)     = {log2_dec(pi_613):.6f}")
        print(f"  Prop 6.1.4 log2(p_i)     = {log2_dec(pi_614):.6f}   (Spec Table 14: {spec_t14:.2f})")
        print(f"  Thm  6.1 (Prop 6.1.3)    = {log2_dec(dfr_m1_613):.4f}   (Model 1, simple RM)")
        print(f"  Thm  6.1 (Prop 6.1.4)    = {log2_dec(dfr_m1_614):.4f}   (Model 1, improved RM)")
        print(f"  Spec Table 16 (Model 2)  = {spec_t16_m2:.1f}       (Model 2 claimed gain: {log2_dec(dfr_m1_614) - spec_t16_m2:+.2f} bits)")
        print(f"  Sec  6.1.5 log2(P_tie)   = {log2_dec(p_tie):.4f}")
        print(f"  Sec  6.1.5 >k1 tie bound = {log2_dec(tie_coupling):.4f}   (Spec Sec 6.1.5: <-133 / <-296)")


if __name__ == "__main__":
    main()
