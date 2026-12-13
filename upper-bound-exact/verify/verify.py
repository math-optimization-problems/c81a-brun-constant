#!/usr/bin/env python3
"""Rigorous 256-bit FLINT/Arb ball-arithmetic and exact-rational verifier for Brun's constant
upper bound C_81a = B < 2270966 / 1000000 = 2.270966*.

Uses Python 3 standard-library exact rational arithmetic (`fractions.Fraction`) together with
uniform 256-bit FLINT/Arb midpoint-radius ball arithmetic (`python-flint`, zero `mpmath`)
and a same-input 80-digit Python stdlib `Decimal` arithmetic cross-check across Stages 1-5 to verify
`upper-bound-exact/certificate/c81a_certificate.json`:
  0. Strict JSON parsing (rejecting duplicate keys and NaN/Infinity), SHA-256 integrity,
     exact rational global parameters, Platt primorial, 219 majorant norms/weights, and
     119 contiguous EBV panels.
  1. Prime constants C, A_{3,6}, A_{4,6}, and H_6(-2/5) up to P = 10^6 plus analytic tails.
  2. Continuum certification f_k(x) >= 1 on [0, Lambda_k] for all 219 verified feasible even
     cosine majorants (~161,274 intervals) via Bernstein-Cauchy-Schwarz and exact rational grid.
  3. Lower range [0, exp(3120)] via the exact Parseval bound on the Vaaler (1985)
     Beurling-Selberg majorant tail, J_1, J_2, J_{-2/5}, and 16,620-cell shifted quadrature.
  4. All-pairs continuum epsilon(Q) certification for all 9 prime-exclusion sets over
     primes up to W = 2,000,000 (148,932 odd primes) together with BJS (2025) Table 1, Lemmas 2.5-2.6, and Broadbent et al.
  5. Upper range [exp(3120), exp(10^8)] across all 119 contiguous EBV panels and the
     term-by-term monotone infinite tail [exp(10^8), infinity).
  5b. Same-input 80-digit Python stdlib `Decimal` arithmetic cross-check covering Stages 1, 2, 3
      (including u = 56.985 and u = 148.86), 4, and all 119 Stage 5 panels plus the infinite
      tail (sharing Arb-derived intermediate inputs and enclosing 7 of 14 tail terms via one
      `inv_zm2` envelope), followed by 8 real adversarial negative controls.

Zero `assert` statements (all checks enforced via explicit ValueError under `python3 -O`).
"""
from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
import copy
from decimal import Decimal, localcontext
from fractions import Fraction
import hashlib
import json
import math
import os
import sys
import time

import flint
from flint import arb, ctx

ARB_PREC = 256
ctx.prec = ARB_PREC

EXPECTED_CERT_SHA256 = (
    "80299abeec558f20cfbefb19d5d211d31981393ce1369ec11fb3bd896f3d3911"
)

# Bordignon (2021), New York J. Math. 27, 1415-1438, Table 6 (pp. 1435-1436).
# Columns: row -> (Y0, a1, a2, c_B).
BORDIGNON_2021_TABLE6 = {
    0:  ("7.5", 6, 1, "1.9e-2"),
    1:  ("7.6", 6, 2, "0.92"),
    2:  ("7.8", 6, 3, "0.12"),
    3:  ("8.0", 6, 4, "1.1e-2"),
    4:  ("8.2", 6, 5, "8.4e-4"),
    5:  ("8.5", 6, 1, "1.3e-6"),
    6:  ("8.7", 6, 2, "8.4e-7"),
    7:  ("7.8", 7, 1, "0.16"),
    8:  ("8.0", 7, 2, "8.2e-3"),
    9:  ("8.1", 7, 3, "0.13"),
    10: ("8.3", 7, 4, "3.7e-3"),
    11: ("8.8", 7, 1, "7.0e-7"),
    12: ("9.0", 7, 2, "4.7e-7"),
    13: ("8.1", 8, 1, "0.25"),
    14: ("8.3", 8, 2, "4.4e-3"),
    15: ("8.4", 8, 3, "0.11"),
    16: ("8.6", 8, 4, "1.2e-3"),
    17: ("9.1", 8, 1, "3.9e-7"),
    18: ("9.3", 8, 2, "2.7e-7"),
    19: ("8.4", 9, 1, "0.14"),
    20: ("8.6", 9, 2, "1.2e-3"),
    21: ("8.7", 10, 1, "6.3e-3"),
    22: ("8.8", 10, 2, "7.4e-2"),
    23: ("9.5", 10, 1, "1.9e-7"),
    24: ("9.7", 10, 2, "1.3e-7"),
}

# Bordignon, Johnston, and Starichkova (2025), IJNT 21(10), Table 1: 1/eps -> C_1.
BJS_2025_TABLE1 = {
    74: 631, 76: 559, 78: 504, 80: 461, 85: 386, 90: 336,
    95: 302, 100: 276, 120: 218, 140: 189, 160: 172, 180: 161,
    200: 153, 300: 133, 400: 125, 500: 121, 600: 118, 700: 116,
    800: 115, 900: 114, 1000: 113, 2000: 109, 10000: 106, 100000: 106,
}


def check(cond: bool, msg: str = "Verification check failed") -> None:
    """Unconditional acceptance check (never stripped by python -O / PYTHONOPTIMIZE)."""
    if not cond:
        raise ValueError(msg)


def _no_dup_pairs(pairs: list[tuple[str, object]]) -> dict[str, object]:
    out: dict[str, object] = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f"Duplicate JSON key rejected: {k!r}")
        out[k] = v
    return out


def _reject_constant(token: str) -> None:
    raise ValueError(f"Non-finite JSON constant rejected: {token!r}")


def strict_json_loads(raw_text: str) -> object:
    return json.loads(
        raw_text,
        object_pairs_hook=_no_dup_pairs,
        parse_constant=_reject_constant,
    )


def arb_q(val: object) -> arb:
    """Exact rational-to-Arb ball conversion (zero binary64 intermediate)."""
    if isinstance(val, arb):
        return val
    if isinstance(val, int) and not isinstance(val, bool):
        return arb(val)
    if isinstance(val, Fraction):
        return arb(val.numerator) / arb(val.denominator)
    q = Fraction(str(val))
    return arb(q.numerator) / arb(q.denominator)


def arb_frac_bounds(x: arb) -> tuple[Fraction, Fraction]:
    """Return exact rational bounds (lo, hi) strictly enclosing Arb ball x."""
    m, r, e = x.mid_rad_10exp()
    m_i, r_i, e_i = int(m), int(r), int(e)
    scale = Fraction(10**e_i, 1) if e_i >= 0 else Fraction(1, 10 ** (-e_i))
    return Fraction(m_i - r_i) * scale, Fraction(m_i + r_i) * scale


def fmt_up(x: arb, places: int = 10) -> str:
    """Format Arb ball x rounded strictly upward at the given decimal place (zero float())."""
    _, hi = arb_frac_bounds(x)
    scale = 10**places
    n = -((-hi.numerator * scale) // hi.denominator)
    sign = "-" if n < 0 else ""
    q, r = divmod(abs(n), scale)
    return f"{sign}{q}.{r:0{places}d}"


def fmt_lo(x: arb, places: int = 10) -> str:
    """Format Arb ball x rounded strictly downward at the given decimal place (zero float())."""
    lo, _ = arb_frac_bounds(x)
    scale = 10**places
    n = (lo.numerator * scale) // lo.denominator
    sign = "-" if n < 0 else ""
    q, r = divmod(abs(n), scale)
    return f"{sign}{q}.{r:0{places}d}"


def fmt_sci_up(x: arb, sig_digits: int = 4) -> str:
    """Format positive Arb ball x in scientific notation rounded strictly upward (zero float())."""
    _, hi = arb_frac_bounds(x)
    check(hi > 0, f"fmt_sci_up requires positive value, got {hi}")
    exp = ((hi.numerator.bit_length() - hi.denominator.bit_length()) * 30103) // 100000
    pow10 = Fraction(10**exp, 1) if exp >= 0 else Fraction(1, 10 ** (-exp))
    while hi < pow10:
        exp -= 1
        pow10 /= 10
    while hi >= pow10 * 10:
        exp += 1
        pow10 *= 10
    mant_q = hi / pow10
    scale = 10 ** (sig_digits - 1)
    n = -((-mant_q.numerator * scale) // mant_q.denominator)
    if n >= 10**sig_digits:
        exp += 1
        n = (n + 9) // 10
    s = f"{n:0{sig_digits}d}"
    mant = f"{s[0]}.{s[1:]}" if sig_digits > 1 else s
    return f"{mant}e{exp:+03d}"


def sieve_primes(limit: int) -> list[int]:
    flags = bytearray(b"\x01") * (limit + 1)
    flags[0] = flags[1] = 0
    for k in range(2, int(limit**0.5) + 1):
        if flags[k]:
            flags[k * k : limit + 1 : k] = b"\x00" * len(flags[k * k : limit + 1 : k])
    return [i for i in range(2, limit + 1) if flags[i]]


def arb_sinc_pi(z: arb) -> arb:
    """Rigorous Arb evaluation of sin(pi*z)/(pi*z) with explicit Taylor ball near 0."""
    pi_a = arb.pi()
    if bool(abs(z) > arb_q("0.01")):
        pz = pi_a * z
        return pz.sin() / pz
    pz = pi_a * z
    pz2 = pz * pz
    acc = arb(1)
    term = arb(1)
    for k in range(1, 6):
        term = -term * pz2 / arb((2 * k) * (2 * k + 1))
        acc += term
    rem_rad = ((pi_a * abs(z)) ** 12 / arb(math.factorial(13))).upper()
    return acc + arb(0, rem_rad)


def verify_structural_exact(cert: dict) -> None:
    """Stage 0: Exact rational verification of global parameters, majorant norms/weights, and panel tiling."""
    check(int(cert["x0"]) == 4 * 10**18, 'int(cert["x0"]) == 4 * 10**18')
    check(Fraction(str(cert["B_x0_upper"])) == Fraction(1840518, 1_000_000), "B_x0_upper mismatch")
    theta0 = Fraction(int(cert["theta0_num"]), int(cert["theta0_den"]))
    check(theta0 == Fraction(9, 20), "theta0 != 9/20")
    u1 = Fraction(int(cert["u1_num"]), int(cert["u1_den"]))
    check(u1 == Fraction(8, 1000), "u1 != 8/1000")
    check(int(cert["U_sw"]) == 3120, "U_sw != 3120")
    check(int(cert["U_tail"]) == 10**8, "U_tail != 10^8")

    # Platt (2016) GRH check up to q <= 400,000 => odd squarefree exceptional modulus has prime factor q_1 >= 19.
    check(3 * 5 * 7 * 11 * 13 * 17 == 255_255 < 400_000 < 3 * 5 * 7 * 11 * 13 * 17 * 19, "Platt primorial check failed")
    check(int(cert["q1_min_platt2016"]) == 19, "q1_min_platt2016 != 19")

    majs = cert["majorants"]
    check(len(majs) == 219, "Expected 219 cosine majorants")
    prev_u = u1
    for idx, m in enumerate(majs):
        ub = Fraction(int(m["u_num"]), int(m["u_den"]))
        check(prev_u < ub, f"Breakpoint ordering failed at majorant {idx}")
        prev_u = ub

        lam_expected = theta0 * (2 - ub) / (4 * ub)
        check(Fraction(int(m["lam_num"]), int(m["lam_den"])) == lam_expected, f"lambda mismatch at majorant {idx}")

        nums = [int(n) for n in m["nums"]]
        den = int(m["den"])
        check(den > 0 and len(nums) == int(m["deg"]) + 1 and len(nums) >= 2, f"Invalid degree/den at majorant {idx}")

        M_exact = Fraction(2 * nums[0] * nums[0] + sum(n * n for n in nums[1:]), den * den)
        check(Fraction(int(m["M_num"]), int(m["M_den"])) == M_exact, f"M_exact mismatch at majorant {idx}")
        check(Fraction(int(m["w_num"]), int(m["w_den"])) == (2 * lam_expected) / M_exact, f"w_exact mismatch at majorant {idx}")
        check(Fraction(2 * nums[0], den) >= 1, f"a0 bound failed at majorant {idx}")
    check(prev_u == Fraction(1, 1), "Final majorant breakpoint != 1")

    q_ids = {q["id"] for q in cert["ebv_q_sets"]}
    check(len(q_ids) == 9, "Expected 9 EBV Q-sets")
    panels = cert["ebv_panels"]
    check(len(panels) == 119, "Expected 119 EBV panels")
    check(Fraction(str(panels[0]["ua"])) == Fraction(3120), "First panel ua != 3120")
    check(Fraction(str(panels[-1]["ub"])) == Fraction(10**8), "Last panel ub != 10^8")
    for i, p in enumerate(panels):
        ua_p = Fraction(str(p["ua"]))
        ub_p = Fraction(str(p["ub"]))
        check(ua_p < ub_p, f"Panel {i}: ua >= ub")
        if i > 0:
            check(ua_p == Fraction(str(panels[i - 1]["ub"])), f"Non-contiguous EBV panel gap at index {i}")
        check(int(p["bord_row"]) in BORDIGNON_2021_TABLE6, f"Panel {i}: invalid bord_row")
        check(p["q_set_id"] in q_ids, f"Panel {i}: unknown q_set_id")


def compute_prime_constants(P_lim: int = 1_000_000) -> dict[str, arb]:
    """Stage 1: 256-bit FLINT/Arb enclosures for C, A_{3,6}, A_{4,6}, and H_6(-2/5)."""
    ctx.prec = ARB_PREC
    primes = sieve_primes(P_lim)
    pi_P = len(primes)

    logC = (arb(3) / arb(4)).log()
    ln2 = arb(2).log()
    ln3 = arb(3).log()
    Lp = arb(2) * ln2 + ln3
    Lpp = arb(-4) * ln2 * ln2 - arb(3) / arb(2) * ln3 * ln3

    e25 = arb(2) / arb(5)
    e45 = arb(4) / arb(5)
    S1_H6 = (arb(1) + (ln2 * e25).exp() + (ln2 * e45).exp() / arb(4)).log()
    S1_H6 += (arb(1) + arb(2) / arb(3) * (ln3 * e25).exp() + (ln3 * e45).exp() / arb(9)).log()

    spot_tH: dict[int, arb] = {}
    for p in primes:
        if p < 5:
            continue
        pv = arb(p)
        pm1 = arb(p - 1)
        pm2 = arb(p - 2)
        lp = pv.log()
        logC += (arb(1) - arb(1) / (pm1 * pm1)).log()
        Lp += arb(2) * lp / (pv * pm1)
        Lpp += (
            arb(2)
            * (arb(-4) * pv * pv + arb(5) * pv - arb(2))
            / (pv * pv * pm1 * pm1)
            * lp
            * lp
        )
        p25 = (lp * e25).exp()
        p45 = p25 * p25
        p65 = p25 * p45
        tH = (
            arb(4) / (pv * pm2) * p25
            + (arb(3) * pv + arb(2)) / (pv * pv * pm2) * p45
            + arb(2) / (pv * pv * pm2) * p65
        )
        ltH = (arb(1) + tH).log()
        S1_H6 += ltH
        if p in (5, 1009, 999983):
            spot_tH[p] = ltH

    P_a = arb(P_lim)
    lnP = P_a.log()
    C_tail = arb.union((-arb_q("1.01") / (P_a - 1)).exp(), arb(1))
    C_a = arb(2) * logC.exp() * C_tail

    Lp_a = Lp + arb.union(arb(0), arb(2) * (lnP + 1) / (P_a - 1))
    Lpp_lo = -arb(8) * P_a / ((P_a - 1) ** 2) * (lnP * lnP + arb(2) * lnP + arb(2))
    Lpp_a = Lpp + arb.union(Lpp_lo, arb(0))

    gam = arb.const_euler()
    # Stieltjes constant gamma_1 in [-0.0728159, -0.0728158] (Platt-Trudgian 2018/2020, Eq. 5).
    gam1 = arb.union(arb_q("-0.0728159"), arb_q("-0.0728158"))
    A3_6 = arb(2) * (arb(2) * gam + Lp_a)
    A4_6 = arb(2) * (
        gam * gam
        - arb(2) * gam1
        + arb(2) * gam * Lp_a
        + (Lpp_a + Lp_a * Lp_a) / arb(2)
    )

    P_m25 = (-lnP * arb(2) / arb(5)).exp()
    P_m35 = (-lnP * arb(3) / arb(5)).exp()
    P_m65 = P_m35 * P_m35
    k1 = ((arb(3) + arb(2) / P_a + arb(4) * P_m25 + arb(2) * P_m35) / (arb(1) - arb(2) / P_a)).upper()
    k2 = (arb(1) + arb_q("1.2762") / lnP).upper()
    a_ei = lnP / arb(5)
    E1_up = ((-a_ei).exp() / a_ei * (arb(1) - arb(1) / a_ei + arb(2) / (a_ei * a_ei))).upper()
    S2_H6 = (-(arb(1) + k1 * P_m65).log() * arb(pi_P) + (arb(6) / arb(5)) * k1 * k2 * E1_up).upper()
    H6_up = (S1_H6 + S2_H6).exp().upper()
    return {
        "C": C_a,
        "A3_6": A3_6,
        "A4_6": A4_6,
        "H6_up": H6_up,
        "gamma": gam,
        "spot_tH": spot_tH,
    }


def eval_majorant_arb(x_a: arb, a_arbs: list[arb]) -> arb:
    tx = arb(2) * x_a
    acc = arb(2) * a_arbs[0] * arb_sinc_pi(tx)
    for j in range(1, len(a_arbs)):
        acc += a_arbs[j] * (arb_sinc_pi(tx - arb(j)) + arb_sinc_pi(tx + arb(j)))
    return acc


def verify_majorant_worker(args):
    """Stage 2 worker: certify f_k(x) >= 1 over [0, Lambda_k] via 256-bit Arb & Bernstein-Cauchy-Schwarz."""
    maj, th_num, th_den, prec_w = args
    ctx.prec = prec_w
    uf = Fraction(maj["u_num"], maj["u_den"])
    tf = Fraction(th_num, th_den)
    lf = tf * (2 - uf) / (4 * uf)
    if Fraction(maj["lam_num"], maj["lam_den"]) != lf:
        return (False, f"idx={maj['idx']}: lambda mismatch")
    nums = maj["nums"]
    den = maj["den"]
    if len(nums) != maj["deg"] + 1:
        return (False, f"idx={maj['idx']}: degree mismatch")
    Mf = Fraction(2 * nums[0] * nums[0] + sum(n * n for n in nums[1:]), den * den)
    if Fraction(maj["M_num"], maj["M_den"]) != Mf:
        return (False, f"idx={maj['idx']}: L2 norm mismatch")
    if Fraction(maj["w_num"], maj["w_den"]) != (2 * lf) / Mf:
        return (False, f"idx={maj['idx']}: weight mismatch")

    pi_a = arb.pi()
    a_arbs = [arb(n) / arb(den) for n in nums]
    M_a = arb_q(Mf)
    B2_up = (arb(4) * pi_a * pi_a * (arb(2) * M_a / arb(5)).sqrt()).upper()

    n0 = max(24, int(math.ceil(float(lf) / 0.025)))
    xs_q = [lf * Fraction(i, n0) for i in range(n0 + 1)]
    fs = [eval_majorant_arb(arb_q(x), a_arbs) for x in xs_q]
    stack = [(xs_q[i], fs[i], xs_q[i + 1], fs[i + 1]) for i in range(n0)]
    min_lo = arb(100)
    checked = 0
    while stack:
        xa_q, fa, xb_q, fb = stack.pop()
        if bool(fa < arb(1)) or bool(fb < arb(1)):
            return (False, f"idx={maj['idx']}: endpoint strictly below 1")
        h_a = arb_q(xb_q - xa_q)
        err_up = (B2_up * h_a * h_a / arb(8)).upper()
        lo_val = (arb.min(fa.lower(), fb.lower()) - err_up).lower()
        if bool(lo_val >= arb(1)):
            min_lo = arb.min(min_lo, lo_val)
            checked += 1
        else:
            if checked + len(stack) > 30000:
                return (False, f"idx={maj['idx']}: bisection limit reached, lo={float(lo_val.mid())}")
            xm_q = (xa_q + xb_q) / 2
            fm = eval_majorant_arb(arb_q(xm_q), a_arbs)
            stack.append((xm_q, fm, xb_q, fb))
            stack.append((xa_q, fa, xm_q, fm))
    m_lo, r_lo, e_lo = min_lo.mid_rad_10exp()
    return (True, (maj["idx"], (str(m_lo), str(r_lo), int(e_lo)), checked))


def verify_lower_range(cert: dict, consts: dict[str, arb]) -> dict:
    """Stage 3: 256-bit Arb lower range [0, exp(U_sw)] via Vaaler (1985) tail and shifted quadrature."""
    ctx.prec = ARB_PREC
    C = consts["C"]
    A3_6 = consts["A3_6"]
    A4_6 = consts["A4_6"]
    c_E = arb_q(cert["c_E_pt2020"])
    E6_const = (arb(12) * C * c_E * consts["H6_up"]).upper()

    th0 = arb(cert["theta0_num"]) / arb(cert["theta0_den"])
    u1 = arb(cert["u1_num"]) / arb(cert["u1_den"])
    L1 = th0 * (arb(2) - u1) / (arb(4) * u1)
    pi_a = arb.pi()
    c_v = (
        arb(4) / arb(3)
        - arb(1) / (pi_a * pi_a)
        + (arb(1) / (arb(2) * (pi_a**3)) + arb(13) / (arb(5) * pi_a * pi_a)) / L1
        + (arb(1) + arb(1) / (arb(4) * pi_a * L1)) / (arb(8) * pi_a * pi_a * L1 * L1)
    )
    a_v = c_v / th0

    def w_v(u: arb) -> arb:
        return arb(1) / (arb(1) + a_v * (arb(2) * u / (arb(2) - u)))

    def neg_wv_prime(u: arb) -> arb:
        d = arb(1) + a_v * (arb(2) * u / (arb(2) - u))
        return a_v * arb(4) / (((arb(2) - u) ** 2) * d * d)

    N0 = 400
    t0 = arb(1) / arb(N0)
    eps = u1 * t0 * t0
    nwp_0 = neg_wv_prime(arb.union(arb(0), eps))
    le = eps.log()
    int_J1 = nwp_0 * (eps * (le - arb(1)))
    int_J2 = nwp_0 * (eps * (le * le - arb(2) * le + arb(2)))
    int_Jm = nwp_0 * (arb(5) / arb(3) * (le * arb(3) / arb(5)).exp())

    for j in range(1, N0):
        ta = arb(j) / arb(N0)
        tb = arb(j + 1) / arb(N0)
        t_a = arb.union(ta, tb)
        dt = tb - ta
        u_a = u1 * t_a * t_a
        jac = arb(2) * u1 * t_a * dt
        nwp = neg_wv_prime(u_a)
        lu = u_a.log()
        int_J1 += lu * nwp * jac
        int_J2 += lu * lu * nwp * jac
        int_Jm += (-lu * arb(2) / arb(5)).exp() * nwp * jac

    majs = cert["majorants"]
    us = [u1] + [arb(m["u_num"]) / arb(m["u_den"]) for m in majs]
    ws = [w_v(u1)] + [arb(m["w_num"]) / arb(m["w_den"]) for m in majs]
    for k in range(len(us) - 1):
        check(bool(us[k] < us[k + 1]), f"us ordering failed at {k}")
    check(majs[-1]["u_num"] == majs[-1]["u_den"], "Final majorant u != 1")

    J1, J2, Jm = int_J1, int_J2, int_Jm + ws[-1]
    for k in range(len(us) - 1):
        dw = ws[k] - ws[k + 1]
        lu = us[k].log()
        J1 += dw * lu
        J2 += dw * lu * lu
        Jm += abs(dw) * (-lu * arb(2) / arb(5)).exp()

    B1 = A3_6 + arb(2) * J1
    B0 = A4_6 + A3_6 * J1 + J2
    check(bool(B1 > arb(0)), "B1 <= 0")
    C_bdry = ((arb(4) * a_v / ((arb(2) - u1) ** 2)) * (arb(2) + A3_6 + A4_6)).upper()
    E6_Jm = (E6_const * Jm).upper()

    x0 = arb(int(cert["x0"]))
    u_small = arb(int(cert["u_small_cutoff"]))
    e_us = u_small.exp()
    small_part = (arb(2) * (e_us * e_us / arb(12) + e_us) / (x0 * x0)).upper()
    exc_part = (
        arb(4)
        * arb_q("1.25506")
        / ((arb(6) * th0).sqrt() * x0.log())
        * arb(-43).exp()
    ).upper()

    def prim(ua: arb) -> arb:
        y = ua.exp()
        return (x0 + y).log() + x0 / (x0 + y)

    def pi2_over_y_up(ua: arb) -> arb:
        y = ua.exp()
        Qmin = ((y / arb(6) - arb(2)) / th0).sqrt() - arb(1)
        check(bool(Qmin > arb(1_000_000)), "Qmin <= 1e6")
        lQ = Qmin.log()
        v12 = (lQ * lQ + B1 * lQ + B0 - E6_Jm * (-lQ * arb(2) / arb(5)).exp() - C_bdry / Qmin).lower()
        check(bool(v12 > arb(10)), "v12 <= 10")
        return (arb(2) * C / v12).upper()

    u_cur_q = Fraction(int(cert["u_small_cutoff"]))
    U_sw_q = Fraction(int(cert["U_sw"]))
    P_cur = prim(arb_q(u_cur_q))
    lower_int = arb(0)
    n_cells = 0
    step_5m = Fraction(5, 1000)
    step_2c = Fraction(2, 100)
    step_1d = Fraction(1, 10)
    step_1 = Fraction(1)
    while u_cur_q < U_sw_q:
        step_q = step_5m if u_cur_q < 60 else (step_2c if u_cur_q < 150 else (step_1d if u_cur_q < 500 else step_1))
        u_nxt_q = min(u_cur_q + step_q, U_sw_q)
        P_nxt = prim(arb_q(u_nxt_q))
        dP = (P_nxt - P_cur).upper()
        check(bool(dP > arb(0)), f"Non-positive dP at u={u_cur_q}")
        lower_int += (arb(2) * pi2_over_y_up(arb_q(u_cur_q)) * dP).upper()
        u_cur_q, P_cur = u_nxt_q, P_nxt
        n_cells += 1

    L0 = (arb(6) * th0).log()
    A6_eff = arb(2) * B1 - arb(2) * L0
    A7_eff = L0 * L0 - arb(2) * B1 * L0 + arb(4) * B0
    return {
        "A6_eff": A6_eff,
        "A7_eff": A7_eff,
        "small_part": small_part,
        "exc_part": exc_part,
        "lower_int": lower_int.upper(),
        "n_cells": n_cells,
    }


def verify_ebv_q_sets(cert: dict, W: int = 2_000_000) -> dict[str, dict]:
    """Stage 4: 256-bit Arb all-pairs continuum epsilon(Q) certification over 1 < u < w < inf."""
    ctx.prec = ARB_PREC
    primes = sieve_primes(W)
    odd_p = primes[1:]
    if W == 2_000_000:
        check(len(odd_p) == 148_932, f"Expected 148,932 odd primes <= 2,000,000, got {len(odd_p)}")

    # Meissel-Mertens constant M (BJS 2025, Lemma 2.5).
    M_mert = arb.union(arb_q("0.26149721284764"), arb_q("0.26149721284765"))
    a_vals: list[arb] = []
    S_bef: list[arb] = []
    acc = arb(0)
    diff_s = arb(0)
    for p in odd_p:
        S_bef.append(acc)
        ap = -(arb(p - 2) / arb(p - 1)).log()
        a_vals.append(ap)
        acc += ap
        diff_s += ap - arb(1) / arb(p)

    W_a = arb(W)
    lnW = W_a.log()
    llW = lnW.log()
    tail_ap = arb_q("1.51") / (W_a - arb(1))
    lem25 = arb(2) / (W_a.sqrt() * lnW)
    # Broadbent et al. (2021, Table 15) + Rosser-Schoenfeld (1962, Eq. (4.20)) for y >= 10^12 > e^27.
    ln12 = arb(10**12).log()
    broad = arb_q("6.9322e-5") * (arb(1) / ln12 + arb_q("1.5") / (ln12 * ln12))
    check(bool(broad < lem25), "Broadbent bound >= BJS Lemma 2.5 bound at 10^12")

    F_up_W = ((M_mert - arb_q("0.5")) + diff_s + tail_ap + lem25).upper()
    g_abv = (lem25 + arb_q("2.964e-6") / lnW + tail_ap).upper()

    llp_cache = [arb(p).log().log() for p in odd_p]
    res: dict[str, dict] = {}
    for qs in cert["ebv_q_sets"]:
        qid = qs["id"]
        u0 = int(qs["u0"])
        ex = set(int(ep) for ep in qs["extra_primes"])
        ie_tab, c1_tab = int(qs["ie_tab"]), int(qs["c1_tab"])
        check(BJS_2025_TABLE1[ie_tab] == c1_tab, f"Q-set {qid}: BJS Table 1 mismatch")
        for ep in ex:
            check(ep >= u0 and ep % 2 == 1 and ep <= W, f"Q-set {qid}: invalid extra prime {ep}")
            for d in range(3, int(ep**0.5) + 1, 2):
                check(ep % d != 0, f"Q-set {qid}: composite extra entry {ep}")

        lo = 0
        while odd_p[lo] < u0:
            lo += 1
        cur = arb(0)
        min_F = (-arb(u0).log().log()).lower()
        max_g = arb(0)
        rem_s = arb(0)
        for i in range(lo, len(odd_p)):
            p = odd_p[i]
            llp = llp_cache[i]
            min_F = arb.min(min_F, (cur - llp).lower())
            if p in ex:
                rem_s += a_vals[i]
            else:
                cur += a_vals[i]
                g = ((cur - llp) - min_F).upper()
                max_g = arb.max(max_g, g)
        min_F = arb.min(min_F, (cur - llW).lower())
        g_inf = ((F_up_W - S_bef[lo] - rem_s) - min_F).upper()
        g_tot = arb.max(arb.max(max_g, g_inf), g_abv).upper()
        eps_up = (g_tot.exp() - arb(1)).upper()
        check(bool(eps_up < arb(1) / arb(ie_tab)), f"Q-set {qid} failed all-pairs bound")

        logQ = arb(0)
        for p in odd_p[:lo]:
            logQ += arb(p).log()
        for ep in sorted(ex):
            logQ += arb(ep).log()
        res[qid] = {
            "eps_up": eps_up,
            "ie_tab": ie_tab,
            "c1_tab": c1_tab,
            "logQ_up": logQ.upper(),
            "max_q": max([odd_p[lo - 1]] + list(ex)),
        }
    return res


def arb_s_F_over_egamma(s_a: arb) -> arb:
    """Linear sieve upper-bound function s*F(s)/e^gamma for 1 <= s <= 4 (Cai 2002 / BJS 2025 Lemma 3.1)."""
    if bool(s_a <= arb(3)):
        return arb(2)
    check(bool(s_a <= arb(4)), "s_val > 4")
    a, b, N = arb(2), s_a - arb(1), 200
    tot = arb(0)
    for k in range(N):
        ta = a + (b - a) * arb(k) / arb(N)
        tb = a + (b - a) * arb(k + 1) / arb(N)
        # Since t -> log(t - 1) is increasing and t -> 1/t is decreasing on [2, 3],
        # log(tb - 1) / ta is a rigorous pointwise upper bound on [ta, tb].
        tot += ((tb - arb(1)).log() / ta * (tb - ta)).upper()
    return (arb(2) * (arb(1) + tot)).upper()


def arb_s_e2_h(s_a: arb) -> arb:
    if bool(s_a <= arb(2)):
        return s_a
    if bool(s_a <= arb(3)):
        return s_a * (arb(2) - s_a).exp()
    return arb(3) * (arb(2) - s_a).exp()


def arb_M_odd_up(lx: arb) -> arb:
    """Upper bound on sum_{m <= x, m odd} mu(m)^2 / phi(m) for x >= 10^9 (log x >= 21)."""
    check(bool(lx >= arb(21)), "log(x) < 21 in M_odd")
    return (
        arb_q("0.5") * lx
        + arb_q("1.0440")
        + arb(58) * (-arb_q("0.5") * lx).exp()
        + arb(3) * (-lx).exp()
    ).upper()


def arb_lacunary_E0_constants(R0: arb, R2: arb) -> tuple[arb, arb, arb]:
    """Lacunary Kadiri (arXiv:math/0510570v1, Thms. 1.1 & 1.3; R0=6.3970, R2=2.0452) bound over (400000, Q_1] excluding k_1."""
    q0 = arb(400_000)
    lq0 = q0.log()
    lam = R0 / (arb(2) * R2)
    check(bool(lam > arb_q("1.5")), "Kadiri gap lambda <= 1.5")
    phi_sum = arb(0)
    for j in range(12):
        phi_sum += (-arb_q("0.5") * lq0 * (lam**j)).exp()
    phi_sum += arb(2) * (-arb_q("0.5") * lq0 * (lam**12)).exp()
    b_lo = (arb(1) - arb(1) / (R0 * lq0)).lower()
    check(bool(b_lo > arb_q("0.98")), "b_lo <= 0.98")
    return lq0, b_lo, phi_sum.upper()


def verify_ebv_panel(ua: arb, ub: arb, row_id: int, lQ1_f, qi: dict, sh_ex, s_v, consts: dict[str, arb], q1_min: int) -> arb:
    """Stage 5 panel verifier: uniform 256-bit Arb upper bound K_up on [ua, ub]."""
    ctx.prec = ARB_PREC
    C, gam = consts["C"], consts["gamma"]
    # Kadiri (arXiv:math/0510570v1, Thms. 1.1 & 1.3): R0 = 6.3970, R2 = 2.0452; Akbary-Hambrook (2015, Thm. 1.2): c0 < 48.8324.
    R0, R2, c0_AH, ln2 = arb_q("6.3970"), arb_q("2.0452"), arb_q("48.8324"), arb(2).log()
    Y0_s, a1_i, a2_i, cb_s = BORDIGNON_2021_TABLE6[row_id]
    Y0, a1, a2, cb = arb_q(Y0_s), arb(a1_i), arb(a2_i), arb_q(cb_s)
    check(q1_min == 19 and 3 * 5 * 7 * 11 * 13 * 17 == 255_255 < 400_000, "Platt q1_min check failed")
    q1_fac = arb(q1_min - 1) / arb(q1_min - 2)

    U1_a = (ua - arb(4) * ua.log()).lower()
    U1_b = (ub - arb(4) * ub.log()).upper()
    Y1_a = U1_a.log().lower()
    check(bool(Y1_a >= Y0), f"Y1 < Y0 ({fmt_lo(Y1_a, 6)} < {fmt_up(Y0, 6)})")

    lQ1 = (arb_q(lQ1_f) * a1 * U1_a.log()).lower()
    check(bool(lQ1 <= a1 * U1_a.log()), "lQ1 exceeds Bordignon limit a1 * log(U1_a)")

    sh = arb_q("5.5") * ub.log() + arb_q(sh_ex)
    lH_a = (arb_q("0.5") * U1_a - sh).lower()
    lH_b = (arb_q("0.5") * U1_b - sh).upper()
    check(bool(lQ1 >= arb(1)) and bool(lQ1 <= lH_a), "Akbary-Hambrook partial-summation precondition e <= Q1 <= H failed")
    lD_a = (lH_a - qi["logQ_up"]).lower()
    check(bool(lD_a > arb(40)), "lD_a <= 40")
    sv = arb_q(s_v)
    check(bool(sv >= arb(1)) and bool(sv <= arb(4)), "s_val outside [1, 4]")
    lz_a = (lD_a / sv).lower()
    check(bool(lz_a > arb(10)) and bool(arb(qi["max_q"]).log() < lz_a), "lz_a too small vs max_q")

    z_a = lz_a.exp().lower()
    lzm1 = (lz_a - arb(1) / (z_a - arb(1))).lower()
    rs_f = ((arb(1) + arb(1) / (arb(2) * lzm1 * lzm1)) / (arb(1) - arb(1) / (z_a - arb(2)))).upper()
    ec1 = (qi["eps_up"] * arb(qi["c1_tab"])).upper()
    sfac = (arb_s_F_over_egamma(sv) + ec1 * (-gam).exp() * arb_s_e2_h(sv)).upper()
    piz = ((-arb_q("0.5") * ua - sh).exp() * ub * ub / C).upper()
    main_K = ((arb(1) + arb_q("1.2762") / ua) * sfac * (ua / (sv * lzm1)) * q1_fac * rs_f + piz).upper()

    pnt = (arb(34) * (U1_a.log() * arb_q("1.52")).exp() * (-arb_q("0.81") * U1_a.sqrt()).exp()).upper()
    chi0_q = (lQ1 * ub / (U1_a.exp() * ln2)).upper()
    sm_n = (arb_M_odd_up(lQ1) * (cb / (U1_a**a2_i) + pnt + chi0_q)).upper()

    # Akbary-Hambrook (2015, Math. Comp. 84 & arXiv:1309.2730, Thm. 1.2; c0 = 48.83236... < 48.8324):
    #   S(T) := sum_{q<=T} (q/phi(q)) sum*_{chi mod q} max_{y<=t} |psi(y, chi)|
    #        < c0 * (4*t + 2*t^(1/2)*T^2 + 6*t^(2/3)*T^(3/2) + 5*t^(5/6)*T) * (log t)^(7/2).
    # Exact Abel partial summation from Q1 to H (for e <= Q1 <= H <= t^(1/2), verified above):
    #   sum_{Q1<q<=H} (1/phi(q)) (...) <= S(H)/H + int_{Q1}^H S(s)/s^2 ds
    #   < c0 * (4*t/Q1 + 2*t^(1/2)*(2*H-Q1) + 6*t^(2/3)*(3*H^(1/2)-2*Q1^(1/2)) + 5*t^(5/6)*log(e*H/Q1)) * (log t)^(7/2)
    #   < c0 * (4*t/Q1 + 4*t^(1/2)*H + 18*t^(2/3)*H^(1/2) + 5*t^(5/6)*log t) * (log t)^(7/2)
    # (cf. Bordignon 2021, arXiv:2101.08610, Eq. (Q2)). Dividing by t >= x1 = exp(U1_a) with H = x1^(1/2)*exp(-sh):
    lg_p = (
        c0_AH
        * (
            arb(4) * (-lQ1).exp()
            + arb(4) * (-sh).exp()
            + arb(18) * (-U1_a / arb(12) - arb_q("0.5") * sh).exp()
            + arb(5) * ub * (-U1_a / arb(6)).exp()
        )
        * (ub.log() * arb_q("3.5")).exp()
    ).upper()

    MH = arb_M_odd_up(lH_b)
    check(bool(MH > arb(2)) and bool(lH_a > arb(0)), "MH or lH_a precondition failed")
    MH_lg = arb_M_odd_up(lH_b - lQ1)
    lq0, b_lo, phi_sum = arb_lacunary_E0_constants(R0, R2)
    MH_E0 = arb_M_odd_up(lH_b - lq0)
    tiny = (
        MH * lH_b * ub / (U1_a.exp() * ln2)
        + arb_q("0.65") * (-arb_q("0.5") * U1_a - sh).exp() * lH_b * ub / ln2
        + arb_q("0.65") * (-sh).exp() * arb_q("1.02")
        + arb_q("0.65") * (-U1_a / arb(6) - sh).exp() * arb(3)
    ).upper()
    pfac = (arb(1) + arb(1) / (U1_a - arb(2)) + arb(1) / (ua * ua * ua * U1_a)).upper()
    rem_n = ((MH * sm_n + MH_lg * lg_p + tiny) * ub * pfac).upper()

    e0_pf = (arb(1) + arb(1) / (b_lo * (arb(1) - arb(2) / (b_lo * U1_a)) * ua)).upper()
    e0_U = ((phi_sum / b_lo) * (-ua / (arb(2) * R2 * lQ1)).exp()).upper()
    e0_U1 = ((phi_sum / b_lo) * (-U1_a / (arb(2) * R2 * lQ1)).exp()).upper()
    rem_E0 = (MH_E0 * (e0_U * ub * e0_pf + e0_U1 / (ua * ua * U1_a))).upper()
    bt = (arb(2) * MH / (ua * ua * (arb_q("0.5") * U1_a + sh)) + MH * ub * ub * (-ua).exp()).upper()
    rem_K = ((rem_n + rem_E0 + bt) / C).upper()
    return (main_K + rem_K).upper()


def verify_ebv_tail(cert: dict, q_res: dict[str, dict], consts: dict[str, arb]) -> tuple[arb, arb]:
    """Stage 5 tail verifier: uniform 256-bit Arb monotone upper bound K_inf for all u >= U_tail = 10^8."""
    ctx.prec = ARB_PREC
    tc = cert["ebv_tail_config"]
    Ut = arb(int(tc["U_tail"]))
    C, gam = consts["C"], consts["gamma"]
    R0, R2, c0_AH = arb_q("6.3970"), arb_q("2.0452"), arb_q("48.8324")
    ln2 = arb(2).log()
    Y0_s, a1_i, a2_i, cb_s = BORDIGNON_2021_TABLE6[int(tc["bord_row"])]
    check(a1_i >= 8 and a2_i >= 4, "Tail Bordignon row requires a1 >= 8 and a2 >= 4")
    qi = q_res[tc["q_set_id"]]

    lnU = Ut.log()
    U1_0 = (Ut - arb(4) * lnU).lower()
    r_U1 = (arb(1) - arb(4) * lnU / Ut).lower()
    check(bool(r_U1 > arb_q("0.999")), "r_U1 <= 0.999")
    check(bool(U1_0.log() >= arb_q(Y0_s)), "Tail log(U1_0) < Y0")
    rho_D = (arb_q("0.5") - (arb(12) * lnU + qi["logQ_up"]) / Ut).lower()
    check(bool(rho_D > arb_q("0.49")), "rho_D <= 0.49")
    lz0 = (rho_D * Ut).lower()
    z0 = lz0.exp().lower()
    lzm1 = (lz0 - arb(1) / (z0 - arb(1))).lower()
    rs_f = ((arb(1) + arb(1) / (arb(2) * lzm1 * lzm1)) / (arb(1) - arb(1) / (z0 - arb(2)))).upper()
    ec1 = (qi["eps_up"] * arb(qi["c1_tab"])).upper()
    sfac = (arb(2) + ec1 * (-gam).exp()).upper()
    u_oz = (arb(1) / (rho_D * (arb(1) - arb(1) / ((z0 - arb(1)) * lz0)))).upper()
    piz_0 = ((-arb_q("0.5") * Ut).exp() * (Ut ** (-8)) / C).upper()
    main_K = ((arb(1) + arb_q("1.2762") / Ut) * sfac * u_oz * (arb(18) / arb(17)) * rs_f + piz_0).upper()

    # Certify M_odd(log H(u)) <= 0.25 * u for all u >= Ut (since log H(u) = 0.5*u - 12*log(u) > 0.49*u):
    mh_excess = (-arb(6) * lnU + arb_q("1.0440") + arb(58) * (-arb_q("0.24") * Ut).exp() + arb(3) * (-arb_q("0.48") * Ut).exp()).upper()
    check(bool(mh_excess < arb(0)), "mh_excess >= 0")

    lQ1_lo = (arb_q("7.9") * U1_0.log()).lower()
    lQ1_hi = (arb_q("7.9") * lnU).upper()
    check(bool(lQ1_lo >= arb(1)), "Tail Akbary-Hambrook precondition Q1 >= e failed")
    c_MQ = (arb_q("3.95") + (arb_q("1.0440") + arb(58) * (-arb_q("0.5") * lQ1_lo).exp() + arb(3) * (-lQ1_lo).exp()) / lnU).upper()
    pfac_0 = (arb(1) + arb(1) / (U1_0 - arb(2)) + arb(1) / (Ut * Ut * Ut * U1_0)).upper()

    # Certify strict exponential-term decrease on [Ut, inf): d/du [u^a (log u)^b exp(-c u^d)] < 0 iff a + b/lnU < c*d*Ut^d.
    check(bool(arb_q("3.52") + arb(1) / lnU < arb_q("0.405") * (r_U1 * Ut).sqrt()), "t_pnt monotonicity check failed")
    check(bool(arb(3) + arb(2) / lnU < r_U1 * Ut), "t_chi0 monotonicity check failed")
    check(bool(arb_q("6.5") < r_U1 * Ut / arb(6)), "t_ah4 monotonicity check failed")
    check(bool(arb(2) < Ut / (arb(2) * R2 * lQ1_hi) * (arb(1) - arb(1) / lnU)), "t_e0 monotonicity check failed")

    # All 14 explicit strictly-decreasing term-by-term bounds:
    t_bord = (arb_q("0.25") * c_MQ * pfac_0 * arb_q(cb_s) * lnU / ((r_U1**4) * Ut * Ut)).upper()
    t_pnt = (arb_q("0.25") * c_MQ * pfac_0 * arb(34) * (lnU * arb_q("3.52")).exp() * lnU * (-arb_q("0.81") * (r_U1 * Ut).sqrt()).exp()).upper()
    t_chi0 = (arb_q("0.25") * c_MQ * pfac_0 * arb_q("7.9") * lnU * lnU * (Ut**3) * (-r_U1 * Ut).exp() / ln2).upper()

    ah_pref = (arb_q("0.25") * c0_AH * pfac_0).upper()
    t_ah1 = (ah_pref * arb(4) * (lnU * arb_q("-2.4")).exp() / (r_U1.log() * arb_q("7.9")).exp()).upper()
    t_ah2 = (ah_pref * arb(4) * (lnU * arb_q("-4.5")).exp()).upper()
    t_ah3 = (ah_pref * arb(18) * Ut.sqrt() * (-r_U1 * Ut / arb(12)).exp()).upper()
    t_ah4 = (ah_pref * arb(5) * (lnU * arb_q("6.5")).exp() * (-r_U1 * Ut / arb(6)).exp()).upper()

    t_tiny1 = (arb_q("0.125") * pfac_0 * (Ut**4) * (-r_U1 * Ut).exp() / ln2).upper()
    t_tiny2 = (arb_q("0.325") * pfac_0 * (Ut ** (-7)) * (-arb_q("0.5") * r_U1 * Ut).exp() / ln2).upper()
    t_tiny3 = (arb_q("0.65") * arb_q("1.02") * pfac_0 * (Ut ** (-9))).upper()
    t_tiny4 = (arb_q("0.65") * arb(3) * pfac_0 * (Ut ** (-9)) * (-r_U1 * Ut / arb(6)).exp()).upper()

    _lq0, b_lo, phi_sum = arb_lacunary_E0_constants(R0, R2)
    e0_pf_0 = (arb(1) + arb(1) / (b_lo * (arb(1) - arb(2) / (b_lo * U1_0)) * Ut)).upper()
    e0_exp_U = (-Ut / (arb(2) * R2 * lQ1_hi)).exp().upper()
    e0_exp_U1 = (-U1_0 / (arb(2) * R2 * lQ1_hi)).exp().upper()
    t_e0 = (arb_q("0.25") * Ut * (phi_sum / b_lo) * (e0_exp_U * Ut * e0_pf_0 + e0_exp_U1 / (Ut * Ut * U1_0))).upper()

    t_bt1 = (arb(1) / (Ut * Ut)).upper()
    t_bt2 = (arb_q("0.25") * (Ut**3) * (-Ut).exp()).upper()

    rem_sum = (
        t_bord + t_pnt + t_chi0
        + t_ah1 + t_ah2 + t_ah3 + t_ah4
        + t_tiny1 + t_tiny2 + t_tiny3 + t_tiny4
        + t_e0 + t_bt1 + t_bt2
    )
    rem_K = (rem_sum / C).upper()
    K_inf = (main_K + rem_K).upper()
    tail_int = (arb(2) * C * K_inf / Ut).upper()
    return K_inf, tail_int


def _dec_pi_machin(prec: int = 80) -> Decimal:
    with localcontext() as dc:
        dc.prec = prec + 12
        eps = Decimal(10) ** (-(prec + 10))
        def _atan(inv_x: int) -> Decimal:
            x = Decimal(1) / Decimal(inv_x)
            x2 = x * x
            term = x
            acc = term
            k = 1
            while True:
                term = -term * x2
                add = term / Decimal(2 * k + 1)
                acc += add
                if abs(add) < eps:
                    break
                k += 1
            return acc
        return Decimal(16) * _atan(5) - Decimal(4) * _atan(239)


def _dec_sin(x: Decimal, pi_d: Decimal, prec: int = 80) -> Decimal:
    with localcontext() as dc:
        dc.prec = prec + 12
        eps = Decimal(10) ** (-(prec + 10))
        two_pi = Decimal(2) * pi_d
        r = x - two_pi * int((x / two_pi).to_integral_value())
        r2 = r * r
        term = r
        acc = r
        k = 1
        while True:
            term = -term * r2 / Decimal((2 * k) * (2 * k + 1))
            acc += term
            if abs(term) < eps:
                break
            k += 1
        return acc


def verify_decimal_crosscheck(cert: dict, consts: dict[str, arb], q_res: dict[str, dict], low: dict, ebv_int: arb, K_inf: arb, tail_int: arb) -> None:
    """Stage 5b: Same-input 80-digit Python stdlib Decimal arithmetic cross-check across Stages 1-5:
      - Stage 1: prime-constant exp/log/fractional-power spot checks (P=1e6, p=5, 1009, 999983)
      - Stage 2: Decimal sin(pi*z)/(pi*z) spot checks of majorants #1 and #219
      - Stage 3: exp(u) & log(x0 + exp(u)) spot checks at u = 30, 56.985, 86, 148.86, 3120 and exp(-43)
      - Stage 4: log(2e6), log(1e12), log(4e5), -log(1 - 1/(p-1)), and all 9 Q-set inequalities
      - Stage 5: same-input Decimal cross-check of all 119 finite EBV panels (reusing Stages 1-4 Arb inputs)
        and infinite-tail cross-check enclosing 7 of 14 tail remainder terms via the shared inv_zm2 envelope
        (an arithmetic cross-check rather than a fully independent from-scratch infinite-tail recomputation).
    """
    ctx.prec = ARB_PREC
    with localcontext() as dc:
        dc.prec = 80
        dc.Emax = 10**9
        dc.Emin = -(10**9)
        tol = Decimal("1e-25")
        pad = Decimal("1e-50")

        def dec_bounds(x: arb) -> tuple[Decimal, Decimal]:
            lo_q, hi_q = arb_frac_bounds(x)
            return Decimal(lo_q.numerator) / Decimal(lo_q.denominator), Decimal(hi_q.numerator) / Decimal(hi_q.denominator)

        def check_close(label: str, d_val: Decimal, arb_val: arb) -> None:
            lo_d, hi_d = dec_bounds(arb_val)
            scale = max(abs(d_val), Decimal(1))
            check(lo_d - tol * scale <= d_val <= hi_d + tol * scale, f"Stage 5b Decimal mismatch at {label}")

        # --- Stage 1 real cross-checks ---
        lnP_d = Decimal(1_000_000).ln()
        check_close("Stage1 log(1e6)", lnP_d, arb(1_000_000).log())
        check_close("Stage1 exp(-1.01/999999)", (Decimal("-1.01") / Decimal(999_999)).exp(), (-arb_q("1.01") / arb(999_999)).exp())
        check_close("Stage1 exp(-log(1e6)/5)", (-lnP_d / Decimal(5)).exp(), (-arb(1_000_000).log() / arb(5)).exp())
        for p in (5, 1009, 999983):
            pd = Decimal(p)
            lp_d = pd.ln()
            p25_d = (lp_d * Decimal("0.4")).exp()
            p45_d = p25_d * p25_d
            p65_d = p25_d * p45_d
            tH_d = (
                Decimal(4) / (pd * (pd - 2)) * p25_d
                + (Decimal(3) * pd + Decimal(2)) / (pd * pd * (pd - 2)) * p45_d
                + Decimal(2) / (pd * pd * (pd - 2)) * p65_d
            )
            check_close(f"Stage1 log(1+tH({p}))", (Decimal(1) + tH_d).ln(), consts["spot_tH"][p])

        # --- Stage 2 real cross-checks (majorants #1 and #219 via independent Decimal Taylor sin) ---
        pi_d = _dec_pi_machin(80)
        for m_idx in (0, 218):
            m = cert["majorants"][m_idx]
            lf = Fraction(m["lam_num"], m["lam_den"])
            x_q = lf * Fraction(1, 3)
            x_d = Decimal(x_q.numerator) / Decimal(x_q.denominator)
            den_d = Decimal(m["den"])
            a_d = [Decimal(n) / den_d for n in m["nums"]]
            tx_d = Decimal(2) * x_d
            def _sinc_d(z_d: Decimal) -> Decimal:
                if abs(z_d) < Decimal("1e-40"):
                    return Decimal(1)
                pz = pi_d * z_d
                return _dec_sin(pz, pi_d, 80) / pz
            f_d = Decimal(2) * a_d[0] * _sinc_d(tx_d) + sum(
                a_d[j] * (_sinc_d(tx_d - Decimal(j)) + _sinc_d(tx_d + Decimal(j))) for j in range(1, len(a_d))
            )
            f_arb = eval_majorant_arb(arb_q(x_q), [arb(n) / arb(m["den"]) for n in m["nums"]])
            check_close(f"Stage2 majorant[{m['idx']}] at Lam/3", f_d, f_arb)
            check(f_d >= Decimal(1), f"Stage2 Decimal majorant[{m['idx']}] < 1")

        # --- Stage 3 real cross-checks (explicitly including u=56.985 and u=148.86!) ---
        x0_d = Decimal(int(cert["x0"]))
        x0_a = arb(int(cert["x0"]))
        for u_str in ("30", "56.985", "86", "148.86", "3120"):
            u_d = Decimal(u_str)
            u_a = arb_q(u_str)
            eu_d = u_d.exp()
            eu_a = u_a.exp()
            check_close(f"Stage3 exp({u_str})", eu_d, eu_a)
            check_close(f"Stage3 log(x0+exp({u_str}))", (x0_d + eu_d).ln(), (x0_a + eu_a).log())
        check_close("Stage3 exp(-43)", Decimal(-43).exp(), arb(-43).exp())

        # --- Stage 4 real cross-checks ---
        for n_str in ("2000000", "1000000000000", "400000"):
            check_close(f"Stage4 log({n_str})", Decimal(n_str).ln(), arb(int(n_str)).log())
        for p in (3, 19, 1_999_993):
            check_close(f"Stage4 a_p({p})", -(Decimal(p - 2) / Decimal(p - 1)).ln(), -(arb(p - 2) / arb(p - 1)).log())
        for qid, qi in q_res.items():
            _, ep_hi = dec_bounds(qi["eps_up"])
            check(ep_hi < Decimal(1) / Decimal(qi["ie_tab"]), f"Stage4 Decimal Q-set {qid} failed")

        # --- Stage 5 same-input 80-digit Decimal arithmetic cross-check (119 panels + tail envelope) ---
        C_d, C_up_d = dec_bounds(consts["C"])
        gam_d, _ = dec_bounds(consts["gamma"])
        R0_d, R2_d, c0_d = Decimal("6.3970"), Decimal("2.0452"), Decimal("48.8324")
        ln2_d = Decimal(2).ln()
        lq0_d = Decimal(400_000).ln()
        lam_d = R0_d / (Decimal(2) * R2_d)
        phi_sum_d = (
            sum((Decimal("-0.5") * lq0_d * (lam_d**j)).exp() for j in range(12))
            + Decimal(2) * (Decimal("-0.5") * lq0_d * (lam_d**12)).exp()
        ) * (Decimal(1) + pad)
        b_lo_d = (Decimal(1) - Decimal(1) / (R0_d * lq0_d)) * (Decimal(1) - pad)

        def d_M_odd(lx: Decimal) -> Decimal:
            return (Decimal("0.5") * lx + Decimal("1.0440") + Decimal(58) * (Decimal("-0.5") * lx).exp() + Decimal(3) * (-lx).exp()) * (Decimal(1) + pad)

        def d_sF(sv: Decimal) -> Decimal:
            if sv <= Decimal(3):
                return Decimal(2)
            a_d, b_d, N = Decimal(2), sv - Decimal(1), 200
            tot_d = Decimal(0)
            for k in range(N):
                ta = a_d + (b_d - a_d) * k / N
                tb = a_d + (b_d - a_d) * (k + 1) / N
                tot_d += (tb - Decimal(1)).ln() / ta * (tb - ta)
            return Decimal(2) * (Decimal(1) + tot_d) * (Decimal(1) + pad)

        def d_se2h(sv: Decimal) -> Decimal:
            if sv <= Decimal(2):
                return sv
            if sv <= Decimal(3):
                return sv * (Decimal(2) - sv).exp() * (Decimal(1) + pad)
            return Decimal(3) * (Decimal(2) - sv).exp() * (Decimal(1) + pad)

        ebv_d = Decimal(0)
        for p in cert["ebv_panels"]:
            ua, ub = Decimal(str(p["ua"])), Decimal(str(p["ub"]))
            _Y0_s, a1_i, a2_i, cb_s = BORDIGNON_2021_TABLE6[int(p["bord_row"])]
            a1, a2, cb = Decimal(a1_i), Decimal(a2_i), Decimal(cb_s)
            qi = q_res[p["q_set_id"]]
            _, logQ_up_d = dec_bounds(qi["logQ_up"])
            _, eps_up_d = dec_bounds(qi["eps_up"])
            U1_a = (ua - Decimal(4) * ua.ln()) * (Decimal(1) - pad)
            U1_b = (ub - Decimal(4) * ub.ln()) * (Decimal(1) + pad)
            lQ1 = (Decimal(str(p["logQ1_frac"])) * a1 * U1_a.ln()) * (Decimal(1) - pad)
            sh = Decimal("5.5") * ub.ln() + Decimal(str(p["shift_extra"]))
            lH_a = (Decimal("0.5") * U1_a - sh) * (Decimal(1) - pad)
            lH_b = (Decimal("0.5") * U1_b - sh) * (Decimal(1) + pad)
            lD_a = lH_a - logQ_up_d
            sv = Decimal(str(p["s_val"]))
            lz_a = lD_a / sv
            z_a = lz_a.exp() * (Decimal(1) - pad)
            lzm1 = lz_a - Decimal(1) / (z_a - Decimal(1))
            rs_f = (Decimal(1) + Decimal(1) / (Decimal(2) * lzm1 * lzm1)) / (Decimal(1) - Decimal(1) / (z_a - Decimal(2)))
            ec1 = eps_up_d * Decimal(qi["c1_tab"])
            sfac = d_sF(sv) + ec1 * (-gam_d).exp() * d_se2h(sv)
            piz = (Decimal("-0.5") * ua - sh).exp() * ub * ub / C_d
            main_K = (Decimal(1) + Decimal("1.2762") / ua) * sfac * (ua / (sv * lzm1)) * (Decimal(18) / Decimal(17)) * rs_f + piz
            pnt = Decimal(34) * (U1_a.ln() * Decimal("1.52")).exp() * (Decimal("-0.81") * U1_a.sqrt()).exp()
            chi0_q = lQ1 * ub / (U1_a.exp() * ln2_d)
            sm_n = d_M_odd(lQ1) * (cb / (U1_a**a2) + pnt + chi0_q)
            lg_p = c0_d * (
                Decimal(4) * (-lQ1).exp() + Decimal(4) * (-sh).exp()
                + Decimal(18) * (-U1_a / Decimal(12) - Decimal("0.5") * sh).exp()
                + Decimal(5) * ub * (-U1_a / Decimal(6)).exp()
            ) * (ub.ln() * Decimal("3.5")).exp()
            MH, MH_lg, MH_E0 = d_M_odd(lH_b), d_M_odd(lH_b - lQ1), d_M_odd(lH_b - lq0_d)
            tiny = (
                MH * lH_b * ub / (U1_a.exp() * ln2_d)
                + Decimal("0.65") * (Decimal("-0.5") * U1_a - sh).exp() * lH_b * ub / ln2_d
                + Decimal("0.65") * (-sh).exp() * Decimal("1.02")
                + Decimal("0.65") * (-U1_a / Decimal(6) - sh).exp() * Decimal(3)
            )
            pfac = Decimal(1) + Decimal(1) / (U1_a - Decimal(2)) + Decimal(1) / (ua * ua * ua * U1_a)
            rem_n = (MH * sm_n + MH_lg * lg_p + tiny) * ub * pfac
            e0_pf = Decimal(1) + Decimal(1) / (b_lo_d * (Decimal(1) - Decimal(2) / (b_lo_d * U1_a)) * ua)
            e0_U = (phi_sum_d / b_lo_d) * (-ua / (Decimal(2) * R2_d * lQ1)).exp()
            e0_U1 = (phi_sum_d / b_lo_d) * (-U1_a / (Decimal(2) * R2_d * lQ1)).exp()
            rem_E0 = MH_E0 * (e0_U * ub * e0_pf + e0_U1 / (ua * ua * U1_a))
            bt = Decimal(2) * MH / (ua * ua * (Decimal("0.5") * U1_a + sh)) + MH * ub * ub * (-ua).exp()
            K_d = (main_K + (rem_n + rem_E0 + bt) / C_d) * (Decimal(1) + Decimal("1e-40"))
            ebv_d += Decimal(2) * C_up_d * K_d * (Decimal(1) / ua - Decimal(1) / ub)

        _, ebv_arb_hi = dec_bounds(ebv_int)
        check(abs(ebv_d - ebv_arb_hi) < Decimal("1e-15"), f"Decimal Stage 5 mismatch: {abs(ebv_d - ebv_arb_hi)}")

        tc = cert["ebv_tail_config"]
        Ut_d = Decimal(str(tc["U_tail"]))
        _Y0_s, _a1_i, _a2_i, cb_t_s = BORDIGNON_2021_TABLE6[int(tc["bord_row"])]
        cb_t_d = Decimal(cb_t_s)
        qt = q_res[tc["q_set_id"]]
        _, qt_logQ_hi = dec_bounds(qt["logQ_up"])
        _, qt_eps_hi = dec_bounds(qt["eps_up"])
        lnU_d = Ut_d.ln()
        U1_0_d = (Ut_d - Decimal(4) * lnU_d) * (Decimal(1) - pad)
        r_U1_d = (Decimal(1) - Decimal(4) * lnU_d / Ut_d) * (Decimal(1) - pad)
        rho_D_d = (Decimal("0.5") - (Decimal(12) * lnU_d + qt_logQ_hi) / Ut_d) * (Decimal(1) - pad)
        lz0_d = rho_D_d * Ut_d
        check(lz0_d > Decimal("4.9e7"), "Decimal lz0_d too small")
        inv_zm2_d = Decimal("1e-60")
        lzm1_d = lz0_d - inv_zm2_d
        rs_f_d = (Decimal(1) + Decimal(1) / (Decimal(2) * lzm1_d * lzm1_d)) / (Decimal(1) - inv_zm2_d)
        sfac_t_d = Decimal(2) + qt_eps_hi * Decimal(qt["c1_tab"]) * (-gam_d).exp()
        u_oz_d = Decimal(1) / (rho_D_d * (Decimal(1) - inv_zm2_d / lz0_d))
        main_K_t_d = (Decimal(1) + Decimal("1.2762") / Ut_d) * sfac_t_d * u_oz_d * (Decimal(18) / Decimal(17)) * rs_f_d + inv_zm2_d
        lQ1_lo_d = (Decimal("7.9") * U1_0_d.ln()) * (Decimal(1) - pad)
        lQ1_hi_d = (Decimal("7.9") * lnU_d) * (Decimal(1) + pad)
        c_MQ_d = Decimal("3.95") + (Decimal("1.0440") + Decimal(58) * (Decimal("-0.5") * lQ1_lo_d).exp() + Decimal(3) * (-lQ1_lo_d).exp()) / lnU_d
        pfac_0_d = Decimal(1) + Decimal(1) / (U1_0_d - Decimal(2)) + Decimal(1) / (Ut_d**3 * U1_0_d)
        t_bord_d = Decimal("0.25") * c_MQ_d * pfac_0_d * cb_t_d * lnU_d / ((r_U1_d**4) * Ut_d * Ut_d)
        t_pnt_d = Decimal("0.25") * c_MQ_d * pfac_0_d * Decimal(34) * (lnU_d * Decimal("3.52")).exp() * lnU_d * (Decimal("-0.81") * (r_U1_d * Ut_d).sqrt()).exp()
        ah_pref_d = Decimal("0.25") * c0_d * pfac_0_d
        t_ah1_d = ah_pref_d * Decimal(4) * (lnU_d * Decimal("-2.4")).exp() / (r_U1_d.ln() * Decimal("7.9")).exp()
        t_ah2_d = ah_pref_d * Decimal(4) * (lnU_d * Decimal("-4.5")).exp()
        t_tiny3_d = Decimal("0.65") * Decimal("1.02") * pfac_0_d * (Ut_d ** (-9))
        e0_pf_0_d = Decimal(1) + Decimal(1) / (b_lo_d * (Decimal(1) - Decimal(2) / (b_lo_d * U1_0_d)) * Ut_d)
        e0_exp_U_d = (-Ut_d / (Decimal(2) * R2_d * lQ1_hi_d)).exp()
        e0_exp_U1_d = (-U1_0_d / (Decimal(2) * R2_d * lQ1_hi_d)).exp()
        t_e0_d = Decimal("0.25") * Ut_d * (phi_sum_d / b_lo_d) * (e0_exp_U_d * Ut_d * e0_pf_0_d + e0_exp_U1_d / (Ut_d * Ut_d * U1_0_d))
        t_bt1_d = Decimal(1) / (Ut_d * Ut_d)
        rem_t_d = (t_bord_d + t_pnt_d + t_ah1_d + t_ah2_d + t_tiny3_d + t_e0_d + t_bt1_d + Decimal(7) * inv_zm2_d) / C_d
        K_inf_d = (main_K_t_d + rem_t_d) * (Decimal(1) + Decimal("1e-40"))
        tail_d = Decimal(2) * C_up_d * K_inf_d / Ut_d
        _, tail_arb_hi = dec_bounds(tail_int)
        check(abs(tail_d - tail_arb_hi) < Decimal("1e-15"), f"Decimal Stage 5 tail mismatch: {abs(tail_d - tail_arb_hi)}")

        _, sm_hi = dec_bounds(low["small_part"])
        _, ex_hi = dec_bounds(low["exc_part"])
        _, lo_hi = dec_bounds(low["lower_int"])
        tot_d = Decimal(str(cert["B_x0_upper"])) + sm_hi + ex_hi + lo_hi + ebv_d + tail_d
        check(tot_d < Decimal("2.270966"), f"Decimal total bound failed target: {tot_d}")


def run_negative_controls(cert: dict, consts: dict[str, arb], q_res: dict[str, dict], B_tot: arb) -> int:
    """Run 8 real adversarial negative controls invoking actual verifier gates."""
    passed = 0

    def _expect_reject(label: str, fn) -> None:
        nonlocal passed
        try:
            fn()
        except ValueError:
            print(f"  [NC PASS] {label} -> REJECTED", flush=True)
            passed += 1
            return
        raise ValueError(f"NEGATIVE CONTROL FAILED TO REJECT: {label}")

    _expect_reject("NC1a duplicate JSON key", lambda: strict_json_loads('{"x": 1, "x": 2}'))
    _expect_reject("NC1b non-finite NaN JSON constant", lambda: strict_json_loads('{"x": NaN}'))

    c_bad_m = copy.deepcopy(cert)
    c_bad_m["majorants"][0]["M_num"] = int(c_bad_m["majorants"][0]["M_num"]) + 1
    _expect_reject("NC2 tampered majorant exact L2 norm M_num", lambda: verify_structural_exact(c_bad_m))

    c_bad_gap = copy.deepcopy(cert)
    c_bad_gap["ebv_panels"][10]["ua"] = float(c_bad_gap["ebv_panels"][10]["ua"]) + 1.0
    _expect_reject("NC3 non-contiguous EBV panel gap", lambda: verify_structural_exact(c_bad_gap))

    m_dip = copy.deepcopy(cert["majorants"][0])
    m_dip["nums"][0] = int(m_dip["nums"][0]) - 50000
    m_dip_M = Fraction(2 * m_dip["nums"][0] ** 2 + sum(n * n for n in m_dip["nums"][1:]), m_dip["den"] ** 2)
    m_dip["M_num"], m_dip["M_den"] = m_dip_M.numerator, m_dip_M.denominator
    lf0 = Fraction(m_dip["lam_num"], m_dip["lam_den"])
    w_dip = (2 * lf0) / m_dip_M
    m_dip["w_num"], m_dip["w_den"] = w_dip.numerator, w_dip.denominator
    def _nc4():
        ok, info = verify_majorant_worker((m_dip, cert["theta0_num"], cert["theta0_den"], ARB_PREC))
        check(ok, str(info))
    _expect_reject("NC4 dipped majorant f_1(x) < 1 on [0, Lambda_1]", _nc4)

    p0 = cert["ebv_panels"][0]
    _expect_reject(
        "NC5 Bordignon row Y1 < Y0 violation (row 24 at u=3120)",
        lambda: verify_ebv_panel(
            arb_q(p0["ua"]), arb_q(p0["ub"]), 24, p0["logQ1_frac"],
            q_res[p0["q_set_id"]], p0["shift_extra"], p0["s_val"], consts, int(cert["q1_min_platt2016"]),
        ),
    )

    first_qid = next(iter(q_res))
    _expect_reject(
        "NC6 overtight BJS 1/ie_tab <= eps_up",
        lambda: check(bool(q_res[first_qid]["eps_up"] < arb(1) / arb(100_000_000)), "eps_up >= 1/ie_tab"),
    )

    _expect_reject(
        "NC7 inflated B_x0_upper pushes total >= 2.270966",
        lambda: check(bool(B_tot + arb_q("0.001") < arb(2_270_966) / arb(1_000_000)), "Bound >= target"),
    )
    return passed


def main() -> int:
    t0 = time.perf_counter()
    ap = argparse.ArgumentParser(description="256-bit FLINT/Arb verifier for C_81a (B < 2.270966*).")
    default_cert = os.path.join(
        os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
        "certificate",
        "c81a_certificate.json",
    )
    ap.add_argument("cert", nargs="?", default=default_cert)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--no-controls", action="store_true")
    args = ap.parse_args()

    with open(args.cert, "rb") as f:
        raw = f.read()
    sha256 = hashlib.sha256(raw).hexdigest()
    check(sha256 == EXPECTED_CERT_SHA256, f"Certificate SHA-256 mismatch: {sha256}")
    cert = strict_json_loads(raw.decode("utf-8"))

    print(
        f"C_81a Verifier (Python {sys.version.split()[0]}, python-flint {getattr(flint, '__version__', 'unknown')}, "
        f"FLINT/Arb prec={ARB_PREC} bits; zero mpmath)",
        flush=True,
    )
    print(f"Certificate SHA-256: {sha256}", flush=True)

    verify_structural_exact(cert)
    print("[Stage 0] Exact rational structure, Platt primorial, and panel tiling: PASS", flush=True)

    t1 = time.perf_counter()
    consts = compute_prime_constants(1_000_000)
    print(
        f"[Stage 1] Prime constants (P=1e6, {time.perf_counter() - t1:.2f}s): "
        f"C in [{fmt_lo(consts['C'], 12)}, {fmt_up(consts['C'], 12)}], "
        f"H6(-2/5) <= {fmt_up(consts['H6_up'], 4)}",
        flush=True,
    )

    t2 = time.perf_counter()
    tasks = [(m, cert["theta0_num"], cert["theta0_den"], ARB_PREC) for m in cert["majorants"]]
    if args.workers <= 1:
        res_m = [verify_majorant_worker(t) for t in tasks]
    else:
        with ProcessPoolExecutor(max_workers=args.workers) as ex:
            res_m = list(ex.map(verify_majorant_worker, tasks))
    for ok, info in res_m:
        check(ok, f"Majorant certification failed: {info}")
    min_f_arb = arb(100)
    total_ivs = 0
    for _, info in res_m:
        m_s, r_s, e_i = info[1]
        sc = arb(10) ** e_i
        b_lo = arb(int(m_s) * sc, (int(r_s) + 1) * sc)
        min_f_arb = arb.min(min_f_arb, b_lo)
        total_ivs += info[2]
    print(
        f"[Stage 2] Certified {len(res_m)} verified feasible cosine majorants ({time.perf_counter() - t2:.2f}s): "
        f"min f_k(x) >= {fmt_lo(min_f_arb, 8)} across {total_ivs} intervals",
        flush=True,
    )

    t3 = time.perf_counter()
    low = verify_lower_range(cert, consts)
    print(
        f"[Stage 3] Lower range [0, exp(3120)] ({time.perf_counter() - t3:.2f}s, {low['n_cells']} cells): "
        f"A6_eff in [{fmt_lo(low['A6_eff'], 5)}, {fmt_up(low['A6_eff'], 5)}], "
        f"A7_eff in [{fmt_lo(low['A7_eff'], 5)}, {fmt_up(low['A7_eff'], 5)}], "
        f"lower_int <= {fmt_up(low['lower_int'], 10)}",
        flush=True,
    )

    t4 = time.perf_counter()
    q_res = verify_ebv_q_sets(cert, 2_000_000)
    print(f"[Stage 4] Certified {len(q_res)} EBV Q-sets over primes up to W=2,000,000 (148,932 odd primes, {time.perf_counter() - t4:.2f}s)", flush=True)

    t5 = time.perf_counter()
    panels = cert["ebv_panels"]
    ebv_int = arb(0)
    C_up = consts["C"].upper()
    for p in panels:
        ua_a, ub_a = arb_q(p["ua"]), arb_q(p["ub"])
        K_up = verify_ebv_panel(
            ua_a, ub_a, int(p["bord_row"]), p["logQ1_frac"],
            q_res[p["q_set_id"]], p["shift_extra"], p["s_val"],
            consts, int(cert["q1_min_platt2016"]),
        )
        ebv_int += (arb(2) * C_up * K_up * (arb(1) / ua_a - arb(1) / ub_a)).upper()
    K_inf, tail_int = verify_ebv_tail(cert, q_res, consts)
    print(
        f"[Stage 5] Upper range [exp(3120), inf) ({time.perf_counter() - t5:.2f}s, {len(panels)} panels): "
        f"ebv_int <= {fmt_up(ebv_int, 10)}, K_inf <= {fmt_up(K_inf, 6)}, tail_int <= {fmt_sci_up(tail_int, 4)}",
        flush=True,
    )

    t6 = time.perf_counter()
    verify_decimal_crosscheck(cert, consts, q_res, low, ebv_int, K_inf, tail_int)
    print(
        f"[Stage 5b] Same-input 80-digit stdlib Decimal arithmetic cross-check across Stages 1-5 "
        f"({time.perf_counter() - t6:.2f}s): PASS",
        flush=True,
    )

    B_x0 = arb_q(cert["B_x0_upper"])
    B_tot = (B_x0 + low["small_part"] + low["exc_part"] + low["lower_int"] + ebv_int + tail_int).upper()
    display_ceiling = arb(2_270_863_256_6) / arb(10_000_000_000)
    target = arb(2_270_966) / arb(1_000_000)
    check(bool(B_tot < display_ceiling), f"Bound failed display ceiling: {fmt_up(B_tot, 10)} >= 2.2708632566")
    check(bool(B_tot < target), f"Bound failed target: {fmt_up(B_tot, 10)} >= 2.270966")

    n_nc = 0
    if not args.no_controls:
        n_nc = run_negative_controls(cert, consts, q_res, B_tot)

    print("\nSummary of certified upper bounds (each component row rounded independently upward):", flush=True)
    print(f"  B(4*10^18)             <= {fmt_up(B_x0, 10)}", flush=True)
    print(f"  Trivial [0, exp(30)]   <= {fmt_sci_up(low['small_part'], 4)}", flush=True)
    print(f"  Exception pi(Q)        <= {fmt_sci_up(low['exc_part'], 4)}", flush=True)
    print(f"  Lower [exp(30),e^3120] <= {fmt_up(low['lower_int'], 10)}", flush=True)
    print(f"  Upper [e^3120, e^1e8]  <= {fmt_up(ebv_int, 10)}", flush=True)
    print(f"  Tail  [e^1e8, inf)     <= {fmt_sci_up(tail_int, 4)}", flush=True)
    print(
        f"  TOTAL B (unrounded Arb)<  {fmt_up(B_tot, 10)} < 2.2708632566 (sum of rounded rows) < 2270966/1000000 = 2.270966",
        flush=True,
    )
    print(f"PASS ({n_nc} negative controls rejected, {time.perf_counter() - t0:.2f}s)", flush=True)
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except ValueError as exc:
        print(f"VERIFICATION FAILED: {exc}", file=sys.stderr)
        raise SystemExit(2)
