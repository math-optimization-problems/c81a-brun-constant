# Brun's Constant Upper Bound (`C_81a`)

This repository provides a static exact rational certificate and single-file Python verifier establishing the upper bound

$$
C_{81a} = B < \frac{2270966}{1000000} = 2.270966^*
$$

on Brun's constant (`teorth/optimizationproblems`, `constants/81a.md`), with conservative rounded-row upper bound $B < 2.2708632566 < 2270966 / 1000000$ (unrounded 256-bit FLINT/Arb sum $B < 2.2708632563 < 2.2708632566$; the six individually outward-rounded component upper bounds sum to `2.27086325650119000001509 < 2.2708632566`). This package is a **revised archival release** of the existing `teorth/optimizationproblems` catalog entry `Du2026-81a` (`2.270966*`, originally linked at commit `d42b5c13e34b`; the published upper bound `2.270966*` is unchanged, `c81a_certificate.json` carries SHA-256 `80299abe...` matching the previous archival revision, the verifier has been migrated from `mpmath.iv` to uniform 256-bit FLINT/Arb, and the earlier `"L^2-optimal"` wording has been updated to `219 verified feasible cosine majorants`). Relative to the published bound of Platt and Trudgian (`[PT2018]`, `2.288490`) the target `2.270966` is lower by `0.017524`, and relative to the unrefereed catalog entry `[LaV2026]` (A. LaVerdi, Route A `2.2810294*` in `teorth/optimizationproblems` `constants/81a.md`, not independently verified here) it is lower by `0.0100634`.

## Mathematical Basis and Verification Boundary

- **External analytic inputs**:
  - **Ramaré (2026, `arXiv:2609.25885`)**: The Parseval-based weighted large-sieve framework on disjoint Farey arcs used in the lower range $[0, e^{3120}]$ is taken from O. Ramaré, *The weighted large sieve through Parseval* (`arXiv:2609.25885`, September 2026, https://arxiv.org/abs/2609.25885). Because this input is an unrefereed 2026 preprint and the mathematical proof awaits formal peer review (beyond independent runs of the numerical verifier), the bound carries the catalog `*` marker.
  - **Platt and Trudgian (`[PT2018]`, `arXiv:1803.01925` v1 / Springer 2020)**: Supplies $B(4 \cdot 10^{18}) \le 1.840518$ (Lemma 6), the `arXiv v1` explicit divisor-sum error bound $|E(x)| \le 1.0503\, x^{-2/5}$ valid for all $x > 0$ (Lemma 1; preferred over the published Springer 2020 constant `0.6877` because the latter applies only for $x \ge 1$, whereas our Dirichlet convolution evaluates $E(t/n)$ down to $t/n \in (0, 1)$), and $\gamma_1 \in [-0.0728159, -0.0728158]$ (Eq. (5)).
  - **Platt (2016, Thm. 7.1)**: Finite-height numerical GRH verification for primitive Dirichlet $L$-functions of modulus $3 \le q \le 400{,}000$ up to height $H_q = \max(10^8/q, c_q \cdot 10^7/q + 200) > 293 > 0$, which excludes real zeros in $(1/2, 1)$ for all $q \le 400{,}000$ and implies that any odd squarefree exceptional modulus has largest prime factor $q_1 \ge 19$ ($3\cdot 5\cdot 7\cdot 11\cdot 13\cdot 17 = 255{,}255 < 400{,}000$).
  - **Additional published theorems & analytic inputs**: Vaaler (1985, Thms. 1 & 6), Kadiri (`arXiv:math/0510570v1` 2005, Thms. 1.1 & 1.3; $R_0 = 6.3970, R_2 = 2.0452$; note that `arXiv:math/0510570v2` (2019) rewrote these statements, and our lacunary spacing ratio $\lambda = R_0 / (2 R_2) \approx 1.5639 < R_0 / R_2 - 1 \approx 2.1278$ retains conservative margin), Bordignon (2021, NYJM 27, Thms. 1.1–1.2, Table 6 & Eq. `(Q2)`), Platt–Trudgian (2021), Akbary–Hambrook (2015, Math. Comp. 84 & `arXiv:1309.2730` Thm. 1.2, $c_0 = 48.83236\ldots < 48.8324$, reweighted from $q/\phi(q)$ to $1/\phi(q)$ via explicit Abel partial summation in `PROOF.md` §4.2), Bordignon–Johnston–Starichkova (2025, `arXiv:2207.09452`, Thm. 2.1, Table 1, Sec. 2 strict monotonicity of $C_1(\varepsilon)$ used as an analytic precondition in `PROOF.md` §4.1, Lemmas 2.5–2.6 & 3.1, citing Cai 2002 and Broadbent et al. 2021 Table 15), Rosser–Schoenfeld (1962, Thms. 7 & 13, Eqs. (3.6) & (4.20)), Büthe (2015, Lemma 4.5), and Dusart (2018).
- **What the local verifier checks**: `upper-bound-exact/verify/verify.py` uses Python 3 exact rationals (`fractions.Fraction`) and uniform 256-bit FLINT/Arb midpoint-radius ball arithmetic (`python-flint`; zero `mpmath`, avoiding `mpmath#1181` transcendental enclosure defects) with strict JSON parsing (rejecting duplicate keys and non-finite constants), zero `assert` statements (unconditional `ValueError` checks safe under `python3 -B -I -O`), and exact outward decimal formatting. Stage 5b additionally runs a **same-input 80-digit Python standard-library `decimal.Decimal` arithmetic cross-check** across Stages 1, 2, 3 (spot-checking selected transcendental evaluations including $u = 56.985$ and $u = 148.86$), 4, and all 119 Stage 5 panels plus the infinite tail—sharing the Arb-derived intermediate inputs from Stages 1–4 and enclosing 7 of the 14 infinite-tail remainder terms via the unified `inv_zm2` envelope (an arithmetic cross-check rather than a fully independent from-scratch infinite-tail recomputation)—followed by `8/8` adversarial negative controls. Specifically, the verifier checks:
  1. SHA-256 integrity of `upper-bound-exact/certificate/c81a_certificate.json`, exact global rational parameters, the Platt primorial inequality, and exact rational Parseval norms $M_k$, weights $w_k$, and breakpoint tiling for all 219 verified feasible cosine majorants;
  2. Prime constants $C, A_{3,6}, A_{4,6}, H_6(-2/5)$ up to $P = 10^6$ with analytic tails (`PROOF.md` §3.4);
  3. Continuum feasibility $f_k(x) \ge 1$ on $[0, \Lambda_k]$ for all 219 verified feasible cosine majorants across `161,274` intervals via Bernstein–Cauchy–Schwarz and the linear secant theorem;
  4. Lower-range shifted-interval quadrature on $[0, e^{3120}]$ using the exact Parseval $L^2$ bound on Vaaler's Beurling–Selberg tail majorant and the finite-$Q$ boundary correction (`PROOF.md` §§3.2–3.4; `16,620` exact rational cells, $\le 0.4253602000$);
  5. All-pairs continuum $\varepsilon(\mathbb{Q})$ certification for all 9 prime-exclusion sets over primes up to $W = 2{,}000{,}000$ (`148,932` odd primes), all 119 contiguous effective Bombieri–Vinogradov panels on $[3120, 10^8]$ with the lacunary Kadiri $E_0$ bound ($\le 0.0049849430$) and Abel-reweighted Akbary–Hambrook large-conductor remainder, the explicit term-by-term monotone infinite tail $[10^8, \infty)$ ($K_\infty \le 4.292613$, integral $\le 1.134 \times 10^{-7}$), Stage 5b same-input 80-digit `Decimal` arithmetic cross-checks, and `8/8` adversarial negative controls, summing to `2.27086325650119000001509 < 2.2708632566` across the six individually rounded rows (unrounded 256-bit Arb total $B < 2.2708632563 < 2.2708632566 < 2270966 / 1000000$).
- **Scope**: This is a pure static certificate package; no `.lean` formalization is included.

## Repository Contents

- `upper-bound-exact/certificate/c81a_certificate.json` — Exact rational certificate (`SHA-256`: `80299abeec558f20cfbefb19d5d211d31981393ce1369ec11fb3bd896f3d3911`).
- `upper-bound-exact/verify/verify.py` — Single-file Python 3 + 256-bit `python-flint`/Arb + stdlib `Decimal` verifier (`SHA-256`: `0cd5e29d014819202318028aa59814c4bff039e1cbb086e2faa81ab763bea45b`, with `8/8` negative controls).
- `upper-bound-exact/PROOF.md` — Complete mathematical derivation, external theorem preconditions, budget table, and references.
- `SHA256SUMS.txt` — SHA-256 manifest covering the six listed repository files (excluding itself).
- `LICENSE` — CC-BY-NC-SA-4.0 license.

## Verification & Recorded Run Summary

Requires Python 3 and `python-flint` (tested with `pip install python-flint==0.9.0`):

```bash
sha256sum -c SHA256SUMS.txt
python3 -B -I -O upper-bound-exact/verify/verify.py
# Or with multi-core worker pool:
python3 -B -O upper-bound-exact/verify/verify.py --workers 16
```

- **Verified environment**: `Python 3.10.12`, `python-flint 0.9.0`, underlying `FLINT 3.6.0` (`libflint.so.24.0.0`), `GMP 6.3.0` (`libgmp.so.10.5.0`), `MPFR 4.2.2` (`libmpfr.so.6.2.2`).
- **Bound artifact hashes**:
  - `c81a_certificate.json`: `80299abeec558f20cfbefb19d5d211d31981393ce1369ec11fb3bd896f3d3911`
  - `verify.py`: `0cd5e29d014819202318028aa59814c4bff039e1cbb086e2faa81ab763bea45b`
- **Recorded output (`python3 -B -O upper-bound-exact/verify/verify.py --workers 16`)**: **PASS** (`8/8` negative controls rejected, `7.40 s`)
  - Stage 0: Exact rational structure, Platt primorial, and panel tiling PASS.
  - Stage 1 (`P = 10^6`, `0.46 s`): $C \in [1.320322387652,\, 1.320323721180]$, $H_6(-2/5) \le 309.7295$.
  - Stage 2 (`3.77 s`): `219` verified feasible cosine majorants, $\min f_k(x) \ge 1.00000002$ across `161,274` intervals.
  - Stage 3 (`0.17 s`, `16,620` exact rational cells): $A_{6,\mathrm{eff}} \in [10.62691, 10.63097]$, $A_{7,\mathrm{eff}} \in [1.11368, 1.19257]$, lower integral $\le 0.4253602000$.
  - Stage 4 (`1.58 s`): `9` EBV $Q$-sets over primes up to $W = 2{,}000{,}000$ (`148,932` odd primes).
  - Stage 5 (`0.05 s`, `119` panels): EBV integral $\le 0.0049849430$, $K_\infty \le 4.292613$, tail integral $\le 1.134 \times 10^{-7}$.
  - Stage 5b (`0.82 s`): Same-input 80-digit stdlib `Decimal` arithmetic cross-check across Stages 1–5 PASS.
  - Totals: six independently outward-rounded rows sum to `2.27086325650119000001509 < 2.2708632566`; unrounded 256-bit Arb total `B < 2.2708632563 < 2.2708632566 < 2270966/1000000 = 2.270966`.

## AI Assistance

Prepared with AI assistance.

## License

This work is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
