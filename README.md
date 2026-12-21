# PC-141 / YM-B17: All-`beta` Strong-Coupling Screening for `SO(3)` Lattice Yang–Mills

## Summary

This package gives a **100% self-contained, gap-free proof** resolving Yang–Mills roadmap node **`YM-B17`** (*`SO(3)` fundamental screening at strong coupling*) and **strictly strengthening** `arXiv:2605.16162v2` by:

1. **Removing the Lebesgue-almost-every $\beta$ restriction completely:** We prove that for every $d \ge 3$ and **every** $\beta \in (0, \beta_*(d))$ (not merely a.e. $\beta$), the isotropic $\mathrm{SO}(3)$ Wilson model on $\mathbb{Z}^d$ with exponent $\beta \sum_{p \in \mathcal{P}^+} \operatorname{Re}\operatorname{Tr}(U_p)$ admits a unique infinite-volume Gibbs measure and satisfies
   $$\sup_{R \ge 1} V_\beta(R) \le 4\!\left(4 \log\frac{1}{a_1(\beta)} + h_0(\beta) + \log z_0(\beta)\right) \le 16\log\!\frac{3}{\beta} + 1 < \infty.$$
2. **Explicit certified constants:** $\beta_*(d) := (10 d)^{-64}$ is certified analytically for **all** integers $d \ge 3$ and checked with outward-rounded `flint.arb` intervals (derived directly from `man_exp()` at `ctx.dps = 360`) at $d = 3, 4, 5, 6, 10, 50, 1000$ (plus sharper $d = 3, 4$ values $(10d)^{-56}$).
3. **Complete independent audit of `arXiv:2605.16162v1` and `v2`:** Verifies the `v2` diagonal-cut sum-of-squares proof, catalogs `v1` errors (including the faulty pinched-corner argument, erroneous tube integral $3^{-2|\ell|+9}$ vs. $3^{-4|\ell|+15}$ off by $3^{2|\ell|-6}$, missing $\mathcal{D}_\ell(\mathcal{C})$, and missing Taylor factorials), notes minor residual `v2` issues (leftover `\todo` at line 489, $\mathbb{N}$ convention, unquantified constants), and exhibits the strictly leading **1-plaquette transverse septum excitation** (relative weight $+\frac{1}{2}\beta$ per site, dominating the $4$-plaquette cube bump $\frac{1}{81}\beta^4$ in `v2` Section 4).
4. **Exact independent `SO(3)` verification:** Exact `Fraction` unit-quaternion Haar moments, character orthonormality, Bessel matching, complex-$\beta$ bound, clean-slab propagation, corner-cube 4-index tensor ($\frac{1}{9}\delta_{cc'}\delta_{dd'}$, scalar contraction $= 1$, clean $4\times 4$ sum $= \frac{2(d-2)}{3}$), vanishing of the 3-plaquette pinched corner, exhaustive $d=3$ corner check, signed cube-adjacency matrix $M = 2I - FF^{\mathsf{T}}$ ($d = 3,4,5,6$), and exact small-rectangle leading expansions ($w_\beta(1,1) = a_1(\beta) + O(\beta^5)$ including vanishing $\beta^3$ coefficient!).

## Key Certified Numbers (`check_output.txt`)

- Universal threshold for all $d \ge 3$: $\beta_*(d) = (10 d)^{-64}$.
- $d = 3$: $\beta_*(3) = 30^{-64} \in [2.91232, 2.91233] \times 10^{-95}$, $\sup_R V_{\beta_*(3)}(R) \le 3.50140 \times 10^3$ (exact bound $\le 3.50041 \times 10^3$); sharper verified point $\beta = 30^{-56} \in [1.91077, 1.91078] \times 10^{-83}$, $\sup_R V_\beta(R) \le 3.06605 \times 10^3$.
- $d = 4$: $\beta_*(4) = 40^{-64} \in [2.93873, 2.93874] \times 10^{-103}$, $\sup_R V_{\beta_*(4)}(R) \le 3.79599 \times 10^3$; sharper verified point $\beta = 40^{-56} \in [1.92592, 1.92593] \times 10^{-90}$, $\sup_R V_\beta(R) \le 3.32381 \times 10^3$.
- Universal all-$d \ge 3$ margins at $\beta_*(d)$: $u_{\mathrm{KP}} \le 7.49 \times 10^{-46} < 0.5$, $\mathrm{fac}_{\mathrm{bulk}} \le 2.80 \times 10^{-39} < 0.2$, $f_m \le 3.19 \times 10^{-62} < 10^{-4}$, $f_{m,\mathrm{cor}} \le 5.65 \times 10^{-71} < 0.2$, $E_{c,\mathrm{bare}} / \mathrm{rhs} \le 6.50 \times 10^{-8} < 0.5$, $w_q \le 4.04 \times 10^{-93} < 0.5$.
- Exact square decay prefactor: $c(\beta, d) \ge z_0(\beta)^8 e^{8 h_0(\beta)} b_0(\beta)^4 / (3 N_d^3 (3(d-1))^4) > 0$ (retaining the $\frac{1}{3}$ from $W_\ell = \frac{1}{3}\operatorname{Tr}(Q_\ell)$; clean $4\times 4$ square check $\frac{1}{3}\operatorname{Tr}_{\mathbb{R}^{N_d}}(C_{\mathrm{mat}}^4) = \frac{2(d-2)}{3}$).
- `check_output.txt` SHA-256: `e7a21685c5b0844b954df8df14d3a252d0111cd61c4ca63aa75ddf877ee0aeee`.

## Duplicate / Concurrent-Work Check

Checked live against `OpenRSI-Foundation/physics-commons` via the GitHub API:
- Zero solution issues mention `2605.16162`, and zero solution issues claim `YM-B17`.
- Issue `#4220` is a Challenge note proposing regime labels for Layer B/C nodes (mentioning `YM-B17` as strong coupling at fixed lattice spacing).
- Issue `#4258` is a concurrent solution for **`YM-C7`** (*weak-coupling / general $b > 0$* conditional perimeter lower bound based on a separate manuscript, *Perimeter law lower bound for center-neutral Yang–Mills theories*), which also remarks on removing the exceptional small-$b$ set of `YM-B17`. Our proof here is completely independent, uses the exact $\mathrm{SO}(3)$ character expansion and 1D $N_d$-color renewal resolvent (requiring no weak-coupling gluing or external manuscript), and audits `arXiv:2605.16162v1`/`v2` directly.

## Files

- `README.md`: this summary.
- `proof.md`: complete self-contained proof (Sections 1--8), including self-contained proofs of the rooted tree count, Penrose inequality, Kotecký–Preiss bulk expansion, reflection positivity, corner excess lemma, 1D renewal resolvent, and `v1`/`v2` audit.
- `verify.py`: deterministic exact `Fraction` + `flint.arb` (360 dps, strict `man_exp()` outward rounding) verification script with 5 built-in tamper tests.
- `verify.sh`: POSIX wrapper running `python3 -B verify.py`.
- `check_output.txt`: exact stdout of `sh verify.sh` (verified byte-exact on repeat execution).
- `log.md`: contemporaneous research, error-catching, and verification log.
- `candidate.json`: structured summary metadata.
- `refs/verification.json`: live Crossref DOI and HTTP 200 verification log for all cited references.

## Reproduction

```sh
sh verify.sh
```

Requires Python 3 with `python-flint` (`flint.arb`). Running `python3 -B verify.py --tamper` runs only the 5 negative (tamper) tests.

## Scope Limitations

- $\beta_*(d) = (10 d)^{-64}$ is chosen for a clean universal all-$d \ge 3$ proof and is not numerically optimal.
- The proof establishes strong-coupling screening at fixed lattice spacing and does not address weak coupling or the continuum limit (nor general odd orthogonal groups $\mathrm{SO}(2N+1)$, $N > 1$).
- The square-loop bound yields $\sup_R V_\beta(R) \le 16\log(3/\beta) + 1$ (twice the expected $2 m_G(\beta) = 8\log(3/\beta) + O(\beta)$ asymptotic plateau).

## Reproduction and provenance

Run `sh verify.sh` in this directory. The recorded output is in [check_output.txt](check_output.txt). The derivation is in [proof.md](proof.md) and the research summary in [log.md](log.md).

[Timestamped research trajectory](trace/events.jsonl) includes the recoverable research tool calls, their outputs and final verification. Each row is one pair. Timestamps are in UTC. Earlier screening results need not be part of the proof. Event names beginning with A refer to Antigravity and C to Codex. The last row records a fresh run of the packaged check. Failed attempts are retained where logged. The source harness may have truncated output. External works may be represented by their locators. Private conversation, internal reasoning, unrelated operations, local identifiers and access details are excluded or redacted. Historical commands depend on session state and should not be executed.

Original text and data are offered under CC BY 4.0 and original code under Apache-2.0. External sources remain subject to their own terms.
