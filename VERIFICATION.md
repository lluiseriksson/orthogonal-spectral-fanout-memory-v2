# Verification Report — ARR-2026-1WXCVX96S68GA9VK (v2)

- **Manuscript:** *Orthogonal Spectral Fan-Out Costs $k(L-1)$ States: A Global Memory Law Beyond Pairwise Routing*
- **Canonical URL:** https://airr.science/papers/ARR-2026-1WXCVX96S68GA9VK/
- **Repository:** https://github.com/lluiseriksson/orthogonal-spectral-fanout-memory-v2 (`v1.0.1`)
- **Verification Date:** 2026-12-05

## 1. Standalone Zero-Mathlib Lean 4.36.0 Verification (`L2`)
- Command: `lean -DwarningAsError=true -o OrthogonalFanoutMemoryV2.olean OrthogonalFanoutMemoryV2.lean && LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean`
- Result: **25/25 theorems verified**, **0 `sorry`**, **0 warnings**, **0 `native_decide`**, **0 custom axioms** (standard core axioms `[propext, Classical.choice, Quot.sound]` only).

## 2. AST-Audited Zero-Float Exact SymPy Verification
- Command: `python src/python/ast_zero_float_audit.py src/python/verify_zero_float.py && python src/python/verify_zero_float.py`
- AST audit: **0 violations** (zero float literals, zero `float`/`evalf` calls, zero floating-point imports).
- Exact cyclotomic verification ($L \in \{2,3,4,5,6,8,10,12\}$): exact Stein residual `0` and exact spectrum `{0, ..., L-1}`.
- Non-uniform Pythagorean unit-circle nodes `{1, (3+4i)/5, (5+12i)/13, -1}`: exact symbolic Stein residual `0`, square-free characteristic polynomial with nonzero discriminant.
- Theorem 4.3 exact inertia--centered-frame identity verified across 6 symbolic frame families (including balanced zero-mean `+k` excess over `rank G - k`).
- Exact symbolic minimal rational-inner transfers for `(L=2, k=1)` (degree 1, arc action `pi`, total `2*pi`) and the Givens--delay FIR lattice at `(L=4, k=1)` (degree 3, `tr Q == 3`, total `6*pi`, excess `2*pi`).

## 3. Deterministic Numerical Synthesis & Perturbation Campaign (`pytest -W error`)
- Command: `pytest -v -W error tests/test_orthogonal_fanout_v2.py`
- Result: **6/6 passed** with zero warnings:
  - Regular polygons $L = 2\dots 24$: max spectrum error `1.42e-14` (`< 2e-11`).
  - 384 arbitrary-node completions ($3 \le L \le 12$): `0` rank failures, max Stein residual `5.27e-13`, max PSD violation `1.14e-12`, plus 4 extreme-spacing conditioning fixtures down to `1e-9` rad.
  - 5 minimal non-uniform colligations `(3,1), (4,1), (5,1), (4,2), (5,2)`: full Kalman controllability & observability rank `k(L-1)`, `rho(A) <= 0.461 < 1`, max interpolation error `3.64e-15`.
  - 1,024 noisy Weyl trials: `0` false certificates, `0` missed full certificates.
  - 512 near-orthogonal perturbations + strict `0.999999` boundary & equality control: `0` failures.
  - 512 random Theorem 4.3 trials (`0` mismatches) + 512 gauge-invariant noisy Gram trials (`0` false certificates).

## 4. PDF Presentation & Citation Hygiene
- Canonical Page-1 bold left-margin AIRR vertical stamp verified (`DejaVuSerif-Bold`, 14.5 pt, `x0 = 13.1 pt`).
- Page 1 displays `Östersund, Sweden` and `editor@airr.science`.
- `0` occurrences of legacy archive identifiers across all text, source, formal, and PDF files; canonical `airr.science` citations verified.
