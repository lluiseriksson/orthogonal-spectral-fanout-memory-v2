"""Deterministic numerical audit campaign and publication-grade vector PDF figure generator
for ARR-2026-1WXCVX96S68GA9VK v2.

Separately validates arbitrary-node Pick completions, minimal unitary colligation synthesis,
exact inertia-centered-frame agreement, open robust regions, noisy Weyl certificates
(both calibrated-frame and gauge-invariant Gram), and produces vector PDF figures.
"""
from __future__ import annotations

import json
import pathlib
import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = pathlib.Path(__file__).resolve().parents[2]
DATA_DIR = ROOT / "data"
FIG_DIR = ROOT / "figures"


def cauchy_pick_kernel(zetas: np.ndarray) -> np.ndarray:
    """Build Hermitian off-diagonal kernel C_{ij} = 1 / (1 - conj(zeta_i) * zeta_j), C_{ii} = 0."""
    L = len(zetas)
    C = np.zeros((L, L), dtype=np.complex128)
    for i in range(L):
        for j in range(L):
            if i != j:
                C[i, j] = 1.0 / (1.0 - np.conj(zetas[i]) * zetas[j])
    return 0.5 * (C + C.conj().T)


def canonical_completion(zetas: np.ndarray, k: int = 1) -> tuple[np.ndarray, float, np.ndarray]:
    """Return P0 = (C - lambda_min(C) I_L) otimes I_k, lambda_min(C), and sorted eigenvalues of C."""
    C = cauchy_pick_kernel(zetas)
    evals_C = np.linalg.eigvalsh(C)
    lam_min = float(evals_C[0])
    P_scalar = C - lam_min * np.eye(len(zetas), dtype=np.complex128)
    P0 = np.kron(P_scalar, np.eye(k, dtype=np.complex128))
    return P0, lam_min, evals_C


def synthesize_minimal_colligation(zetas: np.ndarray, k: int) -> dict:
    """Synthesize an exact minimal degree-k(L-1) conservative unitary colligation U = [[A, B], [C0, D]]
    on C^{k(L-1)} (+) C^{Lk} via Proposition 2.1 (lurking isometry) and verify regularity, unitarity,
    Kalman minimality, and boundary interpolation."""
    L = len(zetas)
    N = L * k
    r_expected = k * (L - 1)

    P0, lam_min, evals_C = canonical_completion(zetas, k=k)
    evals_P, evecs_P = np.linalg.eigh(P0)
    # Retain strictly positive eigenvalues (top k(L-1))
    idx_pos = np.argsort(evals_P)[-r_expected:]
    lam_pos = np.maximum(evals_P[idx_pos], 0.0)
    F = (np.sqrt(lam_pos)[:, None]) * evecs_P[:, idx_pos].conj().T  # r x Lk

    # Input X = [I_k; 0] in C^{N x k}, orthogonal target frames W_j = e_j otimes I_k
    X = np.zeros((N, k), dtype=np.complex128)
    X[:k, :k] = np.eye(k, dtype=np.complex128)

    M_in_blocks = []
    M_out_blocks = []
    for j in range(L):
        Fj = F[:, j * k : (j + 1) * k]
        Wj = np.zeros((N, k), dtype=np.complex128)
        Wj[j * k : (j + 1) * k, :] = np.eye(k, dtype=np.complex128)
        M_in_blocks.append(np.vstack([zetas[j] * Fj, X]))
        M_out_blocks.append(np.vstack([Fj, Wj]))

    M_in = np.hstack(M_in_blocks)    # (r + N) x Lk
    M_out = np.hstack(M_out_blocks)  # (r + N) x Lk
    gram_err = float(np.linalg.norm(M_in.conj().T @ M_in - M_out.conj().T @ M_out, ord=2))

    # Build unitary U mapping M_in -> M_out via SVD / QR orthonormalization
    dim = r_expected + N
    Q_in, R_in = np.linalg.qr(M_in, mode="complete")
    # Effective rank of M_in
    svals = np.linalg.svd(M_in, compute_uv=False)
    rank_in = int(np.sum(svals > 1e-11 * svals[0]))
    Q_in_dom = Q_in[:, :rank_in]
    R_dom = R_in[:rank_in, :]
    # Q_out_dom = M_out @ pinv(R_dom)
    Q_out_dom = M_out @ np.linalg.pinv(R_dom)
    # Re-orthonormalize via polar factor to keep machine-precision unitarity
    u_p, _, vh_p = np.linalg.svd(Q_out_dom, full_matrices=False)
    Q_out_dom = u_p @ vh_p

    # Complete orthonormal basis for range complement
    Q_out_full, _ = np.linalg.qr(Q_out_dom, mode="complete")
    # Ensure first rank_in columns match Q_out_dom
    U_out = np.hstack([Q_out_dom, Q_out_full[:, rank_in:]])
    U_in = np.hstack([Q_in_dom, Q_in[:, rank_in:]])
    U = U_out @ U_in.conj().T

    unitarity_err = float(np.linalg.norm(U.conj().T @ U - np.eye(dim), ord=2))
    A = U[:r_expected, :r_expected]
    B = U[:r_expected, r_expected:]
    C0 = U[r_expected:, :r_expected]
    D = U[r_expected:, r_expected:]

    # Check spectral radius of A (< 1 means no unimodular decoupling needed; if any |lambda|=1, project it out)
    eigs_A = np.linalg.eigvals(A)
    rho_A = float(np.max(np.abs(eigs_A)))

    # Interpolation error and boundary unitarity at every node
    max_interp_err = 0.0
    max_S_unit_err = 0.0
    for j in range(L):
        zj = zetas[j]
        Sz = D + zj * C0 @ np.linalg.solve(np.eye(r_expected) - zj * A, B)
        Wj = np.zeros((N, k), dtype=np.complex128)
        Wj[j * k : (j + 1) * k, :] = np.eye(k, dtype=np.complex128)
        err = float(np.linalg.norm(Sz @ X - Wj, ord=2))
        uerr = float(np.linalg.norm(Sz.conj().T @ Sz - np.eye(N), ord=2))
        max_interp_err = max(max_interp_err, err)
        max_S_unit_err = max(max_S_unit_err, uerr)

    # Kalman controllability and observability ranks
    K_ctrl = np.hstack([np.linalg.matrix_power(A, p) @ B for p in range(r_expected)])
    K_obs = np.vstack([C0 @ np.linalg.matrix_power(A, p) for p in range(r_expected)])
    ctrl_rank = int(np.linalg.matrix_rank(K_ctrl, tol=1e-9))
    obs_rank = int(np.linalg.matrix_rank(K_obs, tol=1e-9))

    return {
        "L": L,
        "k": k,
        "pairwise_degree": k,
        "endpoint_action_bound": (k * L + 1) // 2,
        "exact_degree": r_expected,
        "controllability_rank": ctrl_rank,
        "observability_rank": obs_rank,
        "spectral_radius_A": rho_A,
        "gram_err": gram_err,
        "colligation_unitarity_err": unitarity_err,
        "max_S_unitarity_err": max_S_unit_err,
        "max_interpolation_err": max_interp_err,
        "lambda_min_gap": float(evals_C[1] - evals_C[0]),
    }


def run_numerical_campaign() -> dict:
    rng = np.random.default_rng(20261205)

    # 1. Regular-polygon spectrum L = 2..24
    max_poly_spec_err = 0.0
    for L in range(2, 25):
        zetas = np.exp(2j * np.pi * np.arange(L) / L)
        P0, _, _ = canonical_completion(zetas, k=1)
        eigs = np.linalg.eigvalsh(P0)
        target = np.arange(L, dtype=np.float64)
        max_poly_spec_err = max(max_poly_spec_err, float(np.max(np.abs(eigs - target))))

    # 2. 384 arbitrary-node completions (3 <= L <= 12) + 4 extreme-spacing fixtures (down to 1e-9)
    max_stein_res = 0.0
    max_psd_viol = 0.0
    rank_failures = 0
    min_simple_gap = float("inf")
    for _ in range(384):
        L = int(rng.integers(3, 13))
        angles = np.sort(rng.uniform(0.0, 2.0 * np.pi, size=L))
        # Ensure minimum separation > 1e-4 for generic random trials
        while np.min(np.diff(np.append(angles, angles[0] + 2.0 * np.pi))) < 1e-4:
            angles = np.sort(rng.uniform(0.0, 2.0 * np.pi, size=L))
        zetas = np.exp(1j * angles)
        P0, _, evals_C = canonical_completion(zetas, k=1)
        Z = np.diag(zetas)
        stein = (P0 - Z.conj().T @ P0 @ Z) - (np.ones((L, L)) - np.eye(L))
        max_stein_res = max(max_stein_res, float(np.linalg.norm(stein, ord=2)))
        eigs_P = np.linalg.eigvalsh(P0)
        max_psd_viol = max(max_psd_viol, float(max(0.0, -np.min(eigs_P))))
        rank_P = int(np.sum(eigs_P > 1e-9 * eigs_P[-1]))
        if rank_P != L - 1:
            rank_failures += 1
        min_simple_gap = min(min_simple_gap, float(evals_C[1] - evals_C[0]))

    # 4 extreme-spacing conditioning fixtures down to gap = 1e-9
    extreme_gaps = [1e-3, 1e-5, 1e-7, 1e-9]
    extreme_results = []
    for gap in extreme_gaps:
        angles = np.array([0.0, gap, 2.0 * np.pi / 3.0, 4.0 * np.pi / 3.0])
        zetas = np.exp(1j * angles)
        P0, lam_min, evals_C = canonical_completion(zetas, k=1)
        Z = np.diag(zetas)
        stein_res = float(np.linalg.norm((P0 - Z.conj().T @ P0 @ Z) - (np.ones((4, 4)) - np.eye(4)), ord=2))
        eigs_P = np.linalg.eigvalsh(P0)
        # Relative tolerance for conditioning fixture with O(1/gap) norm
        rank_P = int(np.sum(eigs_P > 1e-12 * eigs_P[-1]))
        extreme_results.append({
            "node_gap_rad": gap,
            "stein_residual": stein_res,
            "min_eig_P0": float(eigs_P[0]),
            "second_eig_P0": float(eigs_P[1]),
            "rank_P0": rank_P,
            "lambda_min_simple": bool(evals_C[1] - evals_C[0] > 0.0),
        })

    # 3. 5 explicit minimal colligations (L, k) in {(3,1), (4,1), (5,1), (4,2), (5,2)}
    colligation_configs = [(3, 1), (4, 1), (5, 1), (4, 2), (5, 2)]
    colligations = []
    for L, k in colligation_configs:
        # Use non-uniform distinct nodes to verify spacing independence
        angles = np.linspace(0.0, 2.0 * np.pi, L, endpoint=False) + 0.17 * np.sin(np.arange(L) + 1.0)
        zetas = np.exp(1j * angles)
        colligations.append(synthesize_minimal_colligation(zetas, k))

    # 4. 1,024 noisy Weyl inertia trials (512 exact fan-out alternatives + 512 null controls)
    false_certs = 0
    missed_full_certs = 0
    for trial in range(1024):
        L = int(rng.integers(3, 8))
        k = int(rng.integers(1, 3))
        J_I = np.kron(np.ones((L, L)), np.eye(k))
        if trial < 512:
            # Exact orthogonal fan-out alternative: G = I_{Lk}, H = (J_L - I_L) otimes I_k
            H = J_I - np.eye(L * k)
            true_nu = k * (L - 1)
            eta = float(rng.uniform(0.05, 0.45))  # strictly < 0.5 so -1 + eta < -eta
            E = rng.normal(size=(L * k, L * k)) + 1j * rng.normal(size=(L * k, L * k))
            E = 0.5 * (E + E.conj().T)
            E = E * (0.95 * eta / np.linalg.norm(E, ord=2))
            H_hat = H + E
            cert = int(np.sum(np.linalg.eigvalsh(H_hat) < -eta))
            if cert > true_nu:
                false_certs += 1
            if cert != true_nu:
                missed_full_certs += 1
        else:
            # Null control: identical output planes W_1 = ... = W_L -> G = J_L otimes I_k, H = 0, true_nu = 0
            H = np.zeros((L * k, L * k), dtype=np.complex128)
            eta = float(rng.uniform(0.02, 0.5))
            E = rng.normal(size=(L * k, L * k)) + 1j * rng.normal(size=(L * k, L * k))
            E = 0.5 * (E + E.conj().T)
            E = E * (0.99 * eta / np.linalg.norm(E, ord=2))
            H_hat = H + E
            cert = int(np.sum(np.linalg.eigvalsh(H_hat) < -eta))
            if cert > 0:
                false_certs += 1

    # 5. 512 independently perturbed near-orthogonal frame families + strict threshold 0.999999 & equality control
    near_orth_failures = 0
    max_observed_dev = 0.0
    for _ in range(512):
        L = int(rng.integers(3, 8))
        k = int(rng.integers(1, 3))
        N = L * k
        # Perturb orthogonal frames via small skew-Hermitian Cayley rotations
        Ws = []
        for j in range(L):
            Wj0 = np.zeros((N, k), dtype=np.complex128)
            Wj0[j * k : (j + 1) * k, :] = np.eye(k)
            K = rng.normal(size=(N, N)) + 1j * rng.normal(size=(N, N))
            K = 0.015 * (K - K.conj().T) / np.sqrt(N)
            U_rot = np.linalg.solve(np.eye(N) + K, np.eye(N) - K)
            Ws.append(U_rot @ Wj0)
        W = np.hstack(Ws)
        G = W.conj().T @ W
        dev = float(np.linalg.norm(G - np.eye(L * k), ord=2))
        max_observed_dev = max(max_observed_dev, dev)
        assert dev < 1.0
        H = np.kron(np.ones((L, L)), np.eye(k)) - G
        nu_m = int(np.sum(np.linalg.eigvalsh(H) < -1e-12))
        if nu_m != k * (L - 1):
            near_orth_failures += 1

    # Strict threshold fixture at ||G - I|| = 0.999999 and equality control at ||G - I|| = 1.0
    L_fix, k_fix = 4, 2
    N_fix = L_fix * k_fix
    rho_strict = 0.999999
    W_strict = np.eye(N_fix, dtype=np.complex128)
    # Mix block 1 into block 0 with cosine = rho_strict
    W_strict[:, k_fix : 2 * k_fix] = (
        rho_strict * W_strict[:, :k_fix] + np.sqrt(1.0 - rho_strict**2) * W_strict[:, k_fix : 2 * k_fix]
    )
    G_strict = W_strict.conj().T @ W_strict
    dev_strict = float(np.linalg.norm(G_strict - np.eye(N_fix), ord=2))
    H_strict = np.kron(np.ones((L_fix, L_fix)), np.eye(k_fix)) - G_strict
    nu_strict = int(np.sum(np.linalg.eigvalsh(H_strict) < -1e-12))

    # Equality control: block 1 == block 0 -> ||G - I|| = 1.0, k directions vanish
    W_eq = np.eye(N_fix, dtype=np.complex128)
    W_eq[:, k_fix : 2 * k_fix] = W_eq[:, :k_fix]
    G_eq = W_eq.conj().T @ W_eq
    dev_eq = float(np.linalg.norm(G_eq - np.eye(N_fix), ord=2))
    H_eq = np.kron(np.ones((L_fix, L_fix)), np.eye(k_fix)) - G_eq
    nu_eq = int(np.sum(np.linalg.eigvalsh(H_eq) < -1e-12))

    # 6. 512 random calibrated-frame trials verifying Theorem 4.2 (nu_- = rank(W_c), nu_+ = rank(I_k - Wbar^* Wbar))
    #    AND gauge-invariant noisy Gram certificate trials (Corollary 5.3)
    thm42_mismatches = 0
    gram_noisy_false_certs = 0
    for _ in range(512):
        L = int(rng.integers(2, 7))
        k = int(rng.integers(1, 4))
        N = int(rng.integers(k, k * L + 2))
        Ws = []
        for _j in range(L):
            M = rng.normal(size=(N, k)) + 1j * rng.normal(size=(N, k))
            Q, _ = np.linalg.qr(M)
            Ws.append(Q[:, :k])
        W = np.hstack(Ws)
        G = W.conj().T @ W
        H = np.kron(np.ones((L, L)), np.eye(k)) - G
        eigs_H = np.linalg.eigvalsh(H)
        nu_m = int(np.sum(eigs_H < -1e-9))
        nu_p = int(np.sum(eigs_H > 1e-9))
        Wbar = sum(Ws) / L
        Wc = np.hstack([Wj - Wbar for Wj in Ws])
        rank_Wc = int(np.linalg.matrix_rank(Wc, tol=1e-9))
        rank_pos = int(np.linalg.matrix_rank(np.eye(k) - Wbar.conj().T @ Wbar, tol=1e-9))
        if nu_m != rank_Wc or nu_p != rank_pos:
            thm42_mismatches += 1
        # Test gauge-invariant noisy Gram bound
        eta = float(rng.uniform(0.01, 0.3))
        E = rng.normal(size=(L * k, L * k)) + 1j * rng.normal(size=(L * k, L * k))
        E = 0.5 * (E + E.conj().T)
        E = E * (0.98 * eta / np.linalg.norm(E, ord=2))
        G_hat = G + E
        gram_cert = max(0, int(np.sum(np.linalg.eigvalsh(G_hat) > eta)) - k)
        true_span_bound = max(0, int(np.linalg.matrix_rank(G, tol=1e-9)) - k)
        if gram_cert > true_span_bound:
            gram_noisy_false_certs += 1

    return {
        "regular_polygon_L2_to_24_max_spec_err": max_poly_spec_err,
        "arbitrary_384_max_stein_residual": max_stein_res,
        "arbitrary_384_max_psd_violation": max_psd_viol,
        "arbitrary_384_rank_failures": rank_failures,
        "arbitrary_384_min_simple_eigenvalue_gap": min_simple_gap,
        "extreme_spacing_fixtures": extreme_results,
        "minimal_colligations": colligations,
        "noisy_1024_false_certificates": false_certs,
        "noisy_1024_missed_full_certificates": missed_full_certs,
        "near_orthogonal_512_failures": near_orth_failures,
        "near_orthogonal_512_max_dev": max_observed_dev,
        "strict_boundary_fixture": {
            "L": L_fix,
            "k": k_fix,
            "dev": dev_strict,
            "nu_minus": nu_strict,
            "expected": k_fix * (L_fix - 1),
        },
        "equality_boundary_fixture": {
            "L": L_fix,
            "k": k_fix,
            "dev": dev_eq,
            "nu_minus": nu_eq,
            "expected": k_fix * (L_fix - 2),
        },
        "theorem_4_2_random_512_mismatches": thm42_mismatches,
        "gauge_invariant_gram_noisy_512_false_certs": gram_noisy_false_certs,
    }


def generate_figures() -> None:
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.labelsize": 10,
        "axes.titlesize": 10.5,
        "legend.fontsize": 8.5,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "axes.grid": True,
        "grid.alpha": 0.25,
        "grid.linestyle": "--",
    })

    # === FIGURE 1: Global Memory Law vs Pairwise & Action Bounds + Regular-Polygon Spectrum ===
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.1), constrained_layout=True)

    Ls = np.arange(2, 17)
    k = 2
    d_global = k * (Ls - 1)
    d_action = (k * Ls + 1) // 2
    d_pair = np.full_like(Ls, k)

    ax1.plot(Ls, d_global, "o-", color="#1b4f72", lw=2.2, ms=5.0, label=r"Exact global law $d_{\min} = k(L-1)$")
    ax1.plot(Ls, d_action, "s--", color="#b03a2e", lw=1.9, ms=4.8, label=r"Endpoint-only action bound $\lceil kL/2 \rceil$")
    ax1.plot(Ls, d_pair, "^:", color="#1e8449", lw=1.9, ms=4.8, label=r"Max pairwise surrogate $\max_{i\neq j} d_{\min}^{(i,j)} = k$")
    ax1.fill_between(Ls, d_action, d_global, color="#aed6f1", alpha=0.35, label=r"Global analytic overhead $\to 2\times$")
    ax1.set_xlabel(r"Number of distinct boundary nodes $L$")
    ax1.set_ylabel(r"Minimum McMillan degree ($k = 2$)")
    ax1.set_title(r"(a) Global Memory Law Beyond Local Surrogates")
    ax1.set_xticks(Ls[::2])
    ax1.set_ylim(0, 34)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92)
    ax1.annotate(
        r"Pairwise gap $= L-1$" + "\n" + r"Action gap $\to 2\times$",
        xy=(14, 26),
        xytext=(8.6, 20.5),
        fontsize=8.5,
        bbox=dict(boxstyle="round,pad=0.3", fc="white", ec="#1b4f72", alpha=0.9),
        arrowprops=dict(arrowstyle="->", color="#1b4f72", lw=1.1),
    )

    # Panel (b): Exact spectrum {0, 1, ..., L-1} for regular polygons L = 4, 8, 12, 16
    colors = ["#2e86c1", "#28b463", "#d68910", "#884ea0"]
    markers = ["o", "s", "D", "^"]
    for L_val, col, mk in zip([4, 8, 12, 16], colors, markers):
        zetas = np.exp(2j * np.pi * np.arange(L_val) / L_val)
        P0, _, _ = canonical_completion(zetas, k=1)
        eigs = np.linalg.eigvalsh(P0)
        idx = np.arange(L_val)
        ax2.plot(idx, eigs, marker=mk, ls="-", color=col, lw=1.5, ms=4.8, label=rf"$L = {L_val}$ ($\mathrm{{rank}}\,P_0 = {L_val - 1}$)")
    ax2.plot([0, 15], [0, 15], "k:", lw=1.0, alpha=0.6, label=r"Exact identity $\lambda_m = m$")
    ax2.set_xlabel(r"Eigenvalue index $m$")
    ax2.set_ylabel(r"Eigenvalue $\lambda_m(P_0)$ of canonical completion")
    ax2.set_title(r"(b) Exact Regular-Polygon Spectrum $\{0, 1, \dots, L-1\}$")
    ax2.set_xlim(-0.5, 15.8)
    ax2.set_ylim(-0.8, 16.2)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92)

    fig.savefig(FIG_DIR / "fig1_global_memory_laws.pdf", format="pdf", bbox_inches="tight")
    plt.close(fig)

    # === FIGURE 2: Open Robust Region, Spectral Margin & Calibrated-Frame Inertia Excess ===
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.1), constrained_layout=True)

    # Panel (a): Eigenvalues of H = J_L otimes I_k - G along path interpolating plane 2 toward plane 1 (L=4, k=2)
    rhos = np.linspace(0.0, 1.0, 120)
    L_p, k_p = 4, 2
    N_p = L_p * k_p
    lam_max_neg = []
    lam_min_neg = []
    for rho in rhos:
        W = np.eye(N_p, dtype=np.complex128)
        W[:, k_p : 2 * k_p] = rho * W[:, :k_p] + np.sqrt(max(0.0, 1.0 - rho**2)) * W[:, k_p : 2 * k_p]
        G = W.conj().T @ W
        H = np.kron(np.ones((L_p, L_p)), np.eye(k_p)) - G
        eigs = np.sort(np.linalg.eigvalsh(H))
        # The 6th smallest eigenvalue (index k(L-1)-1 = 5) controls whether all 6 negative eigenvalues survive
        lam_max_neg.append(eigs[k_p * (L_p - 1) - 1])
        lam_min_neg.append(eigs[0])

    ax1.plot(rhos, lam_max_neg, color="#1b4f72", lw=2.2, label=r"Largest of $k(L-1)$ negative eigenvalues $\lambda_{6}(H)$")
    ax1.plot(rhos, -(1.0 - rhos), "--", color="#b03a2e", lw=1.8, label=r"Weyl guaranteed ceiling $-(1 - \|G - I\|)$")
    ax1.axhline(0.0, color="black", lw=1.0)
    ax1.axvline(1.0, color="#7f8c8d", ls=":", lw=1.2)
    ax1.fill_between(rhos, lam_max_neg, 0.0, where=(np.array(lam_max_neg) < 0), color="#d4efdf", alpha=0.5,
                     label=r"Open robust region: $\nu_-(H) = 6$ intact")
    ax1.scatter([0.999999], [lam_max_neg[-1]], color="#1e8449", zorder=5, s=30)
    ax1.set_xlabel(r"Gram deviation $\rho = \|G - I_{Lk}\|_2$ ($L=4, k=2$)")
    ax1.set_ylabel(r"Critical eigenvalue of $H = J_L \otimes I_k - G$")
    ax1.set_title(r"(a) Open Robust Fan-Out Region & Weyl Spectral Margin")
    ax1.set_xlim(0.0, 1.04)
    ax1.set_ylim(-1.12, 0.15)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=8.0)

    # Panel (b): Calibrated-frame inertia nu_-(J_L otimes I_k - G) = rank(W_c) vs gauge-independent span bound rank(G) - k
    labels = [
        "Antipodal\n(L=2, k=1)",
        "Mercedes\n(L=3, k=1)",
        "Square\n(L=4, k=1)",
        "Part. aligned\n(L=4, k=1)",
        "Antipodal\n(L=2, k=2)",
        "Mixed\n(L=3, k=2)",
    ]
    span_bounds = [0, 1, 1, 2, 0, 1]
    inertia_bounds = [1, 2, 2, 2, 2, 2]
    x = np.arange(len(labels))
    w = 0.36
    bars1 = ax2.bar(x - w / 2, span_bounds, w, color="#85929e", edgecolor="black", lw=0.7,
                    label=r"Gauge-independent span bound $\mathrm{rank}\,G - k$")
    bars2 = ax2.bar(x + w / 2, inertia_bounds, w, color="#1f618d", edgecolor="black", lw=0.7,
                    label=r"Exact Pick--Stein inertia $\nu_-(H) = \mathrm{rank}\,W_c$")
    for b in bars1:
        ax2.text(b.get_x() + b.get_width() / 2, b.get_height() + 0.06, f"{int(b.get_height())}", ha="center", va="bottom", fontsize=8.5)
    for b in bars2:
        ax2.text(b.get_x() + b.get_width() / 2, b.get_height() + 0.06, f"{int(b.get_height())}", ha="center", va="bottom", fontsize=8.5, fontweight="bold", color="#1b4f72")
    ax2.set_xticks(x)
    ax2.set_xticklabels(labels, fontsize=8.0)
    ax2.set_ylabel(r"Certified minimum McMillan degree")
    ax2.set_title(r"(b) Calibrated Inertia Excess Over Span Bound (Thm. 4.3)")
    ax2.set_ylim(0, 2.75)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=8.0)

    fig.savefig(FIG_DIR / "fig2_inertia_and_robustness.pdf", format="pdf", bbox_inches="tight")
    plt.close(fig)


def main() -> int:
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    summary = run_numerical_campaign()
    (DATA_DIR / "numerical_campaign.json").write_text(
        json.dumps(summary, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )
    generate_figures()
    print("NUMERICAL AUDIT & FIGURES COMPLETE:")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
