"""Complete verification test suite for ARR-2026-1WXCVX96S68GA9VK v2 (pytest -W error)."""
from __future__ import annotations

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src" / "python"))

import ast_zero_float_audit
import verify_zero_float
import numerical_audit_and_figures


def test_ast_zero_float_audit_passes():
    target = ROOT / "src" / "python" / "verify_zero_float.py"
    violations = ast_zero_float_audit.audit_file(target)
    assert violations == [], f"Zero-float violations: {violations}"


def test_exact_regular_polygons_sympy():
    res = verify_zero_float.verify_regular_polygon_exact((2, 3, 4, 5, 6))
    for L_str, info in res.items():
        L = int(L_str)
        assert info["spectrum"] == list(range(L))
        assert info["rank_P0"] == L - 1
        assert info["stein_residual_exact_zero"] is True


def test_exact_nonuniform_pythagorean_nodes_sympy():
    res = verify_zero_float.verify_nonuniform_pythagorean_nodes()
    assert res["stein_symbolic_exact_zero"] is True
    assert res["discriminant_nonzero"] is True
    assert res["lambda_min_strictly_negative_and_simple"] is True


def test_exact_inertia_centered_frame_theorem_sympy():
    res = verify_zero_float.verify_exact_inertia_centered_frame_theorem()
    assert res["antipodal_L2_k1"]["excess_over_span_bound"] == 1
    assert res["mercedes_benz_L3_k1"]["excess_over_span_bound"] == 1
    assert res["balanced_square_L4_k1"]["excess_over_span_bound"] == 1
    assert res["antipodal_L2_k2"]["excess_over_span_bound"] == 2
    assert res["partially_aligned_L4_k1"]["nu_minus"] == 2
    assert res["mixed_common_and_balanced_L3_k2"]["nu_minus"] == 2


def test_exact_minimal_rational_inner_witnesses_sympy():
    res = verify_zero_float.verify_exact_minimal_rational_inner_witnesses()
    assert res["L2_k1"]["degree"] == 1
    assert res["L2_k1"]["unitary_all_theta"] is True
    assert res["L4_k1"]["degree"] == 3
    assert res["L4_k1"]["unitary_all_theta"] is True
    assert res["L4_k1"]["interpolation_exact_all_4_nodes"] is True
    assert res["L4_k1"]["det_degree_exact"] == 3
    assert res["L4_k1"]["total_action_exact"] == "6*pi"


def test_deterministic_numerical_campaign_and_contract():
    res = numerical_audit_and_figures.run_numerical_campaign()
    assert res["regular_polygon_L2_to_24_max_spec_err"] < 2e-11
    assert res["arbitrary_384_max_stein_residual"] < 2e-10
    assert res["arbitrary_384_max_psd_violation"] < 2e-10
    assert res["arbitrary_384_rank_failures"] == 0
    for c in res["minimal_colligations"]:
        assert c["controllability_rank"] == c["exact_degree"]
        assert c["observability_rank"] == c["exact_degree"]
        assert c["colligation_unitarity_err"] < 3e-7
        assert c["max_interpolation_err"] < 3e-7
    assert res["noisy_1024_false_certificates"] == 0
    assert res["noisy_1024_missed_full_certificates"] == 0
    assert res["near_orthogonal_512_failures"] == 0
    assert res["strict_boundary_fixture"]["nu_minus"] == res["strict_boundary_fixture"]["expected"]
    assert res["equality_boundary_fixture"]["nu_minus"] == res["equality_boundary_fixture"]["expected"]
    assert res["theorem_4_2_random_512_mismatches"] == 0
    assert res["gauge_invariant_gram_noisy_512_false_certs"] == 0
