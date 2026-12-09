"""Pytest suite for ARR-2026-7R7V1N2Y1K877A8T (v2) — runs under `pytest -W error` with zero floats."""
from __future__ import annotations

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import ast_zero_float_audit  # noqa: E402
import exact_verify  # noqa: E402


def test_ast_zero_float_audit() -> None:
    violations = ast_zero_float_audit.run_audit(ROOT)
    assert violations == [], f"Zero-float audit violations: {violations}"


def test_suite1_wedderburn_and_sparse() -> None:
    res = exact_verify.verify_suite1_wedderburn_and_sparse()
    assert res["sparse_purity"] == "7/9"
    assert res["sparse_det"] == "1/9"
    assert res["sparse_entropy_exact_match"] is True


def test_suite2_v1_benchmark_exact() -> None:
    res = exact_verify.verify_suite2_v1_benchmark_exact()
    assert res["E0_0"] == "15/8"
    assert res["E0_1"] == "-207/512"
    assert res["PR_eps2"] == "-405/64"
    assert res["Iw1_eps2"] == "9/2048"
    assert res["Iw2_eps4"] == "729/8388608"
    assert res["Haar_E_Iw1"] == "1/3"
    assert res["Haar_E_Iw2"] == "43/840"
    assert res["Haar_E_Isum"] == "323/840"


def test_suite3_zn_center_theorems() -> None:
    res = exact_verify.verify_suite3_zn_center_theorems()
    assert res["negative_cmi_verified_N"] == [2, 3, 4]
    assert res["double_bell_L5_shift"] == "2 ln 2"
    assert res["classical_L5_total_collapse"] == "2 ln 2 -> 0"


def test_suite4_ks_duality_exact() -> None:
    res = exact_verify.verify_suite4_ks_duality_exact()
    assert res["L2_gauss_phys_dim"] == 4
    assert res["exact_duality_match"] is True


def test_suite5_fibonacci_fusion_ladder() -> None:
    res = exact_verify.verify_suite5_fibonacci_fusion_ladder()
    assert res["cuts_verified"] == 15
    ranks = [item["rank"] for item in res["intervals"]]
    assert ranks == [2, 3, 4, 4, 4]


def test_suite6_petz_recovery_exact() -> None:
    res = exact_verify.verify_suite6_petz_recovery_exact()
    assert res["trivial_center_petz_fidelity"] == "1/2"
    assert res["exact_recovery_separation"] is True
