"""Adversarial negative-control suite (17 checks) for the exact rational verifier.

Author: Samuil Petkov.
Must pass with 100% rejection of every malformed/corrupted certificate under BOTH
`python -B` and `python -B -O` (optimization flag enabled).
"""
import ast
import copy
import json
import sys
import tempfile
from fractions import Fraction as Q
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import verify_all_theorems as V  # noqa: E402


def must_fail(name, fn):
    try:
        fn()
    except V.VerificationError as exc:
        print(f"  [PASS REJECT] {name}: {exc}")
        return
    raise RuntimeError(f"NEGATIVE CONTROL FAILED (unexpected pass): {name}")


def main():
    print(f"=== ADVERSARIAL NEGATIVE-CONTROL SUITE (__debug__={__debug__}) ===")

    # 1. Static AST audit: ZERO assert statements and ZERO float() calls in verify_all_theorems.py
    src_path = Path(V.__file__).resolve()
    tree = ast.parse(src_path.read_text(encoding="utf-8"))
    asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
    float_calls = [
        n for n in ast.walk(tree)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "float"
    ]
    if asserts:
        raise RuntimeError(f"Found {len(asserts)} assert statement(s) in {src_path}")
    if float_calls:
        raise RuntimeError(f"Found {len(float_calls)} float() call(s) in {src_path}")
    print("  [PASS AST]    0 assert statements and 0 float() calls in verify_all_theorems.py")

    cert = V.load_certificate()

    # 2. Maximally mixed I_9/9 bogus kernel-ray test (must reject even under -O!)
    I9_9 = [[Q(1, 9) if r == c else Q(0) for c in range(9)] for r in range(9)]
    U6 = V.parse_mat(cert["states"]["S_ico_68copy"]["U6"], 6, 3)
    V6 = V.parse_mat(cert["states"]["S_ico_68copy"]["V6"], 6, 3)
    must_fail(
        "Bogus I_9/9 state with alleged kernel rays",
        lambda: V.verify_6ray_witness("bogus", I9_9, U6, V6, [Q(0), Q(1), Q(1)], "A->B"),
    )

    # 3. Malformed rectangular matrix in ldlt_exact
    must_fail(
        "Malformed rectangular 2x3 matrix in ldlt_exact",
        lambda: V.ldlt_exact([[Q(1), Q(0), Q(0)], [Q(0), Q(1), Q(0)]], "rect"),
    )

    # 4. Asymmetric matrix in ldlt_exact
    must_fail(
        "Asymmetric 2x2 matrix in ldlt_exact",
        lambda: V.ldlt_exact([[Q(1), Q(1)], [Q(0), Q(1)]], "asym"),
    )

    # 5. Zero-diagonal nonzero-off-diagonal indefinite 3x3 matrix
    indef = [[Q(0), Q(1), Q(0)], [Q(1), Q(1), Q(0)], [Q(0), Q(0), Q(1)]]
    ok_ldl, _, _ = V.ldlt_exact(indef, "indef")
    ok_cp = V.charpoly_psd_3x3(indef, "indef")
    if ok_ldl or ok_cp:
        raise RuntimeError(f"Indefinite matrix accepted: ldl={ok_ldl}, cp={ok_cp}")
    print("  [PASS REJECT] Indefinite zero-pivot 3x3 matrix rejected by BOTH LDL^T and charpoly")

    # 6. JSON float token injection
    with tempfile.TemporaryDirectory() as td:
        p_float = Path(td) / "bad_float.json"
        p_float.write_text('{"x": 0.5}', encoding="utf-8")
        must_fail("JSON float token rejection", lambda: V.load_certificate(p_float))

        # 7. JSON NaN constant injection
        p_nan = Path(td) / "bad_nan.json"
        p_nan.write_text('{"x": NaN}', encoding="utf-8")
        must_fail("JSON NaN constant rejection", lambda: V.load_certificate(p_nan))

        # 8. Corrupted kernel ray U6[0]
        c_ray = copy.deepcopy(cert)
        c_ray["states"]["S_ico_68copy"]["U6"][0][1] = "1/1000"
        p_ray = Path(td) / "bad_ray.json"
        p_ray.write_text(json.dumps(c_ray), encoding="utf-8")
        must_fail("Corrupted kernel ray U6[0]", lambda: V.verify_all(p_ray, verbose=False))

        # 9. Corrupted non-violating witness vector psi_AB = [1, 0, 0]
        c_psi = copy.deepcopy(cert)
        c_psi["states"]["S_ico_68copy"]["psi_AB"] = ["1/1", "0/1", "0/1"]
        p_psi = Path(td) / "bad_psi.json"
        p_psi.write_text(json.dumps(c_psi), encoding="utf-8")
        must_fail("Non-violating witness vector psi_AB=[1,0,0]", lambda: V.verify_all(p_psi, verbose=False))

        # 10. Corrupted separating witness W_B (break M27 > 0)
        c_w1 = copy.deepcopy(cert)
        w00 = V.parse_q(c_w1["theorem4_nonext_witnesses"]["W_B"][0][0]) - Q(1)
        c_w1["theorem4_nonext_witnesses"]["W_B"][0][0] = f"{w00.numerator}/{w00.denominator}"
        p_w1 = Path(td) / "bad_w_pd.json"
        p_w1.write_text(json.dumps(c_w1), encoding="utf-8")
        must_fail("Corrupted separating witness W_B (breaks M27 > 0)", lambda: V.verify_all(p_w1, verbose=False))

        # 11. Corrupted separating witness W_B (break Tr(W rho) < 0)
        c_w2 = copy.deepcopy(cert)
        for i in range(9):
            v = V.parse_q(c_w2["theorem4_nonext_witnesses"]["W_B"][i][i]) + Q(1)
            c_w2["theorem4_nonext_witnesses"]["W_B"][i][i] = f"{v.numerator}/{v.denominator}"
        p_w2 = Path(td) / "bad_w_tr.json"
        p_w2.write_text(json.dumps(c_w2), encoding="utf-8")
        must_fail("Corrupted separating witness W_B (breaks Tr(W rho) < 0)", lambda: V.verify_all(p_w2, verbose=False))

        # 12. Corrupted 27x27 extension X_B_eps0: break swap symmetry J X J == X (preserving matrix symmetry)
        c_x1 = copy.deepcopy(cert)
        # Swap pair (0,1) vs (0,3) -> index (0*3+0)*3+1 = 1 vs (0*3+1)*3+0 = 3
        v11 = V.parse_q(c_x1["theorem5_noisy_extensions"]["X_B_eps0"][1][1]) + Q(1, 10**12)
        c_x1["theorem5_noisy_extensions"]["X_B_eps0"][1][1] = f"{v11.numerator}/{v11.denominator}"
        p_x1 = Path(td) / "bad_x_swap.json"
        p_x1.write_text(json.dumps(c_x1), encoding="utf-8")
        must_fail("Corrupted 27x27 X_B_eps0 (breaks swap symmetry)", lambda: V.verify_all(p_x1, verbose=False))

        # 13. Corrupted 27x27 extension X_B_eps0: break marginal Tr_3(X) == rho_eps0 (preserving swap symmetry)
        c_x2 = copy.deepcopy(cert)
        # Index (0,0,0) = 0 is swap-invariant; perturbing (0,0) preserves symmetry & swap symmetry but breaks marginal!
        v00 = V.parse_q(c_x2["theorem5_noisy_extensions"]["X_B_eps0"][0][0]) + Q(1, 10**9)
        c_x2["theorem5_noisy_extensions"]["X_B_eps0"][0][0] = f"{v00.numerator}/{v00.denominator}"
        p_x2 = Path(td) / "bad_x_marg.json"
        p_x2.write_text(json.dumps(c_x2), encoding="utf-8")
        must_fail("Corrupted 27x27 X_B_eps0 (breaks marginal Tr_3)", lambda: V.verify_all(p_x2, verbose=False))

        # 14. Corrupted 27x27 extension X_B_eps0: break PD (negative diagonal)
        c_x3 = copy.deepcopy(cert)
        c_x3["theorem5_noisy_extensions"]["X_B_eps0"][0][0] = "-1/100"
        p_x3 = Path(td) / "bad_x_pd.json"
        p_x3.write_text(json.dumps(c_x3), encoding="utf-8")
        must_fail("Corrupted 27x27 X_B_eps0 (breaks PD)", lambda: V.verify_all(p_x3, verbose=False))

        # 15. Corrupted Tiles_UPB exact 2-ext matrix Y_B
        c_t = copy.deepcopy(cert)
        c_t["theorem8_tiles_exact_2ext"]["Y_B"][0][0] = "1/10"
        p_t = Path(td) / "bad_tiles_y.json"
        p_t.write_text(json.dumps(c_t), encoding="utf-8")
        must_fail("Corrupted Tiles_UPB exact 2-ext Y_B", lambda: V.verify_all(p_t, verbose=False))

    # 16. Corrupted PT-invariance (nonsymmetric partial transpose)
    rho_bad_pt = [[Q(0)] * 9 for _ in range(9)]
    # |Phi_3^+><Phi_3^+| has non-PPT!
    for i in (0, 4, 8):
        for j in (0, 4, 8):
            rho_bad_pt[i][j] = Q(1, 3)
    must_fail(
        "Entangled non-PPT maximally entangled state rejected by verify_state_properties",
        lambda: V.verify_state_properties("Phi3+", rho_bad_pt, expected_rank=1, require_pt_inv=False),
    )

    # 17. Direct check of negative penalty boundary (Lambda < Lambda_min fails subset PSD)
    rho_444 = V.build_upb_from_rays(
        V.parse_mat(cert["states"]["UPB_14_11"]["U5"], 5, 3),
        V.parse_mat(cert["states"]["UPB_14_11"]["V5"], 5, 3),
    )
    G_120 = V.parse_mat(cert["states"]["S_ico_68copy"]["G_120"], 3, 3)
    rho_ico = V.apply_local_filter(rho_444, G_120, G_120)
    # Construct -H_S at worst triple (0, 1, 4) with Lambda = 8 < 8.9494... -> MUST FAIL BOTH LDL^T and charpoly!
    psi = [Q(0), Q(1), Q(1)]
    P_psi = [[psi[r] * psi[c] / Q(2) for c in range(3)] for r in range(3)]
    P_v = []
    for j in (0, 1, 4):
        v = V6[j]
        n2 = V.dot_q(v, v)
        P_v.append([[v[r] * v[c] / n2 for c in range(3)] for r in range(3)])
    neg_H_bad = [[Q(8) * sum((P_v[k][r][c] for k in range(3)), Q(0)) - P_psi[r][c] for c in range(3)] for r in range(3)]
    ok1, _, _ = V.ldlt_exact(neg_H_bad, "sub-threshold Lambda=8")
    ok2 = V.charpoly_psd_3x3(neg_H_bad, "sub-threshold Lambda=8")
    if ok1 or ok2:
        raise RuntimeError(f"Sub-threshold Lambda=8 unexpectedly passed: ldl={ok1}, cp={ok2}")
    print("  [PASS REJECT] Sub-threshold Lambda=8 at worst triple (0,1,4) rejected by BOTH LDL^T and charpoly")

    print("\nALL 17/17 ADVERSARIAL NEGATIVE CONTROLS PASSED!")


if __name__ == "__main__":
    main()
