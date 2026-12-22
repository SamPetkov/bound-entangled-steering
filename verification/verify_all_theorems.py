"""Self-contained ZERO-FLOAT, ZERO-ASSERT, -O-safe exact rational verifier
(Python standard library ONLY: fractions, itertools, json, pathlib, sys)
for the 8-theorem two-qutrit bound-entangled steering and 2-extendibility package.

Author: Samuil Petkov.

Design invariants:
  1. ZERO `assert` statements anywhere: all checks raise `VerificationError`
     unconditionally, so `python -O` cannot bypass any check.
  2. ZERO `float` conversions anywhere (even for display: exact decimal
     truncations are computed via integer division).
  3. Strict JSON loader rejects all floating-point and NaN/Infinity tokens.
  4. Independent cross-check of 3x3 PSD via exact characteristic-polynomial
     Descartes sign rule alongside exact rational LDL^T.
  5. Pure stdlib univariate polynomial/rational-function arithmetic verifies
     Theorem 8 identically over Q(t) for the entire continuous family t > 0.
"""
import itertools
import json
import sys
from fractions import Fraction as Q
from pathlib import Path


class VerificationError(Exception):
    """Raised unconditionally whenever any exact mathematical check fails."""


def check(cond, msg):
    if not cond:
        raise VerificationError(msg)


def _reject_float(token):
    raise VerificationError(f"Floating-point token rejected in certificate JSON: {token!r}")


def _reject_constant(token):
    raise VerificationError(f"Non-finite constant token rejected in certificate JSON: {token!r}")


def parse_q(val):
    if isinstance(val, Q):
        return val
    if isinstance(val, int) and not isinstance(val, bool):
        return Q(val, 1)
    if isinstance(val, str):
        if "." in val or "e" in val or "E" in val:
            raise VerificationError(f"Decimal/float string rejected: {val!r}")
        if "/" in val:
            parts = val.split("/")
            check(len(parts) == 2, f"Malformed rational string: {val!r}")
            num, den = int(parts[0]), int(parts[1])
            check(den != 0, f"Zero denominator in {val!r}")
            return Q(num, den)
        return Q(int(val), 1)
    raise VerificationError(f"Unsupported rational encoding: {type(val).__name__}")


def parse_vec(v):
    check(isinstance(v, list) and len(v) > 0, "Expected non-empty vector")
    return [parse_q(x) for x in v]


def parse_mat(M, rows=None, cols=None):
    check(isinstance(M, list) and len(M) > 0, "Expected non-empty matrix")
    r_len = len(M)
    c_len = len(M[0]) if isinstance(M[0], list) else -1
    check(c_len > 0, "Expected non-empty matrix rows")
    for row in M:
        check(isinstance(row, list) and len(row) == c_len, "Ragged/malformed matrix")
    if rows is not None:
        check(r_len == rows, f"Expected {rows} rows, got {r_len}")
    if cols is not None:
        check(c_len == cols, f"Expected {cols} cols, got {c_len}")
    return [[parse_q(x) for x in row] for row in M]


def fmt_dec(q, digits=12):
    """Exact decimal truncation of Fraction q using integer arithmetic only (zero float)."""
    q = Q(q)
    sign = "-" if q < 0 else ""
    aq = -q if q < 0 else q
    scaled = (aq.numerator * (10 ** digits)) // aq.denominator
    int_part, frac_part = divmod(scaled, 10 ** digits)
    return f"{sign}{int_part}.{frac_part:0{digits}d}"


def ceil_q(q):
    """Exact integer ceiling of Fraction q using integer arithmetic only (zero float)."""
    q = Q(q)
    # In Python, // is floor division, so -(-n // d) is exact ceiling for d > 0.
    return -((-q.numerator) // q.denominator)


def dot_q(a, b):
    check(len(a) == len(b), "Vector length mismatch in dot_q")
    return sum((x * y for x, y in zip(a, b)), Q(0))


def mat_mul(A, B):
    m, k, n = len(A), len(B), len(B[0])
    check(len(A[0]) == k, "Matrix dimension mismatch in mat_mul")
    return [[sum((A[i][p] * B[p][j] for p in range(k)), Q(0)) for j in range(n)] for i in range(m)]


def mat_T(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def det3_q(a, b, c):
    return (
        a[0] * (b[1] * c[2] - b[2] * c[1])
        - a[1] * (b[0] * c[2] - b[2] * c[0])
        + a[2] * (b[0] * c[1] - b[1] * c[0])
    )


def inv3_q(M):
    check(len(M) == 3 and all(len(r) == 3 for r in M), "inv3_q requires 3x3 matrix")
    d = det3_q(M[0], M[1], M[2])
    check(d != 0, "Singular 3x3 matrix in inv3_q")
    cof = [[Q(0)] * 3 for _ in range(3)]
    for r in range(3):
        for c in range(3):
            rr = [i for i in range(3) if i != r]
            cc = [j for j in range(3) if j != c]
            minor = M[rr[0]][cc[0]] * M[rr[1]][cc[1]] - M[rr[0]][cc[1]] * M[rr[1]][cc[0]]
            cof[c][r] = ((-1) ** (r + c)) * minor / d
    return cof


def inv_mat(M):
    n = len(M)
    check(n > 0 and all(len(row) == n for row in M), "inv_mat requires square matrix")
    aug = [[Q(M[i][j]) for j in range(n)] + [Q(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = None
        for i in range(c, n):
            if aug[i][c] != 0:
                piv = i
                break
        check(piv is not None, "Singular matrix in inv_mat")
        aug[c], aug[piv] = aug[piv], aug[c]
        pv = aug[c][c]
        aug[c] = [x / pv for x in aug[c]]
        for i in range(n):
            if i != c and aug[i][c] != 0:
                fac = aug[i][c]
                aug[i] = [aug[i][j] - fac * aug[c][j] for j in range(2 * n)]
    return [row[n:] for row in aug]


def check_square_symmetric(M, label="matrix"):
    check(isinstance(M, list) and len(M) > 0, f"{label}: must be non-empty")
    n = len(M)
    for r in range(n):
        check(isinstance(M[r], list) and len(M[r]) == n, f"{label}: non-square row {r}")
    for i in range(n):
        for j in range(i + 1, n):
            check(M[i][j] == M[j][i], f"{label}: asymmetric at ({i},{j})")
    return n


def ldlt_exact(M, label="matrix"):
    """Exact rational LDL^T with unconditional shape & symmetry validation.
    Returns (is_psd, rank, min_pivot).
    """
    n = check_square_symmetric(M, label)
    A = [[Q(M[i][j]) for j in range(n)] for i in range(n)]
    pivots = []
    rank = 0
    for i in range(n):
        p = A[i][i]
        if p < 0:
            return False, rank, p
        if p == 0:
            if any(A[i][j] != 0 for j in range(i + 1, n)):
                return False, rank, Q(0)
            pivots.append(Q(0))
            continue
        rank += 1
        pivots.append(p)
        for j in range(i + 1, n):
            fac = A[j][i] / p
            for k in range(i + 1, n):
                A[j][k] -= fac * A[i][k]
            A[j][i] = Q(0)
    return True, rank, min(pivots)


def charpoly_psd_3x3(M, label="3x3 matrix"):
    """Independent exact PSD check for 3x3 real symmetric matrix via characteristic polynomial
    lambda^3 - c1*lambda^2 + c2*lambda - c3 = 0 (all real roots >= 0 iff c1,c2,c3 >= 0).
    """
    n = check_square_symmetric(M, label)
    check(n == 3, f"{label}: charpoly_psd_3x3 requires 3x3")
    c1 = M[0][0] + M[1][1] + M[2][2]
    m01 = M[0][0] * M[1][1] - M[0][1] * M[1][0]
    m02 = M[0][0] * M[2][2] - M[0][2] * M[2][0]
    m12 = M[1][1] * M[2][2] - M[1][2] * M[2][1]
    c2 = m01 + m02 + m12
    c3 = det3_q(M[0], M[1], M[2])
    return (c1 >= 0) and (c2 >= 0) and (c3 >= 0)


def rref_and_nullspace(M):
    m = len(M)
    check(m > 0 and len(M[0]) > 0, "Empty matrix in rref_and_nullspace")
    n = len(M[0])
    A = [[Q(M[i][j]) for j in range(n)] for i in range(m)]
    pivots = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [A[i][j] - fac * A[r][j] for j in range(n)]
        pivots.append(c)
        r += 1
    piv_set = set(pivots)
    free_cols = [c for c in range(n) if c not in piv_set]
    null_basis = []
    for fc in free_cols:
        v = [Q(0)] * n
        v[fc] = Q(1)
        for row_i, pc in enumerate(pivots):
            v[pc] = -A[row_i][fc]
        null_basis.append(v)
    return A, pivots, free_cols, null_basis


def det_mod_p(M, p):
    n = len(M)
    check(n > 0 and all(len(row) == n for row in M), "det_mod_p requires square matrix")
    A = []
    for i in range(n):
        row = []
        for j in range(n):
            q = Q(M[i][j])
            check(q.denominator % p != 0, f"Denominator divisible by p={p}")
            row.append((q.numerator * pow(q.denominator, p - 2, p)) % p)
        A.append(row)
    det = 1
    for c in range(n):
        piv = None
        for i in range(c, n):
            if A[i][c] % p != 0:
                piv = i
                break
        if piv is None:
            return 0
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            det = (-det) % p
        pv = A[c][c] % p
        det = (det * pv) % p
        inv_pv = pow(pv, p - 2, p)
        for i in range(c + 1, n):
            fac = (A[i][c] * inv_pv) % p
            if fac:
                for j in range(c, n):
                    A[i][j] = (A[i][j] - fac * A[c][j]) % p
    return det


def swap_AB(rho):
    return [
        [rho[b1 * 3 + a1][b2 * 3 + a2] for a2 in range(3) for b2 in range(3)]
        for a1 in range(3)
        for b1 in range(3)
    ]


def partial_transpose_B(rho):
    return [
        [rho[a1 * 3 + b2][a2 * 3 + b1] for a2 in range(3) for b2 in range(3)]
        for a1 in range(3)
        for b1 in range(3)
    ]


def tr3_of_27(X):
    check(len(X) == 27 and all(len(r) == 27 for r in X), "tr3_of_27 requires 27x27 matrix")
    out = [[Q(0)] * 9 for _ in range(9)]
    for a1 in range(3):
        for b1 in range(3):
            u = a1 * 3 + b1
            for a2 in range(3):
                for b2 in range(3):
                    w = a2 * 3 + b2
                    out[u][w] = sum((X[u * 3 + k][w * 3 + k] for k in range(3)), Q(0))
    return out


def is_swap_BBp_symmetric(X):
    check(len(X) == 27 and all(len(r) == 27 for r in X), "Expected 27x27 matrix")
    for a1 in range(3):
        for b1 in range(3):
            for c1 in range(3):
                r1 = (a1 * 3 + b1) * 3 + c1
                r2 = (a1 * 3 + c1) * 3 + b1
                for a2 in range(3):
                    for b2 in range(3):
                        for c2 in range(3):
                            k1 = (a2 * 3 + b2) * 3 + c2
                            k2 = (a2 * 3 + c2) * 3 + b2
                            if X[r1][k1] != X[r2][k2]:
                                return False
    return True


def build_upb_from_rays(U5, V5):
    rho = [[Q(1 if i == j else 0) for j in range(9)] for i in range(9)]
    for u, v in zip(U5, V5):
        uv = [u[a] * v[b] for a in range(3) for b in range(3)]
        n2 = dot_q(uv, uv)
        check(n2 > 0, "Zero product ray in UPB")
        for i in range(9):
            for j in range(9):
                rho[i][j] -= uv[i] * uv[j] / n2
    return [[rho[i][j] / Q(4) for j in range(9)] for i in range(9)]


def apply_local_filter(rho, GA, GB):
    G = [
        [GA[a1][a2] * GB[b1][b2] for a2 in range(3) for b2 in range(3)]
        for a1 in range(3)
        for b1 in range(3)
    ]
    out = mat_mul(mat_mul(G, rho), mat_T(G))
    tr = sum((out[i][i] for i in range(9)), Q(0))
    check(tr > 0, "Zero trace after local filter")
    return [[out[i][j] / tr for j in range(9)] for i in range(9)]


def verify_state_properties(name, rho, expected_rank=4, require_pt_inv=True):
    check(len(rho) == 9 and all(len(r) == 9 for r in rho), f"{name}: must be 9x9")
    tr = sum((rho[i][i] for i in range(9)), Q(0))
    check(tr == Q(1), f"{name}: trace={tr} != 1")
    ok, rk, _ = ldlt_exact(rho, f"{name} rho")
    check(ok, f"{name}: not PSD")
    if expected_rank is not None:
        check(rk == expected_rank, f"{name}: rank={rk} != {expected_rank}")
    rho_pt = partial_transpose_B(rho)
    if require_pt_inv:
        check(rho_pt == rho, f"{name}: not PT-invariant")
    else:
        ok_pt, _, _ = ldlt_exact(rho_pt, f"{name} rho^TB")
        check(ok_pt, f"{name}: not PPT")
    return rk


def verify_6ray_witness(name, rho, U6, V6, psi, direction="A->B"):
    """Exact verification of Theorems 1-3 for a 6-kernel-ray state."""
    check(direction in ("A->B", "B->A"), f"Invalid direction: {direction}")
    check(len(U6) == 6 and len(V6) == 6, f"{name}: requires 6 rays on each side")
    if direction == "A->B":
        rho_use, rays_A, rays_B = rho, U6, V6
    else:
        rho_use, rays_A, rays_B = swap_AB(rho), V6, U6

    # 1. All 6 kernel equations <u_j, v_j | rho | u_j, v_j> == 0
    for j in range(6):
        check(dot_q(rays_A[j], rays_A[j]) > 0, f"{name} ({direction}): zero A-ray {j}")
        check(dot_q(rays_B[j], rays_B[j]) > 0, f"{name} ({direction}): zero B-ray {j}")
        uv = [rays_A[j][a] * rays_B[j][b] for a in range(3) for b in range(3)]
        val = sum((uv[r] * rho_use[r][c] * uv[c] for r in range(9) for c in range(9)), Q(0))
        check(val == Q(0), f"{name} ({direction}): ray {j} not in kernel (val={val})")

    # 2. General position on all 20 triples on BOTH sides
    for trip in itertools.combinations(range(6), 3):
        check(det3_q(rays_A[trip[0]], rays_A[trip[1]], rays_A[trip[2]]) != 0, f"{name}: A-triple {trip} coplanar")
        check(det3_q(rays_B[trip[0]], rays_B[trip[1]], rays_B[trip[2]]) != 0, f"{name}: B-triple {trip} coplanar")

    # 3. Steered states Sigma_j = Tr_A[(P_{u_j} x I_3) rho] with P_z = z z^T / (z^T z)
    rhoB = [[sum((rho_use[a * 3 + b1][a * 3 + b2] for a in range(3)), Q(0)) for b2 in range(3)] for b1 in range(3)]
    Sigmas = []
    for j in range(6):
        u = rays_A[j]
        n2 = dot_q(u, u)
        S = [
            [
                sum((u[a1] * u[a2] * rho_use[a1 * 3 + b1][a2 * 3 + b2] for a1 in range(3) for a2 in range(3)), Q(0))
                / n2
                for b2 in range(3)
            ]
            for b1 in range(3)
        ]
        # Double-check <v_j | Sigma_j | v_j> == 0
        v = rays_B[j]
        vSv = sum((v[r] * S[r][c] * v[c] for r in range(3) for c in range(3)), Q(0))
        check(vSv == Q(0), f"{name} ({direction}): <v_{j}|Sigma_{j}|v_{j}> != 0")
        Sigmas.append(S)

    # 4. Exact violation W_6ray = <psi| (sum Sigma_j - 2 rhoB) |psi> / (psi^T psi)
    psi_q = [Q(x) for x in psi]
    psi_n2 = dot_q(psi_q, psi_q)
    check(psi_n2 > 0, f"{name} ({direction}): zero witness vector psi")
    D_mat = [[sum((Sigmas[j][r][c] for j in range(6)), Q(0)) - Q(2) * rhoB[r][c] for c in range(3)] for r in range(3)]
    viol = sum((psi_q[r] * D_mat[r][c] * psi_q[c] for r in range(3) for c in range(3)), Q(0)) / psi_n2
    check(viol > Q(0), f"{name} ({direction}): witness violation is not strictly positive (viol={viol})")

    # 5. Exact Schur-complement optimal penalty Lambda_min over all |S| >= 3
    P_v = []
    for j in range(6):
        v = rays_B[j]
        nv2 = dot_q(v, v)
        P_v.append([[v[r] * v[c] / nv2 for c in range(3)] for r in range(3)])
    P_psi = [[psi_q[r] * psi_q[c] / psi_n2 for c in range(3)] for r in range(3)]

    lam_min = Q(0)
    worst_S = None
    for k in range(3, 7):
        for S_idx in itertools.combinations(range(6), k):
            VS = [[sum((P_v[j][r][c] for j in S_idx), Q(0)) for c in range(3)] for r in range(3)]
            VS_inv = inv3_q(VS)
            val = Q(k - 2) * sum((psi_q[r] * VS_inv[r][c] * psi_q[c] for r in range(3) for c in range(3)), Q(0)) / psi_n2
            if val > lam_min:
                lam_min = val
                worst_S = S_idx

    lam_int = ceil_q(lam_min)
    check(Q(lam_int) >= lam_min and Q(lam_int - 1) < lam_min, "Exact integer ceiling failed")

    # 6. Verify ALL 64 deterministic subsets -H_S >= 0 for BOTH lam_min and lam_int
    #    using BOTH exact LDL^T AND independent characteristic-polynomial PSD check!
    for lam_label, lam_val in [("opt", lam_min), ("int", Q(lam_int))]:
        for mask in range(64):
            S_idx = [j for j in range(6) if (mask >> j) & 1]
            k = len(S_idx)
            neg_H = [
                [
                    lam_val * sum((P_v[j][r][c] for j in S_idx), Q(0)) - Q(k - 2) * P_psi[r][c]
                    for c in range(3)
                ]
                for r in range(3)
            ]
            ok_ldl, _, _ = ldlt_exact(neg_H, f"{name} {direction} {lam_label} mask={mask}")
            ok_cp = charpoly_psd_3x3(neg_H, f"{name} {direction} {lam_label} mask={mask}")
            check(ok_ldl and ok_cp, f"{name} ({direction}) {lam_label}: -H_S failed PSD at subset {S_idx}")

    # 7. Exact white-noise formula: W(I_9/9) == -2/3 * Lambda
    #    (For rho = I_9/9, rhoB = I_3/3, Sigma_j = I_3/9, Tr(P_psi Sigma_j) = 1/9,
    #     sum_j 1/9 - 2*(1/3) = 0, and sum_j Tr(P_{v_j} Sigma_j) = 6/9 = 2/3.)
    eps_max_opt = viol / (viol + Q(2, 3) * lam_min)
    eps_max_int = viol / (viol + Q(2, 3) * Q(lam_int))
    check(eps_max_opt > Q(0) and eps_max_int > Q(0), "Non-positive white-noise tolerance")
    return {
        "viol": viol,
        "lam_min": lam_min,
        "lam_int": lam_int,
        "worst_S": worst_S,
        "eps_max_opt": eps_max_opt,
        "eps_max_int": eps_max_int,
    }


def verify_non_2ext(name, rho, rows_7x7=None, expected_det1009=None, witness_W=None, eps_witness=None):
    """Exact verification of Theorem 4 (rank-6 vs rank-7, rank-9 vs rank-10, mod-1009 det, and separating witness)."""
    _, _, _, ker_rho = rref_and_nullspace(rho)
    check(len(ker_rho) == 5, f"{name}: expected 5D kernel, got {len(ker_rho)}")
    rows_con = []
    for cvec in ker_rho:
        for bp in range(3):
            r1 = [Q(0)] * 27
            r2 = [Q(0)] * 27
            for a in range(3):
                for b in range(3):
                    val = cvec[a * 3 + b]
                    r1[(a * 3 + b) * 3 + bp] = val
                    r2[(a * 3 + bp) * 3 + b] = val
            rows_con.append(r1)
            rows_con.append(r2)
    _, _, free_D, D_cols = rref_and_nullspace(rows_con)
    check(len(D_cols) == 3, f"{name}: expected dim(D)=3, got {len(D_cols)}")
    # Check swap symmetry of all basis vectors in D
    for idx, d in enumerate(D_cols):
        for a in range(3):
            for b1 in range(3):
                for b2 in range(3):
                    check(
                        d[(a * 3 + b1) * 3 + b2] == d[(a * 3 + b2) * 3 + b1],
                        f"{name}: D basis vector {idx} not swap-symmetric",
                    )

    # Symmetric 6-column marginal matrix Z (order 0 <= j <= i < 3)
    Z_cols = []
    for i in range(3):
        for j in range(i + 1):
            di, dj = D_cols[i], D_cols[j]
            Xij = [[di[r] * dj[c] + dj[r] * di[c] for c in range(27)] for r in range(27)]
            Tij = tr3_of_27(Xij)
            Z_cols.append([Tij[r][c] for r in range(9) for c in range(9)])
    Z = mat_T(Z_cols)
    x_vec = [rho[r][c] for r in range(9) for c in range(9)]
    Z_aug = [Z[r] + [x_vec[r]] for r in range(81)]
    _, pivZ, _, _ = rref_and_nullspace(Z)
    _, pivZa, _, _ = rref_and_nullspace(Z_aug)
    check(len(pivZ) == 6 and len(pivZa) == 7, f"{name}: expected ranks (6,7), got ({len(pivZ)},{len(pivZa)})")

    # Full 9-column (nonsymmetric Y) check
    Z9_cols = []
    for i in range(3):
        for j in range(3):
            di, dj = D_cols[i], D_cols[j]
            Xij = [[di[r] * dj[c] for c in range(27)] for r in range(27)]
            Tij = tr3_of_27(Xij)
            Z9_cols.append([Tij[r][c] for r in range(9) for c in range(9)])
    Z9 = mat_T(Z9_cols)
    Z9_aug = [Z9[r] + [x_vec[r]] for r in range(81)]
    _, pivZ9, _, _ = rref_and_nullspace(Z9)
    _, pivZ9a, _, _ = rref_and_nullspace(Z9_aug)
    check(len(pivZ9) == 9 and len(pivZ9a) == 10, f"{name}: expected 9-var ranks (9,10), got ({len(pivZ9)},{len(pivZ9a)})")

    det_val = None
    if rows_7x7 is not None:
        check(free_D == [24, 25, 26], f"{name}: expected free coords [24,25,26], got {free_D}")
        sub7 = [Z_aug[r] for r in rows_7x7]
        det_val = det_mod_p(sub7, 1009)
        check(det_val != 0, f"{name}: mod-1009 determinant vanished")
        if expected_det1009 is not None:
            check(det_val == expected_det1009, f"{name}: det_mod_1009={det_val} != {expected_det1009}")

    trWx = None
    trWeps = None
    if witness_W is not None:
        check_square_symmetric(witness_W, f"{name} separating witness W")
        check(len(witness_W) == 9, f"{name}: witness W must be 9x9")
        # Build M27 = W x I_3 + J (W x I_3) J
        M27 = [[Q(0)] * 27 for _ in range(27)]
        for a1 in range(3):
            for b1 in range(3):
                for c1 in range(3):
                    r = (a1 * 3 + b1) * 3 + c1
                    for a2 in range(3):
                        for b2 in range(3):
                            for c2 in range(3):
                                c = (a2 * 3 + b2) * 3 + c2
                                val = Q(0)
                                if c1 == c2:
                                    val += witness_W[a1 * 3 + b1][a2 * 3 + b2]
                                if b1 == b2:
                                    val += witness_W[a1 * 3 + c1][a2 * 3 + c2]
                                M27[r][c] = val
        okM, rkM, mpM = ldlt_exact(M27, f"{name} M27")
        check(okM and rkM == 27 and mpM > Q(0), f"{name}: M27 failed strict PD (ok={okM}, rk={rkM}, mp={fmt_dec(mpM, 12)})")
        trWx = sum((witness_W[r][c] * rho[r][c] for r in range(9) for c in range(9)), Q(0))
        check(trWx < Q(0), f"{name}: Tr(W rho)={trWx} not < 0")
        if eps_witness is not None:
            trWI = sum((witness_W[r][r] for r in range(9)), Q(0)) / Q(9)
            trWeps = (Q(1) - eps_witness) * trWx + eps_witness * trWI
            check(trWeps < Q(0), f"{name}: Tr(W rho_eps)={trWeps} not < 0 at eps={eps_witness}")

    return {"free_D": free_D, "det_mod_1009": det_val, "trWx": trWx, "trWeps": trWeps}


def verify_noisy_2ext(name, rho_target, X_ext):
    """Exact verification of Theorem 5: 27x27 strictly PD symmetric 2-extension."""
    check(len(X_ext) == 27 and all(len(r) == 27 for r in X_ext), f"{name}: X_ext must be 27x27")
    ok, rk, mp = ldlt_exact(X_ext, f"{name} X_ext")
    check(ok and rk == 27 and mp > Q(0), f"{name}: X_ext not strictly PD (ok={ok}, rk={rk}, mp={fmt_dec(mp, 12)})")
    check(is_swap_BBp_symmetric(X_ext), f"{name}: X_ext not swap-symmetric J X J == X")
    marg = tr3_of_27(X_ext)
    check(marg == rho_target, f"{name}: Tr_3(X_ext) != rho_target")
    return mp


def verify_theorems_6_and_7(name, rho, u0, v0, U_perp, V_perp, expected_det_num=None):
    """Exact verification of Theorem 6 (rank-1 real obstruction + rank-3 real POVM counterexample)
    and Theorem 7 (all 4 complex rank-1 face projectors AND both real rank-2 face effects at eta=48829/51529).
    """
    u0_n2, v0_n2 = dot_q(u0, u0), dot_q(v0, v0)
    up_n2 = [dot_q(e, e) for e in U_perp]
    vp_n2 = [dot_q(p, p) for p in V_perp]
    check(dot_q(u0, U_perp[0]) == 0 and dot_q(u0, U_perp[1]) == 0 and dot_q(U_perp[0], U_perp[1]) == 0, f"{name}: U_perp not orthogonal")
    check(dot_q(v0, V_perp[0]) == 0 and dot_q(v0, V_perp[1]) == 0 and dot_q(V_perp[0], V_perp[1]) == 0, f"{name}: V_perp not orthogonal")
    # Ensure equal normalization on U_perp so |e1> +/- i|e2> is exact!
    check(up_n2[0] == up_n2[1], f"{name}: U_perp vectors must have equal squared norm")

    def mel(ua, vb, uc, vd):
        return sum(
            (ua[a1] * vb[b1] * rho[a1 * 3 + b1][a2 * 3 + b2] * uc[a2] * vd[b2]
             for a1 in range(3) for b1 in range(3) for a2 in range(3) for b2 in range(3)),
            Q(0),
        )

    check(mel(u0, v0, u0, v0) == Q(0), f"{name}: |u0,v0> not in kernel")
    for r in range(2):
        for b in range(2):
            check(mel(U_perp[r], v0, u0, V_perp[b]) == Q(0), f"{name}: O(delta) cross term nonzero")

    B0 = [[mel(U_perp[r], v0, U_perp[c], v0) / (v0_n2 * up_n2[0]) for c in range(2)] for r in range(2)]
    F_list = []
    for b in range(2):
        Fb = [[mel(U_perp[r], v0, U_perp[c], V_perp[b]) / (v0_n2 * up_n2[0]) for c in range(2)] for r in range(2)]
        check(Fb[0][1] == Fb[1][0], f"{name}: F_{b+1} not symmetric")
        F_list.append(Fb)

    T = B0[0][0] + B0[1][1]
    check(T > Q(0), f"{name}: T <= 0")
    G_list = []
    for b in range(2):
        Fb = F_list[b]
        tb = Fb[0][0] + Fb[1][1]
        Gb = [[Fb[r][c] - (tb / T) * B0[r][c] for c in range(2)] for r in range(2)]
        check(Gb[0][0] + Gb[1][1] == Q(0), f"{name}: G_{b+1} not traceless")
        check(Gb[0][1] == Gb[1][0], f"{name}: G_{b+1} not symmetric")
        G_list.append(Gb)

    # Note: F_b above omitted 1/sqrt(v0_n2 * vp_n2[b]) scaling; det_num scales by 1/(v0_n2 * sqrt(vp_n2[0]*vp_n2[1]))
    # Match exact convention of verify_all_theorems: B0 had /v0_n2, Fb had /1, so det_num_scaled matches the normalized determinant convention.
    det_num = G_list[0][0][0] * G_list[1][0][1] - G_list[0][0][1] * G_list[1][0][0]
    check(det_num != Q(0), f"{name}: G1, G2 linearly dependent!")
    if expected_det_num is not None:
        check(det_num == expected_det_num, f"{name}: det_num={det_num} != expected {expected_det_num}")

    # Linear map L_chi(M) = (1/eta)*L_rho(M) - ((1-eta)/(3*eta))*Tr(M)*rhoB
    rhoB = [[sum((rho[a * 3 + b1][a * 3 + b2] for a in range(3)), Q(0)) for b2 in range(3)] for b1 in range(3)]
    eta_q = Q(48829, 51529)
    check(Q(223 * 223 + 2 * 30 * 30) == Q(227 * 227) and Q(227 * 227) == Q(51529), "Pythagorean identity failed")
    check(Q(1) - Q(2700, 51529) == eta_q, "eta identity failed")

    def L_rho_real(M):
        return [
            [
                sum((M[a2][a1] * rho[a1 * 3 + b1][a2 * 3 + b2] for a1 in range(3) for a2 in range(3)), Q(0))
                for b2 in range(3)
            ]
            for b1 in range(3)
        ]

    def L_chi_real(M):
        Lr = L_rho_real(M)
        trM = M[0][0] + M[1][1] + M[2][2]
        return [
            [(Lr[r][c] - ((Q(1) - eta_q) / Q(3)) * trM * rhoB[r][c]) / eta_q for c in range(3)]
            for r in range(3)
        ]

    # Theorem 6 Counterexample (i): rank-3 real binary POVM M = eta P_{u0} + ((1-eta)/3) I_3
    Pu0 = [[u0[r] * u0[c] / u0_n2 for c in range(3)] for r in range(3)]
    M_rk3 = [[eta_q * Pu0[r][c] + ((Q(1) - eta_q) / Q(3) if r == c else Q(0)) for c in range(3)] for r in range(3)]
    I_minus_M = [[(Q(1) if r == c else Q(0)) - M_rk3[r][c] for c in range(3)] for r in range(3)]
    okM, rkM, mpM = ldlt_exact(M_rk3, f"{name} M_rk3")
    okIM, rkIM, mpIM = ldlt_exact(I_minus_M, f"{name} I-M_rk3")
    check(okM and rkM == 3 and mpM > Q(0) and okIM and rkIM == 3 and mpIM > Q(0), f"{name}: M_rk3 not 0 < M < I")
    LM = L_chi_real(M_rk3)
    Lrho_Pu0 = L_rho_real(Pu0)
    check(LM == Lrho_Pu0, f"{name}: L_chi(M_rk3) != L_rho(P_u0)")
    okLM, _, _ = ldlt_exact(LM, f"{name} L_chi(M_rk3)")
    okLIM, _, _ = ldlt_exact(L_chi_real(I_minus_M), f"{name} L_chi(I-M_rk3)")
    check(okLM and okLIM, f"{name}: L_chi(M_rk3) or L_chi(I-M_rk3) failed PSD")
    # Spectral component P_{u0} gives strictly negative expectation on |v0>:
    LPu0 = L_chi_real(Pu0)
    v0_exp = sum((v0[r] * LPu0[r][c] * v0[c] for r in range(3) for c in range(3)), Q(0)) / v0_n2
    check(v0_exp == -((Q(1) - eta_q) / (Q(3) * eta_q)) * T and v0_exp < Q(0), f"{name}: negative spectral check failed")

    # Theorem 7: ALL 4 complex rank-1 projectors w_{s1, s2} = (223*u0 + 30*s1*e1 + 30*s2*i*e2)/227
    #            AND BOTH real rank-2 effects F_+ = Re(w_{+,+} w_{+,+}^dag), F_- = Re(w_{-,+} w_{-,+}^dag)!
    # Note: u0 and U_perp[0], U_perp[1] all have squared norm 1 here (u0_n2=1, up_n2=1).
    check(u0_n2 == Q(1) and up_n2[0] == Q(1), f"{name}: orthonormal u0, U_perp expected for exact 223/227 check")
    avg_re = [[Q(0)] * 3 for _ in range(3)]
    avg_im = [[Q(0)] * 3 for _ in range(3)]
    F_real_list = []

    for s1, s2 in [(1, 1), (1, -1), (-1, 1), (-1, -1)]:
        w_re = [(Q(223) * u0[k] + Q(30 * s1) * U_perp[0][k]) / Q(227) for k in range(3)]
        w_im = [(Q(30 * s2) * U_perp[1][k]) / Q(227) for k in range(3)]
        n2_w = dot_q(w_re, w_re) + dot_q(w_im, w_im)
        check(n2_w == Q(1), f"{name}: complex w not unit norm")
        # M = w w^dag: M_re[i][j] = w_re[i]*w_re[j] + w_im[i]*w_im[j], M_im[i][j] = w_im[i]*w_re[j] - w_re[i]*w_im[j]
        M_re = [[w_re[i] * w_re[j] + w_im[i] * w_im[j] for j in range(3)] for i in range(3)]
        M_im = [[w_im[i] * w_re[j] - w_re[i] * w_im[j] for j in range(3)] for i in range(3)]
        for i in range(3):
            for j in range(3):
                avg_re[i][j] += M_re[i][j] / Q(4)
                avg_im[i][j] += M_im[i][j] / Q(4)
        # Steered state S = L_chi(M): since rho is real symmetric with rho^{T_A}=rho^{T_B}=rho,
        # Tr_A[(M x I) rho] uses M^T = M_re - i M_im -> check S_im!
        S_re = L_chi_real(M_re)
        S_im = [
            [
                sum((-M_im[a1][a2] * rho[a1 * 3 + b1][a2 * 3 + b2] for a1 in range(3) for a2 in range(3)), Q(0)) / eta_q
                for b2 in range(3)
            ]
            for b1 in range(3)
        ]
        # Verify S_im == 0 identically (consequence of rho^{T_A} == rho!)
        check(all(S_im[r][c] == Q(0) for r in range(3) for c in range(3)), f"{name}: expected L_chi(M_im)==0 by rho^TA=rho")
        # Verify S |v0> == 0
        for r in range(3):
            check(sum((S_re[r][c] * v0[c] for c in range(3)), Q(0)) == Q(0), f"{name}: S|v0> != 0")
        # 6x6 realification of S and rhoB - S
        S6 = [[Q(0)] * 6 for _ in range(6)]
        R6 = [[Q(0)] * 6 for _ in range(6)]
        for r in range(3):
            for c in range(3):
                S6[r][c] = S_re[r][c]
                S6[r + 3][c + 3] = S_re[r][c]
                S6[r][c + 3] = -S_im[r][c]
                S6[r + 3][c] = S_im[r][c]
                R6[r][c] = rhoB[r][c] - S_re[r][c]
                R6[r + 3][c + 3] = rhoB[r][c] - S_re[r][c]
                R6[r][c + 3] = S_im[r][c]
                R6[r + 3][c] = -S_im[r][c]
        okS6, rkS6, _ = ldlt_exact(S6, f"{name} S6 ({s1},{s2})")
        okR6, rkR6, _ = ldlt_exact(R6, f"{name} R6 ({s1},{s2})")
        check(okS6 and rkS6 == 4, f"{name}: S6 failed PSD/rank4 ({okS6}, rk={rkS6})")
        check(okR6 and rkR6 == 6, f"{name}: rhoB-S failed PSD/rank6 ({okR6}, rk={rkR6})")
        if s2 == 1:
            F_real_list.append((s1, M_re, S_re))

    # Verify average of 4 complex rank-1 projectors == Phi_eta(P_{u0})
    check(avg_re == M_rk3 and all(avg_im[r][c] == Q(0) for r in range(3) for c in range(3)), f"{name}: 4-projector average != Phi_eta(P_u0)")

    # Verify BOTH real rank-2 effects F_+ and F_-!
    F_plus, F_minus = F_real_list[0][1], F_real_list[1][1]
    avg_F = [[(F_plus[r][c] + F_minus[r][c]) / Q(2) for c in range(3)] for r in range(3)]
    check(avg_F == M_rk3, f"{name}: (F_+ + F_-)/2 != Phi_eta(P_u0)")
    for sign_tag, F_eff, S_from_c in F_real_list:
        okF, rkF, _ = ldlt_exact(F_eff, f"{name} F_{sign_tag}")
        IF_eff = [[(Q(1) if r == c else Q(0)) - F_eff[r][c] for c in range(3)] for r in range(3)]
        okIF, _, _ = ldlt_exact(IF_eff, f"{name} I-F_{sign_tag}")
        check(okF and rkF == 2 and okIF, f"{name}: F_{sign_tag} not valid rank-2 effect (ok={okF}, rk={rkF})")
        LF = L_chi_real(F_eff)
        check(LF == S_from_c, f"{name}: L_chi(F_{sign_tag}) != L_chi(P_w)")
        okLF, rkLF, _ = ldlt_exact(LF, f"{name} L_chi(F_{sign_tag})")
        okRF, rkRF, _ = ldlt_exact([[rhoB[r][c] - LF[r][c] for c in range(3)] for r in range(3)], f"{name} rhoB-L_chi(F_{sign_tag})")
        check(okLF and rkLF == 2 and okRF and rkRF == 3, f"{name}: real rank-2 output ranks wrong")
        for r in range(3):
            check(sum((LF[r][c] * v0[c] for c in range(3)), Q(0)) == Q(0), f"{name}: L_chi(F_{sign_tag})|v0> != 0")

    return det_num


def verify_theorem6_antisymmetric_counterexample():
    """Exact verification of Theorem 6 Counterexample (ii): real PPT state with antisymmetric F_1."""
    # rho_4 = (I_4 + (1/2) J_2 x J_2) / 4 embedded on span(e1,e2) x span(e0,e1) inside C^3 x C^3.
    c = Q(1, 2)
    J2 = [[Q(0), Q(1)], [Q(-1), Q(0)]]
    rho = [[Q(0)] * 9 for _ in range(9)]
    for ia in range(2):
        for ib in range(2):
            for ja in range(2):
                for jb in range(2):
                    r = (ia + 1) * 3 + ib
                    k = (ja + 1) * 3 + jb
                    val = (Q(1) if (ia == ja and ib == jb) else Q(0)) + c * J2[ia][ja] * J2[ib][jb]
                    rho[r][k] = val / Q(4)
    verify_state_properties("Antisym_PPT_ce", rho, expected_rank=4, require_pt_inv=False)
    # u0 = e0, v0 = e0 -> <u0,v0|rho|u0,v0> == 0
    check(rho[0][0] == Q(0), "Antisym counterexample: |e0,e0> not in kernel")
    # B0[r,c] = <e_{r+1}, e0 | rho | e_{c+1}, e0> -> (1/4) I_2, T = 1/2
    B0 = [[rho[(r + 1) * 3 + 0][(k + 1) * 3 + 0] for k in range(2)] for r in range(2)]
    check(B0 == [[Q(1, 4), Q(0)], [Q(0), Q(1, 4)]], "Antisym counterexample: B0 mismatch")
    # F1[r,c] = <e_{r+1}, e0 | rho | e_{c+1}, e1> -> (c/4) J_2 = (1/8) J_2 (antisymmetric!)
    F1 = [[rho[(r + 1) * 3 + 0][(k + 1) * 3 + 1] for k in range(2)] for r in range(2)]
    check(F1 == [[Q(0), Q(1, 8)], [Q(-1, 8), Q(0)]], "Antisym counterexample: F1 != (1/8) J_2")
    check(F1[0][1] == -F1[1][0] and F1[0][1] != Q(0), "Antisym counterexample: F1 not antisymmetric")


# --- Exact stdlib Q[t] and Q(t) arithmetic for Theorem 8 (symbolic continuous family t > 0) ---

class PolyQ:
    """Exact univariate polynomial over Q in variable t: coeffs[k] = coeff of t^k."""
    __slots__ = ("c",)

    def __init__(self, coeffs):
        c = [Q(x) for x in coeffs]
        while len(c) > 1 and c[-1] == 0:
            c.pop()
        self.c = tuple(c) if c else (Q(0),)

    @staticmethod
    def const(q):
        return PolyQ([Q(q)])

    @staticmethod
    def t(deg=1):
        return PolyQ([Q(0)] * deg + [Q(1)])

    def is_zero(self):
        return len(self.c) == 1 and self.c[0] == 0

    def deg(self):
        return -1 if self.is_zero() else len(self.c) - 1

    def __eq__(self, other):
        return isinstance(other, PolyQ) and self.c == other.c

    def __neg__(self):
        return PolyQ([-x for x in self.c])

    def __add__(self, other):
        if not isinstance(other, PolyQ):
            other = PolyQ.const(other)
        n = max(len(self.c), len(other.c))
        return PolyQ([
            (self.c[i] if i < len(self.c) else Q(0)) + (other.c[i] if i < len(other.c) else Q(0))
            for i in range(n)
        ])

    def __sub__(self, other):
        if not isinstance(other, PolyQ):
            other = PolyQ.const(other)
        return self + (-other)

    def __mul__(self, other):
        if not isinstance(other, PolyQ):
            other = PolyQ.const(other)
        if self.is_zero() or other.is_zero():
            return PolyQ([Q(0)])
        res = [Q(0)] * (len(self.c) + len(other.c) - 1)
        for i, a in enumerate(self.c):
            if a == 0:
                continue
            for j, b in enumerate(other.c):
                res[i + j] += a * b
        return PolyQ(res)

    def __pow__(self, e):
        res = PolyQ.const(1)
        base = self
        while e > 0:
            if e & 1:
                res = res * base
            base = base * base
            e >>= 1
        return res

    def monic(self):
        if self.is_zero():
            return self
        lc = self.c[-1]
        return PolyQ([x / lc for x in self.c])

    @staticmethod
    def divmod_poly(a, b):
        check(not b.is_zero(), "Polynomial division by zero")
        rem = list(a.c)
        db = b.deg()
        lcb = b.c[-1]
        if a.deg() < db:
            return PolyQ([Q(0)]), a
        quot = [Q(0)] * (a.deg() - db + 1)
        for shift in range(a.deg() - db, -1, -1):
            coef = rem[shift + db] / lcb
            quot[shift] = coef
            if coef != 0:
                for k in range(db + 1):
                    rem[shift + k] -= coef * b.c[k]
        return PolyQ(quot), PolyQ(rem)

    @staticmethod
    def gcd(a, b):
        while not b.is_zero():
            _, r = PolyQ.divmod_poly(a, b)
            a, b = b, r
        return a.monic()


class RatQ:
    """Exact rational function in Q(t) = num(t) / den(t), reduced with monic denominator."""
    __slots__ = ("num", "den")

    def __init__(self, num, den=None):
        if not isinstance(num, PolyQ):
            num = PolyQ.const(num)
        if den is None:
            den = PolyQ.const(1)
        elif not isinstance(den, PolyQ):
            den = PolyQ.const(den)
        check(not den.is_zero(), "Zero denominator in RatQ")
        if num.is_zero():
            self.num = PolyQ([Q(0)])
            self.den = PolyQ([Q(1)])
            return
        g = PolyQ.gcd(num, den)
        n2, rn = PolyQ.divmod_poly(num, g)
        d2, rd = PolyQ.divmod_poly(den, g)
        check(rn.is_zero() and rd.is_zero(), "Exact GCD division failed")
        lc = d2.c[-1]
        self.num = PolyQ([x / lc for x in n2.c])
        self.den = PolyQ([x / lc for x in d2.c])

    def __eq__(self, other):
        if not isinstance(other, RatQ):
            other = RatQ(other)
        return self.num == other.num and self.den == other.den

    def __neg__(self):
        return RatQ(-self.num, self.den)

    def __add__(self, other):
        if not isinstance(other, RatQ):
            other = RatQ(other)
        return RatQ(self.num * other.den + other.num * self.den, self.den * other.den)

    def __sub__(self, other):
        if not isinstance(other, RatQ):
            other = RatQ(other)
        return RatQ(self.num * other.den - other.num * self.den, self.den * other.den)

    def __mul__(self, other):
        if not isinstance(other, RatQ):
            other = RatQ(other)
        return RatQ(self.num * other.num, self.den * other.den)

    def __truediv__(self, other):
        if not isinstance(other, RatQ):
            other = RatQ(other)
        check(not other.num.is_zero(), "Division by zero RatQ")
        return RatQ(self.num * other.den, self.den * other.num)


def verify_theorem8_symbolic_upb_and_tiles(tiles_cert, rho_tiles):
    """Exact verification of Theorem 8:
    (a) Exact Q(t) symbolic bilateral 2-extendibility + rank-1 real obstruction det G(t)
        for the ENTIRE continuous 1-parameter unfiltered UPB family a=b=t>0
        (covering UPB(1), Pyramid t=sqrt((1+sqrt(5))/2), and UPB_14_11 t=14/11).
    (b) Exact rational bilateral 2-extendibility for standard Bennett et al. Tiles_UPB.
    """
    t = RatQ(PolyQ.t(1))
    one = RatQ(1)
    zero = RatQ(0)
    t2 = t * t
    p1 = t2 + one          # t^2 + 1
    p2 = RatQ(2) * t2 + one  # 2 t^2 + 1
    q2 = t2 + RatQ(2)      # t^2 + 2

    # Build symbolic rho_UPB(t) in Q(t)^{9x9}
    u0 = (one, zero, zero)
    u1 = (zero, -one, t)
    u2 = (t, t, one)
    u3 = (-one, zero, t)
    u4 = (zero, one, zero)
    U5 = [u0, u1, u2, u3, u4]
    V5 = [u0, u3, u1, u4, u2]

    rho = [[one if i == j else zero for j in range(9)] for i in range(9)]
    for u, v in zip(U5, V5):
        uv = [u[a] * v[b] for a in range(3) for b in range(3)]
        n2 = sum((x * x for x in uv), zero)
        for i in range(9):
            for j in range(9):
                rho[i][j] = rho[i][j] - (uv[i] * uv[j]) / n2
    rho = [[rho[i][j] / RatQ(4) for j in range(9)] for i in range(9)]

    # Check symbolic PT-invariance and trace 1
    tr_sym = sum((rho[i][i] for i in range(9)), zero)
    check(tr_sym == one, "Symbolic rho_UPB(t) trace != 1")
    for a1 in range(3):
        for b1 in range(3):
            for a2 in range(3):
                for b2 in range(3):
                    check(rho[a1 * 3 + b1][a2 * 3 + b2] == rho[a1 * 3 + b2][a2 * 3 + b1], "Symbolic rho_UPB(t) not PT-invariant")

    # Helper to verify D(t), L(t), piv(t) -> X(t) = D L diag(piv) L^T D^T
    def check_sym_ext(label, target_rho, D_sparse, L_mat, pivs, exp_minors):
        D_rows = [[zero] * 27 for _ in range(3)]
        for k, entries in enumerate(D_sparse):
            for idx, val in entries:
                D_rows[k][idx] = val
            # Check swap symmetry J d_k == d_k identically in Q(t)!
            for a in range(3):
                for b1 in range(3):
                    for b2 in range(3):
                        check(
                            D_rows[k][(a * 3 + b1) * 3 + b2] == D_rows[k][(a * 3 + b2) * 3 + b1],
                            f"{label}: d_{k}(t) not swap-symmetric",
                        )
        # Reconstruct Y = L diag(piv) L^T
        Y = [[zero] * 3 for _ in range(3)]
        for i in range(3):
            for j in range(3):
                Y[i][j] = sum((L_mat[i][k] * pivs[k] * L_mat[j][k] for k in range(3)), zero)
        # Check exact leading principal minors of Y(t)
        m1 = Y[0][0]
        m2 = Y[0][0] * Y[1][1] - Y[0][1] * Y[1][0]
        m3 = (
            Y[0][0] * (Y[1][1] * Y[2][2] - Y[1][2] * Y[2][1])
            - Y[0][1] * (Y[1][0] * Y[2][2] - Y[1][2] * Y[2][0])
            + Y[0][2] * (Y[1][0] * Y[2][1] - Y[1][1] * Y[2][0])
        )
        check([m1, m2, m3] == exp_minors, f"{label}: symbolic leading principal minors mismatch")
        # Check Tr_3(D Y D^T) == target_rho identically in Q(t)!
        # Compute W = D^T L (columns w_0, w_1, w_2) so X = sum_k piv[k] w_k w_k^T (manifestly SOS PSD!)
        W_cols = [[sum((D_rows[j][r] * L_mat[j][k] for j in range(3)), zero) for r in range(27)] for k in range(3)]
        for u in range(9):
            for w in range(9):
                val = zero
                for k in range(3):
                    wk = W_cols[k]
                    s = wk[u * 3] * wk[w * 3] + wk[u * 3 + 1] * wk[w * 3 + 1] + wk[u * 3 + 2] * wk[w * 3 + 2]
                    val = val + pivs[k] * s
                check(val == target_rho[u][w], f"{label}: symbolic marginal mismatch at ({u},{w})")

    # B-extension symbolic data
    t3 = t2 * t
    t4 = t2 * t2
    D_B_sparse = [
        [
            (4, p2 / p1), (8, p1 / t2), (9, -one), (10, one), (12, one),
            (13, -p1 / t2), (14, one / t), (16, one / t), (17, -one),
            (18, (t2 - one) / t), (20, one), (22, p2 / (t * p1)), (24, one),
        ],
        [
            (4, t2 * q2 / p1), (5, t), (7, t), (8, p2 / t2), (9, t2 * p1 / p2),
            (10, -t4 / p2), (11, -t3 / p2), (12, -t4 / p2), (13, (t4 - t2 - one) / p2),
            (14, t * p1 / p2), (15, -t3 / p2), (16, t * p1 / p2), (17, -t2 / p2),
            (18, t), (22, t * q2 / p1), (23, one), (25, one),
        ],
        [
            (4, -t3 / p1), (8, -p1 / t), (9, t * p1 / p2), (10, -t3 / p2),
            (11, -t2 / p2), (12, -t3 / p2), (13, t * p1 / p2), (14, -t2 / p2),
            (15, -t2 / p2), (16, -t2 / p2), (17, RatQ(2) * t3 / p2), (18, one),
            (22, -t2 / p1), (26, one),
        ],
    ]
    L_B = [[one, zero, zero], [zero, one, zero], [one / t, one / t, one]]
    piv_B = [t4 / (RatQ(4) * p1 * p1 * p1), t2 / (RatQ(4) * p1 * p1 * p2), t2 / (RatQ(4) * p1 * p2)]
    exp_B = [
        t4 / (RatQ(4) * p1 * p1 * p1),
        (t4 * t2) / (RatQ(16) * (p1 * p1 * p1 * p1 * p1) * p2),
        (t4 * t4) / (RatQ(64) * (p1 * p1 * p1 * p1 * p1 * p1) * p2 * p2),
    ]
    check_sym_ext("UPB(t) B-ext", rho, D_B_sparse, L_B, piv_B, exp_B)

    # A-extension symbolic data (for swap_AB(rho))
    rho_sw = [
        [rho[b1 * 3 + a1][b2 * 3 + a2] for a2 in range(3) for b2 in range(3)]
        for a1 in range(3)
        for b1 in range(3)
    ]
    t6 = t4 * t2
    D_A_sparse = [
        [
            (4, -t4 / p2), (5, one / t), (7, one / t), (8, one / t2), (9, t2),
            (10, -one), (11, t), (12, -one), (13, (t6 + t4 + RatQ(2) * t2 + one) / (t2 * p2)),
            (14, -one / t), (15, t), (16, -one / t), (17, one), (18, -one / t),
            (19, t), (20, one), (21, t), (22, -(p1 * p1) / (t * p2)), (24, one),
        ],
        [
            (4, -(t4 + RatQ(3) * t2 + one) / p2), (5, -one / t), (7, -one / t),
            (8, -p1 / t2), (9, t4 / p1), (11, t3 / p1), (13, (p1 * p1) / p2),
            (15, t3 / p1), (17, t2 / p1), (18, t), (22, t3 / p2), (23, one), (25, one),
        ],
        [
            (8, t), (9, t3 / p1), (11, t2 / p1), (15, t2 / p1), (17, t / p1), (18, one), (26, one),
        ],
    ]
    L_A = [
        [one, zero, zero],
        [-(t4 - t2 - one) / (p1 * p1), one, zero],
        [-t * (RatQ(3) * t2 + RatQ(2)) / (p1 * p1), -(t4 - t2 - one) / (t * p2), one],
    ]
    piv_A = [
        t4 / (RatQ(4) * p1 * p2 * p2),
        t4 * p2 / (RatQ(4) * p1 * p1 * p1 * p1 * p1),
        one / (RatQ(4) * p2),
    ]
    exp_A = [
        t4 / (RatQ(4) * p1 * p2 * p2),
        (t4 * t4) / (RatQ(16) * (p1 * p1 * p1 * p1 * p1 * p1) * p2),
        (t4 * t4) / (RatQ(64) * (p1 * p1 * p1 * p1 * p1 * p1) * p2 * p2),
    ]
    check_sym_ext("UPB(t) A-ext", rho_sw, D_A_sparse, L_A, piv_A, exp_A)

    # Symbolic Theorem 2(a)/6 determinant det G(t) at ray 0 (u0=v0=(1,0,0))
    B0 = [[rho[(r + 1) * 3 + 0][(c + 1) * 3 + 0] for c in range(2)] for r in range(2)]
    F1 = [[rho[(r + 1) * 3 + 0][(c + 1) * 3 + 1] for c in range(2)] for r in range(2)]
    F2 = [[rho[(r + 1) * 3 + 0][(c + 1) * 3 + 2] for c in range(2)] for r in range(2)]
    check(F1[0][1] == F1[1][0] and F2[0][1] == F2[1][0], "Symbolic F1/F2 not symmetric")
    T_sym = B0[0][0] + B0[1][1]
    t1_sym = F1[0][0] + F1[1][1]
    t2_sym = F2[0][0] + F2[1][1]
    G1 = [[F1[r][c] - (t1_sym / T_sym) * B0[r][c] for c in range(2)] for r in range(2)]
    G2 = [[F2[r][c] - (t2_sym / T_sym) * B0[r][c] for c in range(2)] for r in range(2)]
    detG = G1[0][0] * G2[0][1] - G1[0][1] * G2[0][0]
    exp_detG = t4 / (RatQ(16) * p1 * (RatQ(3) * t4 + RatQ(3) * t2 + one))
    check(detG == exp_detG, "Symbolic det G(t) formula mismatch")

    # Part (b): Standard Bennett et al. Tiles_UPB exact rational bilateral 2-extensions
    for tag, target, D_key, Y_key, exp_m in [
        ("Tiles B-ext", rho_tiles, "D_B_rows", "Y_B", [Q(17, 216), Q(1, 2592), Q(1, 82944)]),
        ("Tiles A-ext", swap_AB(rho_tiles), "D_A_rows", "Y_A", [Q(19, 432), Q(1, 2592), Q(1, 82944)]),
    ]:
        D_rows = parse_mat(tiles_cert[D_key], rows=3, cols=27)
        Y = parse_mat(tiles_cert[Y_key], rows=3, cols=3)
        okY, rkY, mpY = ldlt_exact(Y, f"{tag} Y")
        check(okY and rkY == 3 and mpY > Q(0), f"{tag}: Y not PD")
        m1 = Y[0][0]
        m2 = Y[0][0] * Y[1][1] - Y[0][1] * Y[1][0]
        m3 = det3_q(Y[0], Y[1], Y[2])
        check([m1, m2, m3] == exp_m, f"{tag}: minors {[m1,m2,m3]} != {exp_m}")
        X = [
            [sum((D_rows[i][r] * Y[i][j] * D_rows[j][c] for i in range(3) for j in range(3)), Q(0)) for c in range(27)]
            for r in range(27)
        ]
        check(is_swap_BBp_symmetric(X), f"{tag}: X not swap-symmetric")
        check(tr3_of_27(X) == target, f"{tag}: marginal mismatch")


def load_certificate(cert_path=None):
    if cert_path is None:
        here = Path(__file__).resolve().parent
        candidates = [
            here.parent / "certs" / "orsi9_certificates.json",
            here / "orsi9_certificates.json",
            here / "certs" / "orsi9_certificates.json",
        ]
        for p in candidates:
            if p.is_file():
                cert_path = p
                break
        check(cert_path is not None, "Could not locate orsi9_certificates.json")
    with open(cert_path, "r", encoding="utf-8") as f:
        return json.load(f, parse_float=_reject_float, parse_constant=_reject_constant)


def verify_all(cert_path=None, verbose=True):
    cert = load_certificate(cert_path)
    st = cert["states"]

    # Build exact states from self-contained rational generators
    U5_14 = parse_mat(st["UPB_14_11"]["U5"], 5, 3)
    V5_14 = parse_mat(st["UPB_14_11"]["V5"], 5, 3)
    rho_444 = build_upb_from_rays(U5_14, V5_14)

    U5_tiles = parse_mat(st["Tiles_UPB"]["U5"], 5, 3)
    V5_tiles = parse_mat(st["Tiles_UPB"]["V5"], 5, 3)
    rho_tiles = build_upb_from_rays(U5_tiles, V5_tiles)

    R_120 = parse_mat(st["S_ico_68copy"]["R_120"], 3, 3)
    G_120 = parse_mat(st["S_ico_68copy"]["G_120"], 3, 3)
    check(mat_T(inv_mat(R_120)) == G_120, "G_120 != (R_120^{-1})^T")
    rho_ico = apply_local_filter(rho_444, G_120, G_120)
    U6_ico = parse_mat(st["S_ico_68copy"]["U6"], 6, 3)
    V6_ico = parse_mat(st["S_ico_68copy"]["V6"], 6, 3)
    # Verify ray 0 is exact (120, 0, 0)
    check(U6_ico[0] == [Q(120), Q(0), Q(0)] and V6_ico[0] == [Q(120), Q(0), Q(0)], "Ray 0 != (120,0,0)")

    # S_ico_skewAB_0.5
    e0 = parse_vec(st["S_ico_skewAB_0.5"]["e0"])
    e0_n2 = dot_q(e0, e0)
    check(e0_n2 == Q(14), "e0 squared norm != 14")
    G05 = [[(Q(1, 2) if r == c else Q(0)) + Q(1, 2) * e0[r] * e0[c] / e0_n2 for c in range(3)] for r in range(3)]
    G05_inv = [[(Q(2) if r == c else Q(0)) - e0[r] * e0[c] / e0_n2 for c in range(3)] for r in range(3)]
    check(mat_mul(G05, G05_inv) == [[Q(1 if r == c else 0) for c in range(3)] for r in range(3)], "G05_inv failed")
    rho_skew = apply_local_filter(rho_ico, G05, G05)
    U6_skew = [[sum((G05_inv[r][c] * u[c] for c in range(3)), Q(0)) for r in range(3)] for u in U6_ico]
    V6_skew = [[sum((G05_inv[r][c] * v[c] for c in range(3)), Q(0)) for r in range(3)] for v in V6_ico]

    if verbose:
        print("=== EXACT ZERO-FLOAT, ZERO-ASSERT, -O-SAFE RATIONAL VERIFIER ===")

    # State checks
    for sname, srho in [
        ("UPB_14_11", rho_444),
        ("Tiles_UPB", rho_tiles),
        ("S_ico_68copy", rho_ico),
        ("S_ico_skewAB_0.5", rho_skew),
    ]:
        rk = verify_state_properties(sname, srho, expected_rank=4, require_pt_inv=True)
        if verbose:
            print(f"  [STATE] {sname:16s}: Tr=1, PSD=EXACT, rank={rk}, rho^TB==rho=EXACT")

    # Theorems 1-3: Exact bidirectional 1-copy steering
    if verbose:
        print("\n--- THEOREMS 1-3: EXACT 6-RAY BIDIRECTIONAL 1-COPY STEERING ---")
    res_ico_AB = verify_6ray_witness("S_ico_68copy", rho_ico, U6_ico, V6_ico, parse_vec(st["S_ico_68copy"]["psi_AB"]), "A->B")
    res_ico_BA = verify_6ray_witness("S_ico_68copy", rho_ico, U6_ico, V6_ico, parse_vec(st["S_ico_68copy"]["psi_BA"]), "B->A")
    res_sk_AB = verify_6ray_witness("S_ico_skewAB_0.5", rho_skew, U6_skew, V6_skew, parse_vec(st["S_ico_skewAB_0.5"]["psi_AB"]), "A->B")
    res_sk_BA = verify_6ray_witness("S_ico_skewAB_0.5", rho_skew, U6_skew, V6_skew, parse_vec(st["S_ico_skewAB_0.5"]["psi_BA"]), "B->A")

    exp_lam_ico = Q(3198151598, 357357637)
    check(res_ico_AB["lam_min"] == exp_lam_ico and res_ico_BA["lam_min"] == exp_lam_ico, "Lambda_min mismatch for S_ico")
    check(res_ico_AB["lam_int"] == 9 and res_ico_BA["lam_int"] == 9, "Integer Lambda != 9 for S_ico")

    # Explicit distinction check at eps = 8823/10^8:
    eps_boundary = Q(8823, 10**8)
    w_int_bnd = (Q(1) - eps_boundary) * res_ico_BA["viol"] - Q(2, 3) * Q(9) * eps_boundary
    w_opt_bnd = (Q(1) - eps_boundary) * res_ico_BA["viol"] - Q(2, 3) * exp_lam_ico * eps_boundary
    check(w_int_bnd < Q(0) and w_opt_bnd > Q(0), "Boundary eps=0.00008823 distinction failed")

    if verbose:
        for lbl, r in [
            ("S_ico_68copy A->B", res_ico_AB),
            ("S_ico_68copy B->A", res_ico_BA),
            ("S_ico_skewAB A->B", res_sk_AB),
            ("S_ico_skewAB B->A", res_sk_BA),
        ]:
            print(
                f"  [{lbl:17s}] W={fmt_dec(r['viol'], 15)} | Lam_min={fmt_dec(r['lam_min'], 10)} (int={r['lam_int']}) | "
                f"worst={r['worst_S']} | eps_opt={fmt_dec(r['eps_max_opt'], 12)} | eps_int={fmt_dec(r['eps_max_int'], 12)}"
            )
        print(f"  [EXACT Lam_min(S_ico)] = {exp_lam_ico} (both A->B and B->A)")
        print(f"  [eps=0.00008823 B->A]  W(Lam=9)={fmt_dec(w_int_bnd, 12)} < 0, W(Lam_min)={fmt_dec(w_opt_bnd, 12)} > 0")

    # Theorem 4: Exact non-2-extendibility of unperturbed filtered states + separating witnesses
    if verbose:
        print("\n--- THEOREM 4: EXACT NON-2-EXTENDIBILITY & SEPARATING WITNESSES ---")
    t4 = cert["theorem4_nonext_witnesses"]
    rows7 = t4["rows_7x7_mod1009"]
    eps_wit = parse_q(cert["meta"]["eps_nonext_witness"])
    W_B = parse_mat(t4["W_B"], 9, 9)
    W_A = parse_mat(t4["W_A"], 9, 9)
    r4_ico_B = verify_non_2ext("S_ico B-ext", rho_ico, rows7, t4["expected_det_mod1009_B"], W_B, eps_wit)
    r4_ico_A = verify_non_2ext("S_ico A-ext", swap_AB(rho_ico), rows7, t4["expected_det_mod1009_A"], W_A, eps_wit)
    verify_non_2ext("S_ico_skewAB B-ext", rho_skew)
    verify_non_2ext("S_ico_skewAB A-ext", swap_AB(rho_skew))
    if verbose:
        print(f"  [S_ico B-ext] dim(D)=3, ranks=(6,7)&(9,10), det_mod_1009={r4_ico_B['det_mod_1009']}, Tr(W rho)={fmt_dec(r4_ico_B['trWx'], 15)}, Tr(W rho_{{7e-10}})={fmt_dec(r4_ico_B['trWeps'], 15)} < 0")
        print(f"  [S_ico A-ext] dim(D)=3, ranks=(6,7)&(9,10), det_mod_1009={r4_ico_A['det_mod_1009']}, Tr(W rho)={fmt_dec(r4_ico_A['trWx'], 15)}, Tr(W rho_{{7e-10}})={fmt_dec(r4_ico_A['trWeps'], 15)} < 0")
        print("  [S_ico_skewAB] BOTH B-ext and A-ext exact rank contradiction (6 vs 7, 9 vs 10) VERIFIED")

    # Theorem 5: Corrected full-rank strictly PPT bilaterally 2-extendible bidirectionally steerable interval
    if verbose:
        print("\n--- THEOREM 5: EXACT 27x27 PD BILATERAL 2-EXTENSIONS AT eps_0 = 1/100000 ---")
    t5 = cert["theorem5_noisy_extensions"]
    eps0 = parse_q(t5["eps0"])
    check(eps0 == Q(1, 100000), f"Expected eps0=1/100000, got {eps0}")
    rho_eps0 = [[(Q(1) - eps0) * rho_ico[r][c] + (eps0 / Q(9) if r == c else Q(0)) for c in range(9)] for r in range(9)]
    # Check strict interiority rho_eps0 - (eps0/9) I_9 >= 0
    ok_int_ppt, _, _ = ldlt_exact(
        [[rho_eps0[r][c] - (eps0 / Q(9) if r == c else Q(0)) for c in range(9)] for r in range(9)],
        "rho_eps0 - (eps0/9)I_9",
    )
    check(ok_int_ppt and partial_transpose_B(rho_eps0) == rho_eps0, "rho_eps0 strict interior PPT failed")
    X_B = parse_mat(t5["X_B_eps0"], 27, 27)
    X_A = parse_mat(t5["X_A_eps0"], 27, 27)
    mp_B = verify_noisy_2ext("rho_{1e-5} B-ext", rho_eps0, X_B)
    mp_A = verify_noisy_2ext("rho_{1e-5} A-ext", swap_AB(rho_eps0), X_A)
    check(eps0 < res_ico_BA["eps_max_int"] and res_ico_BA["eps_max_int"] < res_ico_BA["eps_max_opt"], "Interval ordering failed")
    if verbose:
        print(f"  [X_B_eps0] 27x27 STRICT PD (rank=27, min_piv={fmt_dec(mp_B, 12)}), J X J==X, Tr_3(X)==rho_{{1e-5}} EXACT")
        print(f"  [X_A_eps0] 27x27 STRICT PD (rank=27, min_piv={fmt_dec(mp_A, 12)}), J X J==X, Tr_3(X)==rho_{{1e-5}}^swap EXACT")
        print(f"  [INTERVAL] Opt Lam_min: [1e-5, {fmt_dec(res_ico_BA['eps_max_opt'], 12)}) | Int Lam=9: [1e-5, {fmt_dec(res_ico_BA['eps_max_int'], 12)})")

    # Theorems 6 & 7: Rank-1 real obstruction + counterexamples + complex rank-1 & real rank-2 faces
    if verbose:
        print("\n--- THEOREMS 6 & 7: RANK-1 REAL OBSTRUCTION, COUNTEREXAMPLES, COMPLEX RANK-1 & REAL RANK-2 FACES ---")
    exp_det_tiles = Q(-1, 320)
    exp_det_upb14 = Q(290521, 63728729)
    exp_det_ico = Q(1906109598128602439938590057704829262905600, 274387136662529469346181743349490629018799053)
    d_t = verify_theorems_6_and_7(
        "Tiles_UPB", rho_tiles,
        [Q(1), Q(0), Q(0)], [Q(1), Q(-1), Q(0)],
        [[Q(0), Q(1), Q(0)], [Q(0), Q(0), Q(1)]],
        [[Q(1), Q(1), Q(0)], [Q(0), Q(0), Q(1)]],
        expected_det_num=exp_det_tiles,
    )
    d_u = verify_theorems_6_and_7(
        "UPB_14_11", rho_444,
        [Q(1), Q(0), Q(0)], [Q(1), Q(0), Q(0)],
        [[Q(0), Q(1), Q(0)], [Q(0), Q(0), Q(1)]],
        [[Q(0), Q(1), Q(0)], [Q(0), Q(0), Q(1)]],
        expected_det_num=exp_det_upb14,
    )
    d_i = verify_theorems_6_and_7(
        "S_ico_68copy", rho_ico,
        [Q(1), Q(0), Q(0)], [Q(1), Q(0), Q(0)],
        [[Q(0), Q(1), Q(0)], [Q(0), Q(0), Q(1)]],
        [[Q(0), Q(1), Q(0)], [Q(0), Q(0), Q(1)]],
        expected_det_num=exp_det_ico,
    )
    verify_theorem6_antisymmetric_counterexample()
    if verbose:
        print(f"  [Tiles_UPB]    det_num={d_t} | rk-3 real POVM ce PASS | 4/4 complex rk-1 & 2/2 real rk-2 faces PASS")
        print(f"  [UPB_14_11]    det_num={d_u} | rk-3 real POVM ce PASS | 4/4 complex rk-1 & 2/2 real rk-2 faces PASS")
        print(f"  [S_ico_68copy] det_num={fmt_dec(d_i, 12)} (exact rational match) | rk-3 real POVM ce PASS | 4/4 complex rk-1 & 2/2 real rk-2 faces PASS")
        print("  [Antisym PPT]  Real PPT state (I_4 + (1/2) J_2 x J_2)/4 has F_1=(1/8)J_2 != F_1^T VERIFIED")

    # Theorem 8: Symbolic Q(t) unfiltered UPB family (all t > 0) + standard Tiles_UPB
    if verbose:
        print("\n--- THEOREM 8: EXACT SYMBOLIC Q(t) UNFILTERED UPB FAMILY (a=b=t>0) & STANDARD TILES ---")
    verify_theorem8_symbolic_upb_and_tiles(cert["theorem8_tiles_exact_2ext"], rho_tiles)
    if verbose:
        print("  [UPB(t), all t>0] Exact Q(t) bilateral SOS 2-extensions (B-ext & A-ext), 6/6 minors, and det G(t) VERIFIED")
        print("  [Tiles_UPB]       Exact rational bilateral 2-extensions (minors 17/216,1/2592,1/82944 & 19/432,1/2592,1/82944) VERIFIED")
        print("\nALL 8 THEOREMS VERIFIED 100% (ZERO FLOATS, ZERO ASSERTS, -O-SAFE)!")


if __name__ == "__main__":
    arg_path = Path(sys.argv[1]) if len(sys.argv) > 1 else None
    verify_all(arg_path, verbose=True)
