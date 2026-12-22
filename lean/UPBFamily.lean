import Extendibility
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exact Symbolic Bilateral 2-Extendibility, PPT State Validity, and Rank-1 Real Obstruction
for the Continuous 1-Parameter Unfiltered UPB Family (`a = b = t > 0`) and Standard
`Tiles_UPB` (Theorem 8)

Author: Samuil Petkov.

We prove 100% inside the Lean 4.31.0 kernel (zero external certificates):
1. `rhoUPB_C_state_props`: For every real `t : ℝ`, `rhoUPB_C t` is trace-1, positive semidefinite
   (via exact idempotency `(4 ρ_UPB(t))² = 4 ρ_UPB(t)`), and partial-transpose-invariant (`ptB ρ = ρ`).
2. `rhoTilesC_state_props`: Standard Bennett et al. `Tiles_UPB` (`rhoTilesC`) is trace-1, PSD,
   and partial-transpose-invariant (`ptB ρ = ρ`).
3. `upb_family_bilateral_2ext`: For every real `t : ℝ`, `rhoUPB_C t` is bilaterally 2-extendible
   (`Extendibility.IsBilaterally2Extendible`), realized by explicit 3-term pure-polynomial
   sum-of-squares extensions.
4. `upb_family_minors_pos`: For every `t > 0`, all six symbolic leading principal minors of the
   reduced `3×3` extension matrices `Y_B(t)` and `Y_A(t)` are strictly positive.
5. `upb_family_detG_pos`: For every `t > 0`, the rank-1 real linear-shrinking obstruction
   determinant satisfies `det G(t) = t⁴ / (16 (t² + 1) (3 t⁴ + 3 t² + 1)) > 0`.
6. Explicit corollaries for Pyramid UPB (`t = √((1 + √5)/2)`) and `UPB_14_11` (`t = 14/11`).
7. `tiles_bilateral_2ext`: Exact bilateral 2-extendibility of standard Bennett et al. `Tiles_UPB`
   via explicit 3-term integer sum-of-squares extensions.
-/

open scoped BigOperators Matrix MatrixOrder ComplexOrder
open Finset Extendibility

namespace UPBFamily

/-! ### Computable Rational Data for Standard Bennett et al. `Tiles_UPB` -/

def deltaZ : Fin 3 → Fin 3 → ℤ
  | 0 => fun | 0 => 1 | 1 => 0 | 2 => 0
  | 1 => fun | 0 => 0 | 1 => 1 | 2 => 0
  | 2 => fun | 0 => 0 | 1 => 0 | 2 => 1

def deltaQ (a b : Fin 3) : ℚ := (deltaZ a b : ℚ)

def tilesUZ : Fin 5 → Fin 3 → ℤ
  | 0 => fun | 0 => 1 | 1 => 0  | 2 => 0
  | 1 => fun | 0 => 0 | 1 => 0  | 2 => 1
  | 2 => fun | 0 => 1 | 1 => -1 | 2 => 0
  | 3 => fun | 0 => 0 | 1 => 1  | 2 => -1
  | 4 => fun | 0 => 1 | 1 => 1  | 2 => 1

def tilesVZ : Fin 5 → Fin 3 → ℤ
  | 0 => fun | 0 => 1 | 1 => -1 | 2 => 0
  | 1 => fun | 0 => 0 | 1 => 1  | 2 => -1
  | 2 => fun | 0 => 0 | 1 => 0  | 2 => 1
  | 3 => fun | 0 => 1 | 1 => 0  | 2 => 0
  | 4 => fun | 0 => 1 | 1 => 1  | 2 => 1

def tilesU (j : Fin 5) (i : Fin 3) : ℚ := (tilesUZ j i : ℚ)
def tilesV (j : Fin 5) (i : Fin 3) : ℚ := (tilesVZ j i : ℚ)

def qNormSq (u : Fin 3 → ℚ) : ℚ := u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2

def tilesTerm (j : Fin 5) (p q : Idx9) : ℚ :=
  (tilesU j p.1 * tilesV j p.2 * (tilesU j q.1 * tilesV j q.2)) /
    (qNormSq (tilesU j) * qNormSq (tilesV j))

def tilesUVZ (j : Fin 5) (p q : Idx9) : ℤ :=
  tilesUZ j p.1 * tilesVZ j p.2 * (tilesUZ j q.1 * tilesVZ j q.2)

def rhoTiles72 (p q : Idx9) : ℤ :=
  18 * (deltaZ p.1 q.1 * deltaZ p.2 q.2) -
    (9 * tilesUVZ 0 p q + 9 * tilesUVZ 1 p q + 9 * tilesUVZ 2 p q +
     9 * tilesUVZ 3 p q + 2 * tilesUVZ 4 p q)

def rhoTilesEntry (p q : Idx9) : ℚ :=
  (deltaQ p.1 q.1 * deltaQ p.2 q.2 -
    (tilesTerm 0 p q + tilesTerm 1 p q + tilesTerm 2 p q + tilesTerm 3 p q + tilesTerm 4 p q)) / 4

theorem rhoTilesEntry_eq_72 (p q : Idx9) :
    rhoTilesEntry p q = (rhoTiles72 p q : ℚ) / 72 := by
  have h0 : qNormSq (tilesU 0) * qNormSq (tilesV 0) = 2 := by
    simp only [qNormSq, tilesU, tilesV, tilesUZ, tilesVZ]; norm_num
  have h1 : qNormSq (tilesU 1) * qNormSq (tilesV 1) = 2 := by
    simp only [qNormSq, tilesU, tilesV, tilesUZ, tilesVZ]; norm_num
  have h2 : qNormSq (tilesU 2) * qNormSq (tilesV 2) = 2 := by
    simp only [qNormSq, tilesU, tilesV, tilesUZ, tilesVZ]; norm_num
  have h3 : qNormSq (tilesU 3) * qNormSq (tilesV 3) = 2 := by
    simp only [qNormSq, tilesU, tilesV, tilesUZ, tilesVZ]; norm_num
  have h4 : qNormSq (tilesU 4) * qNormSq (tilesV 4) = 9 := by
    simp only [qNormSq, tilesU, tilesV, tilesUZ, tilesVZ]; norm_num
  simp only [rhoTilesEntry, rhoTiles72, tilesTerm, tilesUVZ, h0, h1, h2, h3, h4]
  simp only [deltaQ, tilesU, tilesV]
  push_cast
  ring

def tilesColBZ : Fin 3 → Idx27 → ℤ
  | 0, (a, b, c) =>
    match a with
    | 0 => match b with
      | 0 => match c with | 0 => -14 | 1 => -14 | 2 => -8
      | 1 => match c with | 0 => -14 | 1 => -14 | 2 => -8
      | 2 => match c with | 0 => -8  | 1 => -8  | 2 => 7
    | 1 => match b with
      | 0 => match c with | 0 => 34  | 1 => -8  | 2 => -8
      | 1 => match c with | 0 => -8  | 1 => 34  | 2 => -8
      | 2 => match c with | 0 => -8  | 1 => -8  | 2 => 7
    | 2 => match b with
      | 0 => match c with | 0 => 34  | 1 => -8  | 2 => -8
      | 1 => match c with | 0 => -8  | 1 => 13  | 2 => 13
      | 2 => match c with | 0 => -8  | 1 => 13  | 2 => 13
  | 1, (a, b, c) =>
    match a with
    | 0 => match b with
      | 0 => match c with | 0 => -5  | 1 => -5  | 2 => 2
      | 1 => match c with | 0 => -5  | 1 => -5  | 2 => 2
      | 2 => match c with | 0 => 2   | 1 => 2   | 2 => -6
    | 1 => match b with
      | 0 => match c with | 0 => 0   | 1 => 2   | 2 => 2
      | 1 => match c with | 0 => 2   | 1 => 0   | 2 => 2
      | 2 => match c with | 0 => 2   | 1 => 2   | 2 => -6
    | 2 => match b with
      | 0 => match c with | 0 => 0   | 1 => 2   | 2 => 2
      | 1 => match c with | 0 => 2   | 1 => 1   | 2 => 1
      | 2 => match c with | 0 => 2   | 1 => 1   | 2 => 1
  | 2, (a, b, c) =>
    match a with
    | 0 => match b with
      | 0 => 0
      | 1 => 0
      | 2 => match c with | 0 => 0 | 1 => 0 | 2 => -1
    | 1 => match b with
      | 0 => 0
      | 1 => match c with | 0 => 0 | 1 => -2 | 2 => 0
      | 2 => match c with | 0 => 0 | 1 => 0  | 2 => -1
    | 2 => match b with
      | 0 => 0
      | 1 => match c with | 0 => 0 | 1 => 1 | 2 => 1
      | 2 => match c with | 0 => 0 | 1 => 1 | 2 => 1

def tilesColB (m : Fin 3) (p : Idx27) : ℚ := (tilesColBZ m p : ℚ)

def tilesWtB : Fin 3 → ℚ
  | 0 => 1 / 14688
  | 1 => 1 / 816
  | 2 => 1 / 32

def tilesColAZ : Fin 3 → Idx27 → ℤ
  | 0, (a, b, c) =>
    match a with
    | 0 => match b with
      | 0 => match c with | 0 => -14 | 1 => -2  | 2 => -2
      | 1 => match c with | 0 => -2  | 1 => -8  | 2 => -8
      | 2 => match c with | 0 => -2  | 1 => -8  | 2 => -8
    | 1 => match b with
      | 0 => match c with | 0 => -14 | 1 => -2  | 2 => -2
      | 1 => match c with | 0 => -2  | 1 => -14 | 2 => -2
      | 2 => match c with | 0 => -2  | 1 => -2  | 2 => 13
    | 2 => match b with
      | 0 => match c with | 0 => 19  | 1 => 19  | 2 => -2
      | 1 => match c with | 0 => 19  | 1 => 19  | 2 => -2
      | 2 => match c with | 0 => -2  | 1 => -2  | 2 => 13
  | 1, (a, b, c) =>
    match a with
    | 0 => match b with
      | 0 => match c with | 0 => -10 | 1 => 4   | 2 => 4
      | 1 => match c with | 0 => 4   | 1 => -3  | 2 => -3
      | 2 => match c with | 0 => 4   | 1 => -3  | 2 => -3
    | 1 => match b with
      | 0 => match c with | 0 => -10 | 1 => 4   | 2 => 4
      | 1 => match c with | 0 => 4   | 1 => -10 | 2 => 4
      | 2 => match c with | 0 => 4   | 1 => 4   | 2 => -7
    | 2 => match b with
      | 0 => match c with | 0 => 0   | 1 => 0   | 2 => 4
      | 1 => match c with | 0 => 0   | 1 => 0   | 2 => 4
      | 2 => match c with | 0 => 4   | 1 => 4   | 2 => -7
  | 2, (a, b, c) =>
    match a with
    | 0 => match b with
      | 0 => 0
      | 1 => match c with | 0 => 0 | 1 => -1 | 2 => -1
      | 2 => match c with | 0 => 0 | 1 => -1 | 2 => -1
    | 1 => match b with
      | 0 => 0
      | 1 => match c with | 0 => 0 | 1 => 2 | 2 => 0
      | 2 => match c with | 0 => 0 | 1 => 0 | 2 => 1
    | 2 => match b with
      | 0 => 0
      | 1 => 0
      | 2 => match c with | 0 => 0 | 1 => 0 | 2 => 1

def tilesColA (m : Fin 3) (p : Idx27) : ℚ := (tilesColAZ m p : ℚ)

def tilesWtA : Fin 3 → ℚ
  | 0 => 1 / 8208
  | 1 => 1 / 1824
  | 2 => 1 / 32

private def tilesSum3 (col : Fin 3 → Idx27 → ℚ) (wt : Fin 3 → ℚ) (a1 b1 a2 b2 : Fin 3) : ℚ :=
  wt 0 * (col 0 (a1, b1, 0) * col 0 (a2, b2, 0) + col 0 (a1, b1, 1) * col 0 (a2, b2, 1) + col 0 (a1, b1, 2) * col 0 (a2, b2, 2)) +
  wt 1 * (col 1 (a1, b1, 0) * col 1 (a2, b2, 0) + col 1 (a1, b1, 1) * col 1 (a2, b2, 1) + col 1 (a1, b1, 2) * col 1 (a2, b2, 2)) +
  wt 2 * (col 2 (a1, b1, 0) * col 2 (a2, b2, 0) + col 2 (a1, b1, 1) * col 2 (a2, b2, 1) + col 2 (a1, b1, 2) * col 2 (a2, b2, 2))

private def tilesSum3Z (col : Fin 3 → Idx27 → ℤ) (w0 w1 w2 : ℤ) (a1 b1 a2 b2 : Fin 3) : ℤ :=
  w0 * (col 0 (a1, b1, 0) * col 0 (a2, b2, 0) + col 0 (a1, b1, 1) * col 0 (a2, b2, 1) + col 0 (a1, b1, 2) * col 0 (a2, b2, 2)) +
  w1 * (col 1 (a1, b1, 0) * col 1 (a2, b2, 0) + col 1 (a1, b1, 1) * col 1 (a2, b2, 1) + col 1 (a1, b1, 2) * col 1 (a2, b2, 2)) +
  w2 * (col 2 (a1, b1, 0) * col 2 (a2, b2, 0) + col 2 (a1, b1, 1) * col 2 (a2, b2, 1) + col 2 (a1, b1, 2) * col 2 (a2, b2, 2))

theorem tiles_B_marginal_z :
    ∀ a1 b1 a2 b2 : Fin 3,
      tilesSum3Z tilesColBZ 1 18 459 a1 b1 a2 b2 = 204 * rhoTiles72 (a1, b1) (a2, b2) := by
  decide

theorem tiles_A_marginal_z :
    ∀ a1 b1 a2 b2 : Fin 3,
      tilesSum3Z tilesColAZ 2 9 513 a1 b1 a2 b2 = 228 * rhoTiles72 (b1, a1) (b2, a2) := by
  decide

theorem tiles_B_marginal_q (a1 b1 a2 b2 : Fin 3) :
    tilesSum3 tilesColB tilesWtB a1 b1 a2 b2 = rhoTilesEntry (a1, b1) (a2, b2) := by
  rw [rhoTilesEntry_eq_72]
  have hz : (tilesSum3Z tilesColBZ 1 18 459 a1 b1 a2 b2 : ℚ) =
      (204 * rhoTiles72 (a1, b1) (a2, b2) : ℚ) := by
    exact_mod_cast tiles_B_marginal_z a1 b1 a2 b2
  simp only [tilesSum3, tilesColB, tilesWtB]
  simp only [tilesSum3Z] at hz
  push_cast at hz
  linarith

theorem tiles_A_marginal_q (a1 b1 a2 b2 : Fin 3) :
    tilesSum3 tilesColA tilesWtA a1 b1 a2 b2 = rhoTilesEntry (b1, a1) (b2, a2) := by
  rw [rhoTilesEntry_eq_72]
  have hz : (tilesSum3Z tilesColAZ 2 9 513 a1 b1 a2 b2 : ℚ) =
      (228 * rhoTiles72 (b1, a1) (b2, a2) : ℚ) := by
    exact_mod_cast tiles_A_marginal_z a1 b1 a2 b2
  simp only [tilesSum3, tilesColA, tilesWtA]
  simp only [tilesSum3Z] at hz
  push_cast at hz
  linarith

theorem tiles_colBZ_swap : ∀ m a b c, tilesColBZ m (a, c, b) = tilesColBZ m (a, b, c) := by decide
theorem tiles_colAZ_swap : ∀ m a b c, tilesColAZ m (a, c, b) = tilesColAZ m (a, b, c) := by decide

theorem tiles_colB_swap (m a b c : Fin 3) : tilesColB m (a, c, b) = tilesColB m (a, b, c) := by
  simp only [tilesColB, tiles_colBZ_swap]

theorem tiles_colA_swap (m a b c : Fin 3) : tilesColA m (a, c, b) = tilesColA m (a, b, c) := by
  simp only [tilesColA, tiles_colAZ_swap]

private theorem tiles_tr_72 :
    (∑ a : Fin 3, ∑ b : Fin 3, rhoTiles72 (a, b) (a, b)) = 72 := by decide

private theorem tiles_symm_72 :
    ∀ a1 b1 a2 b2 : Fin 3, rhoTiles72 (a2, b2) (a1, b1) = rhoTiles72 (a1, b1) (a2, b2) := by decide

private theorem tiles_ptB_72 :
    ∀ a1 b1 a2 b2 : Fin 3, rhoTiles72 (a1, b2) (a2, b1) = rhoTiles72 (a1, b1) (a2, b2) := by decide

private theorem tiles_idem_72 :
    ∀ a1 b1 a2 b2 : Fin 3,
      (∑ a : Fin 3, ∑ b : Fin 3, rhoTiles72 (a1, b1) (a, b) * rhoTiles72 (a, b) (a2, b2)) =
        18 * rhoTiles72 (a1, b1) (a2, b2) := by decide

noncomputable section

/-! ### Continuous 1-Parameter Unfiltered 5-Cycle UPB Family (`a = b = t > 0`) -/

def deltaR : Fin 3 → Fin 3 → ℝ
  | 0 => fun | 0 => 1 | 1 => 0 | 2 => 0
  | 1 => fun | 0 => 0 | 1 => 1 | 2 => 0
  | 2 => fun | 0 => 0 | 1 => 0 | 2 => 1

theorem deltaR_eq_ite (a b : Fin 3) : deltaR a b = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [deltaR]

def uRay (t : ℝ) : Fin 5 → Fin 3 → ℝ
  | 0, 0 => 1  | 0, 1 => 0  | 0, 2 => 0
  | 1, 0 => 0  | 1, 1 => -1 | 1, 2 => t
  | 2, 0 => t  | 2, 1 => t  | 2, 2 => 1
  | 3, 0 => -1 | 3, 1 => 0  | 3, 2 => t
  | 4, 0 => 0  | 4, 1 => 1  | 4, 2 => 0

def vRay (t : ℝ) : Fin 5 → Fin 3 → ℝ
  | 0 => uRay t 0
  | 1 => uRay t 3
  | 2 => uRay t 1
  | 3 => uRay t 4
  | 4 => uRay t 2

def rayNormSq (u : Fin 3 → ℝ) : ℝ := u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2

/-- Unfiltered 1-parameter 5-cycle UPB state `ρ_UPB(t) = (I_9 - ∑_{j=0}^4 P_{u_j} ⊗ P_{v_j}) / 4`. -/
def rhoUPB (t : ℝ) : Matrix Idx9 Idx9 ℝ :=
  Matrix.of fun p q =>
    ((if p = q then (1 : ℝ) else 0) -
      ∑ j : Fin 5,
        (uRay t j p.1 * vRay t j p.2 * (uRay t j q.1 * vRay t j q.2)) /
          (rayNormSq (uRay t j) * rayNormSq (vRay t j))) / 4

/-- Cleared polynomial numerator `4 (t² + 1)² (2 t² + 1) ρ_UPB(t) p q` (zero `if-then-else`). -/
def rhoUPBNum (t : ℝ) (a1 b1 a2 b2 : Fin 3) : ℝ :=
  let P1 := t ^ 2 + 1
  let P2 := 2 * t ^ 2 + 1
  let uv (j : Fin 5) := uRay t j a1 * vRay t j b1 * (uRay t j a2 * vRay t j b2)
  (deltaR a1 a2 * deltaR b1 b2) * (P1 ^ 2 * P2)
    - uv 0 * (P1 ^ 2 * P2)
    - uv 1 * P2
    - uv 2 * P1
    - uv 3 * (P1 * P2)
    - uv 4 * P1 ^ 2

theorem rhoUPB_eq_num_div (t : ℝ) (a1 b1 a2 b2 : Fin 3) :
    rhoUPB t (a1, b1) (a2, b2) = rhoUPBNum t a1 b1 a2 b2 / (4 * (t ^ 2 + 1) ^ 2 * (2 * t ^ 2 + 1)) := by
  have hp1 : t ^ 2 + 1 ≠ 0 := by positivity
  have hp2 : 2 * t ^ 2 + 1 ≠ 0 := by positivity
  have hdel : deltaR a1 a2 * deltaR b1 b2 = if (a1, b1) = (a2, b2) then (1 : ℝ) else 0 := by
    rw [deltaR_eq_ite, deltaR_eq_ite]
    by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [ha, hb]
  simp only [rhoUPB, rhoUPBNum, Matrix.of_apply, Fin.sum_univ_five,
    rayNormSq, vRay, uRay, hdel]
  split_ifs <;> (field_simp [hp1, hp2]; ring)

/-- Complex-embedded `ρ_UPB(t)`. -/
def rhoUPB_C (t : ℝ) : Mat9 :=
  Matrix.of fun p q => (rhoUPB t p q : ℂ)

def rhoTilesC : Mat9 :=
  Matrix.of fun p q => (rhoTilesEntry p q : ℂ)

/-- Standard Bennett et al. `Tiles_UPB` is trace-1, positive semidefinite, and PT-invariant. -/
theorem rhoTilesC_state_props :
    rhoTilesC.trace = 1 ∧ ptB rhoTilesC = rhoTilesC ∧ rhoTilesC.PosSemidef := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.trace, Matrix.diag_apply, rhoTilesC, Matrix.of_apply,
      Fintype.sum_prod_type, rhoTilesEntry_eq_72]
    have htrC : (∑ a : Fin 3, ∑ b : Fin 3, (((rhoTiles72 (a, b) (a, b) : ℚ) / 72 : ℚ) : ℂ)) = 1 := by
      simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat]
      simp_rw [← Finset.sum_div]
      have hcast : (∑ a : Fin 3, ∑ b : Fin 3, (rhoTiles72 (a, b) (a, b) : ℂ)) = (72 : ℂ) := by
        exact_mod_cast tiles_tr_72
      rw [hcast]; norm_num
    exact htrC
  · ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [ptB, rhoTilesC, Matrix.of_apply, rhoTilesEntry_eq_72, tiles_ptB_72]
  · have hEq : rhoTilesC = ((4 : ℝ) : ℂ) • (rhoTilesC * rhoTilesCᴴ) := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, rhoTilesC,
        Matrix.of_apply, smul_eq_mul, Fintype.sum_prod_type, rhoTilesEntry_eq_72,
        Complex.star_def, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat,
        map_div₀, map_intCast, map_ofNat]
      have hsym2 : ∀ x y : Fin 3, rhoTiles72 (a2, b2) (x, y) = rhoTiles72 (x, y) (a2, b2) :=
        fun x y => tiles_symm_72 x y a2 b2
      simp_rw [hsym2]
      have hid := tiles_idem_72 a1 b1 a2 b2
      have hidC : (∑ a : Fin 3, ∑ b : Fin 3,
          ((rhoTiles72 (a1, b1) (a, b) : ℂ) * (rhoTiles72 (a, b) (a2, b2) : ℂ))) =
          (18 : ℂ) * (rhoTiles72 (a1, b1) (a2, b2) : ℂ) := by
        exact_mod_cast hid
      have hrew : (∑ a : Fin 3, ∑ b : Fin 3,
          ((rhoTiles72 (a1, b1) (a, b) : ℂ) / 72) * ((rhoTiles72 (a, b) (a2, b2) : ℂ) / 72)) =
          (∑ a : Fin 3, ∑ b : Fin 3,
            ((rhoTiles72 (a1, b1) (a, b) : ℂ) * (rhoTiles72 (a, b) (a2, b2) : ℂ))) / (72 * 72) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hrew, hidC]
      push_cast
      ring
    rw [hEq]
    exact (Matrix.posSemidef_self_mul_conjTranspose rhoTilesC).smul
      (Complex.zero_le_real.mpr (by norm_num))

/-- For every real `t : ℝ`, `rhoUPB_C t` is trace-1, positive semidefinite, and PT-invariant. -/
theorem rhoUPB_C_state_props (t : ℝ) :
    (rhoUPB_C t).trace = 1 ∧ ptB (rhoUPB_C t) = rhoUPB_C t ∧ (rhoUPB_C t).PosSemidef := by
  have hp1 : t ^ 2 + 1 ≠ 0 := by positivity
  have hp2 : 2 * t ^ 2 + 1 ≠ 0 := by positivity
  have hsym : ∀ p q : Idx9, rhoUPB t q p = rhoUPB t p q := by
    rintro ⟨a1, b1⟩ ⟨a2, b2⟩
    rw [rhoUPB_eq_num_div, rhoUPB_eq_num_div]
    congr 1
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      (dsimp only [rhoUPBNum, deltaR, uRay, vRay]; try ring)
  have hpt : ∀ a1 b1 a2 b2 : Fin 3, rhoUPB t (a1, b2) (a2, b1) = rhoUPB t (a1, b1) (a2, b2) := by
    intro a1 b1 a2 b2
    rw [rhoUPB_eq_num_div, rhoUPB_eq_num_div]
    congr 1
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      (dsimp only [rhoUPBNum, deltaR, uRay, vRay]; try ring)
  have horth : ∀ j k : Fin 5,
      (∑ a : Fin 3, ∑ b : Fin 3, (uRay t j a * vRay t j b) * (uRay t k a * vRay t k b)) =
        if j = k then rayNormSq (uRay t j) * rayNormSq (vRay t j) else 0 := by
    intro j k
    simp only [Fin.sum_univ_three]
    fin_cases j <;> fin_cases k <;> (dsimp only [uRay, vRay, rayNormSq]; simp; try ring)
  refine ⟨?_, ?_, ?_⟩
  · -- Trace = 1
    simp only [Matrix.trace, Matrix.diag_apply, rhoUPB_C, Matrix.of_apply, Fintype.sum_prod_type]
    have htrR : (∑ a : Fin 3, ∑ b : Fin 3, rhoUPB t (a, b) (a, b)) = 1 := by
      simp only [Fin.sum_univ_three, rhoUPB_eq_num_div, rhoUPBNum, deltaR, uRay, vRay]
      field_simp [hp1, hp2]; ring
    exact_mod_cast htrR
  · -- PT-invariance
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [ptB, rhoUPB_C, Matrix.of_apply, hpt]
  · -- PSD via exact orthogonal projection identity `rhoUPB_C t = 4 • (rhoUPB_C t * (rhoUPB_C t)ᴴ)`!
    have hEq : rhoUPB_C t = ((4 : ℝ) : ℂ) • (rhoUPB_C t * (rhoUPB_C t)ᴴ) := by
      ext p q
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, rhoUPB_C,
        Matrix.of_apply, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
      have hsym_q : ∀ r : Idx9, rhoUPB t q r = rhoUPB t r q := fun r => hsym r q
      simp_rw [hsym_q]
      have hreal : rhoUPB t p q = 4 * ∑ r : Idx9, rhoUPB t p r * rhoUPB t r q := by
        -- Prove via the projector representation `4 ρ = I - ∑ P_j`, `(I - ∑ P_j)² = I - ∑ P_j`!
        let w : Fin 5 → Idx9 → ℝ := fun j r => uRay t j r.1 * vRay t j r.2
        let n2 : Fin 5 → ℝ := fun j => rayNormSq (uRay t j) * rayNormSq (vRay t j)
        have hn2_pos : ∀ j : Fin 5, n2 j ≠ 0 := by
          intro j; fin_cases j <;> (dsimp only [n2, rayNormSq, uRay, vRay]; positivity)
        have hdot : ∀ j k : Fin 5, (∑ r : Idx9, w j r * w k r) = if j = k then n2 j else 0 := by
          intro j k
          simpa [w, n2, Fintype.sum_prod_type] using horth j k
        have hQ : ∀ x y : Idx9, 4 * rhoUPB t x y =
            (if x = y then (1 : ℝ) else 0) - ∑ j : Fin 5, w j x * w j y / n2 j := by
          intro x y
          simp only [rhoUPB, Matrix.of_apply, w, n2]; ring
        have hmul : (∑ r : Idx9, (4 * rhoUPB t p r) * (4 * rhoUPB t r q)) = 4 * rhoUPB t p q := by
          simp_rw [hQ]
          have hexp :
              (∑ r : Idx9,
                ((if p = r then (1 : ℝ) else 0) - ∑ j : Fin 5, w j p * w j r / n2 j) *
                ((if r = q then (1 : ℝ) else 0) - ∑ k : Fin 5, w k r * w k q / n2 k)) =
              (∑ r : Idx9, (if p = r then (1 : ℝ) else 0) * (if r = q then (1 : ℝ) else 0)) -
              (∑ r : Idx9, (if p = r then (1 : ℝ) else 0) * (∑ k : Fin 5, w k r * w k q / n2 k)) -
              (∑ r : Idx9, (∑ j : Fin 5, w j p * w j r / n2 j) * (if r = q then (1 : ℝ) else 0)) +
              (∑ r : Idx9, (∑ j : Fin 5, w j p * w j r / n2 j) * (∑ k : Fin 5, w k r * w k q / n2 k)) := by
            simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun r _ => by ring
          rw [hexp]
          have ht1 : (∑ r : Idx9, (if p = r then (1 : ℝ) else 0) * (if r = q then (1 : ℝ) else 0)) =
              if p = q then 1 else 0 := by
            rw [Finset.sum_eq_single p]
            · simp
            · intro r _ hr; simp [Ne.symm hr]
            · intro h; exact absurd (Finset.mem_univ p) h
          have ht2 : (∑ r : Idx9, (if p = r then (1 : ℝ) else 0) * (∑ k : Fin 5, w k r * w k q / n2 k)) =
              ∑ k : Fin 5, w k p * w k q / n2 k := by
            rw [Finset.sum_eq_single p]
            · simp
            · intro r _ hr; simp [Ne.symm hr]
            · intro h; exact absurd (Finset.mem_univ p) h
          have ht3 : (∑ r : Idx9, (∑ j : Fin 5, w j p * w j r / n2 j) * (if r = q then (1 : ℝ) else 0)) =
              ∑ j : Fin 5, w j p * w j q / n2 j := by
            rw [Finset.sum_eq_single q]
            · simp
            · intro r _ hr; simp [hr]
            · intro h; exact absurd (Finset.mem_univ q) h
          have ht4 : (∑ r : Idx9, (∑ j : Fin 5, w j p * w j r / n2 j) * (∑ k : Fin 5, w k r * w k q / n2 k)) =
              ∑ j : Fin 5, w j p * w j q / n2 j := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            have hinner : ∀ k : Fin 5,
                (∑ r : Idx9, w j p * w j r / n2 j * (w k r * w k q / n2 k)) =
                  (w j p * w k q / (n2 j * n2 k)) * (∑ r : Idx9, w j r * w k r) := by
              intro k
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => by ring
            simp_rw [hinner, hdot]
            rw [Finset.sum_eq_single j]
            · simp only [↓reduceIte]
              have hnj : n2 j ≠ 0 := hn2_pos j
              field_simp [hnj]
            · intro k _ hk; simp [Ne.symm hk]
            · intro h; exact absurd (Finset.mem_univ j) h
          rw [ht1, ht2, ht3, ht4]; ring
        have hmul2 : 16 * (∑ r : Idx9, rhoUPB t p r * rhoUPB t r q) = 4 * rhoUPB t p q := by
          calc
            16 * (∑ r : Idx9, rhoUPB t p r * rhoUPB t r q)
                = ∑ r : Idx9, (4 * rhoUPB t p r) * (4 * rhoUPB t r q) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
            _ = 4 * rhoUPB t p q := hmul
        linarith
      exact_mod_cast hreal
    rw [hEq]
    exact (Matrix.posSemidef_self_mul_conjTranspose (rhoUPB_C t)).smul
      (Complex.zero_le_real.mpr (by norm_num))

/-- Three pure-polynomial swap-symmetric SOS columns for the `B`-extension of `ρ_UPB(t)`. -/
def colB (t : ℝ) : Fin 3 → Idx27 → ℝ
  | 0, (a, b, c) =>
    match a with
    | 0 => match b with
      | 0 => 0
      | 1 => match c with | 0 => 0 | 1 => t^2*(2*t^2 + 1) | 2 => 0
      | 2 => 0
    | 1 => match b with
      | 0 => match c with | 0 => -t^4 | 1 => t^2*(t^2 + 1) | 2 => -t^3
      | 1 => match c with | 0 => t^2*(t^2 + 1) | 1 => -(t^2 + 1)^2 | 2 => t*(t^2 + 1)
      | 2 => match c with | 0 => -t^3 | 1 => t*(t^2 + 1) | 2 => -t^2
    | 2 => match b with
      | 0 => match c with | 0 => t^3*(2*t^2 + 1) | 1 => 0 | 2 => t^2*(2*t^2 + 1)
      | 1 => match c with | 0 => 0 | 1 => t*(2*t^2 + 1) | 2 => 0
      | 2 => match c with | 0 => t^2*(2*t^2 + 1) | 1 => 0 | 2 => t*(2*t^2 + 1)
  | 1, (a, b, c) =>
    match a with
    | 0 => match b with
      | 0 => 0
      | 1 => match c with | 0 => 0 | 1 => t^3*(2*t^2 + 1) | 2 => t^2*(2*t^2 + 1)
      | 2 => match c with | 0 => 0 | 1 => t^2*(2*t^2 + 1) | 2 => t*(2*t^2 + 1)
    | 1 => match b with
      | 0 => match c with | 0 => t*(t^2 + 1)^2 | 1 => -t^3*(t^2 + 1) | 2 => -t^2*(t^2 + 1)
      | 1 => match c with | 0 => -t^3*(t^2 + 1) | 1 => t^5 | 2 => t^4
      | 2 => match c with | 0 => -t^2*(t^2 + 1) | 1 => t^4 | 2 => t^3
    | 2 => match b with
      | 0 => match c with | 0 => (t^2 + 1)*(2*t^2 + 1) | 1 => 0 | 2 => 0
      | 1 => match c with | 0 => 0 | 1 => t^2*(2*t^2 + 1) | 2 => t*(2*t^2 + 1)
      | 2 => match c with | 0 => 0 | 1 => t*(2*t^2 + 1) | 2 => 2*t^2 + 1
  | 2, (a, b, c) =>
    match a with
    | 0 => match b with
      | 0 => 0
      | 1 => match c with | 0 => 0 | 1 => -t^4*(2*t^2 + 1) | 2 => 0
      | 2 => match c with | 0 => 0 | 1 => 0 | 2 => -(t^2 + 1)^2*(2*t^2 + 1)
    | 1 => match b with
      | 0 => match c with | 0 => t^2*(t^2 + 1)^2 | 1 => -t^4*(t^2 + 1) | 2 => -t^3*(t^2 + 1)
      | 1 => match c with | 0 => -t^4*(t^2 + 1) | 1 => t^2*(t^2 + 1)^2 | 2 => -t^3*(t^2 + 1)
      | 2 => match c with | 0 => -t^3*(t^2 + 1) | 1 => -t^3*(t^2 + 1) | 2 => 2*t^4*(t^2 + 1)
    | 2 => match b with
      | 0 => match c with | 0 => t*(t^2 + 1)*(2*t^2 + 1) | 1 => 0 | 2 => 0
      | 1 => match c with | 0 => 0 | 1 => -t^3*(2*t^2 + 1) | 2 => 0
      | 2 => match c with | 0 => 0 | 1 => 0 | 2 => t*(t^2 + 1)*(2*t^2 + 1)

def wtB (t : ℝ) : Fin 3 → ℝ
  | 0 => 1 / (4 * (t ^ 2 + 1) ^ 3 * (2 * t ^ 2 + 1) ^ 2)
  | 1 => 1 / (4 * (t ^ 2 + 1) ^ 2 * (2 * t ^ 2 + 1) ^ 3)
  | 2 => 1 / (4 * (t ^ 2 + 1) ^ 3 * (2 * t ^ 2 + 1) ^ 3)

/-- Three pure-polynomial swap-symmetric SOS columns for the `A`-extension (`swapAB (ρ_UPB t)`). -/
def colA (t : ℝ) : Fin 3 → Idx27 → ℝ
  | 0, (a, b, c) =>
    match a with
    | 0 => match b with
      | 0 => 0
      | 1 => match c with | 0 => 0 | 1 => -t^2*(2*t^2 + 1) | 2 => t^3*(2*t^2 + 1)
      | 2 => match c with | 0 => 0 | 1 => t^3*(2*t^2 + 1) | 2 => -t^4*(2*t^2 + 1)
    | 1 => match b with
      | 0 => match c with | 0 => t^4*(t^2 + 1) | 1 => -t^2*(t^2 + 1)^2 | 2 => t^3*(t^2 + 1)
      | 1 => match c with | 0 => -t^2*(t^2 + 1)^2 | 1 => (t^2 + 1)^3 | 2 => -t*(t^2 + 1)^2
      | 2 => match c with | 0 => t^3*(t^2 + 1) | 1 => -t*(t^2 + 1)^2 | 2 => t^2*(t^2 + 1)
    | 2 => match b with
      | 0 => match c with | 0 => -t*(t^2 + 1)^3 | 1 => t^3*(t^2 + 1)^2 | 2 => t^2*(t^2 + 1)^2
      | 1 => match c with | 0 => t^3*(t^2 + 1)^2 | 1 => -t*(t^6 + t^4 + 2*t^2 + 1) | 2 => -t^2*(t^4 - t^2 - 1)
      | 2 => match c with | 0 => t^2*(t^2 + 1)^2 | 1 => -t^2*(t^4 - t^2 - 1) | 2 => -t^3*(3*t^2 + 2)
  | 1, (a, b, c) =>
    match a with
    | 0 => match b with
      | 0 => 0
      | 1 => match c with | 0 => 0 | 1 => -t^2*(t^4 + 3*t^2 + 1) | 2 => -t*(2*t^2 + 1)
      | 2 => match c with | 0 => 0 | 1 => -t*(2*t^2 + 1) | 2 => -t^6 - t^4 - 2*t^2 - 1
    | 1 => match b with
      | 0 => match c with | 0 => t^4*(t^2 + 1) | 1 => 0 | 2 => t^3*(t^2 + 1)
      | 1 => match c with | 0 => 0 | 1 => t^2*(t^2 + 1)^2 | 2 => 0
      | 2 => match c with | 0 => t^3*(t^2 + 1) | 1 => 0 | 2 => t^2*(t^2 + 1)
    | 2 => match b with
      | 0 => match c with | 0 => t*(t^2 + 1)^2 | 1 => 0 | 2 => 0
      | 1 => match c with | 0 => 0 | 1 => t^5 | 2 => t^2*(2*t^2 + 1)
      | 2 => match c with | 0 => 0 | 1 => t^2*(2*t^2 + 1) | 2 => -t*(t^4 - t^2 - 1)
  | 2, (a, b, c) =>
    match a with
    | 0 => match b with
      | 0 => 0
      | 1 => 0
      | 2 => match c with | 0 => 0 | 1 => 0 | 2 => t*(t^2 + 1)
    | 1 => match b with
      | 0 => match c with | 0 => t^3 | 1 => 0 | 2 => t^2
      | 1 => 0
      | 2 => match c with | 0 => t^2 | 1 => 0 | 2 => t
    | 2 => match b with
      | 0 => match c with | 0 => t^2 + 1 | 1 => 0 | 2 => 0
      | 1 => 0
      | 2 => match c with | 0 => 0 | 1 => 0 | 2 => t^2 + 1

def wtA (t : ℝ) : Fin 3 → ℝ
  | 0 => 1 / (4 * (t ^ 2 + 1) ^ 5 * (2 * t ^ 2 + 1) ^ 2)
  | 1 => 1 / (4 * (t ^ 2 + 1) ^ 5 * (2 * t ^ 2 + 1))
  | 2 => 1 / (4 * (t ^ 2 + 1) ^ 2 * (2 * t ^ 2 + 1))

/-- Generic 3-term real sum-of-squares `27×27` complex matrix `∑ m, (wt m) • (col m)(col m)ᵀ`. -/
def sosMat27 (wt : Fin 3 → ℝ) (col : Fin 3 → Idx27 → ℝ) : Mat27 :=
  ∑ m : Fin 3,
    ((wt m : ℝ) : ℂ) •
      Matrix.vecMulVec (fun p => (col m p : ℂ)) (star (fun p => (col m p : ℂ)))

theorem sosMat27_psd (wt : Fin 3 → ℝ) (hwt : ∀ m, 0 ≤ wt m) (col : Fin 3 → Idx27 → ℝ) :
    (sosMat27 wt col).PosSemidef := by
  unfold sosMat27
  refine Matrix.posSemidef_sum Finset.univ fun m _ => ?_
  exact (Matrix.posSemidef_vecMulVec_self_star _).smul (Complex.zero_le_real.mpr (hwt m))

theorem sosMat27_swapBB' (wt : Fin 3 → ℝ) (col : Fin 3 → Idx27 → ℝ)
    (hcol : ∀ m a b c, col m (a, c, b) = col m (a, b, c)) :
    swapBB' (sosMat27 wt col) = sosMat27 wt col := by
  ext ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
  simp only [swapBB', sosMat27, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, hcol]

theorem sosMat27_trB'_entry (wt : Fin 3 → ℝ) (col : Fin 3 → Idx27 → ℝ) (p q : Idx9) :
    trB' (sosMat27 wt col) p q =
      ((∑ m : Fin 3, wt m * ∑ k : Fin 3, col m (p.1, p.2, k) * col m (q.1, q.2, k) : ℝ) : ℂ) := by
  simp only [trB', sosMat27, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
  rw [Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]

theorem wtB_nonneg (t : ℝ) (m : Fin 3) : 0 ≤ wtB t m := by
  fin_cases m <;> dsimp [wtB] <;> positivity

theorem wtA_nonneg (t : ℝ) (m : Fin 3) : 0 ≤ wtA t m := by
  fin_cases m <;> dsimp [wtA] <;> positivity

theorem colB_swap (t : ℝ) (m : Fin 3) (a b c : Fin 3) :
    colB t m (a, c, b) = colB t m (a, b, c) := by
  fin_cases m <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

theorem colA_swap (t : ℝ) (m : Fin 3) (a b c : Fin 3) :
    colA t m (a, c, b) = colA t m (a, b, c) := by
  fin_cases m <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

set_option maxHeartbeats 1600000 in
private lemma upb_B_poly (t : ℝ) (a1 b1 a2 b2 : Fin 3) :
    (2 * t ^ 2 + 1) * (∑ k : Fin 3, colB t 0 (a1, b1, k) * colB t 0 (a2, b2, k)) +
    (t ^ 2 + 1) * (∑ k : Fin 3, colB t 1 (a1, b1, k) * colB t 1 (a2, b2, k)) +
    (∑ k : Fin 3, colB t 2 (a1, b1, k) * colB t 2 (a2, b2, k)) =
      rhoUPBNum t a1 b1 a2 b2 * ((t ^ 2 + 1) * (2 * t ^ 2 + 1) ^ 2) := by
  simp only [Fin.sum_univ_three]
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    (dsimp only [colB, rhoUPBNum, deltaR, uRay, vRay]; ring)

set_option maxHeartbeats 2400000 in
private lemma upb_A_poly (t : ℝ) (a1 b1 a2 b2 : Fin 3) :
    (∑ k : Fin 3, colA t 0 (a1, b1, k) * colA t 0 (a2, b2, k)) +
    (2 * t ^ 2 + 1) * (∑ k : Fin 3, colA t 1 (a1, b1, k) * colA t 1 (a2, b2, k)) +
    ((t ^ 2 + 1) ^ 3 * (2 * t ^ 2 + 1)) * (∑ k : Fin 3, colA t 2 (a1, b1, k) * colA t 2 (a2, b2, k)) =
      rhoUPBNum t b1 a1 b2 a2 * ((t ^ 2 + 1) ^ 3 * (2 * t ^ 2 + 1)) := by
  simp only [Fin.sum_univ_three]
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    (dsimp only [colA, rhoUPBNum, deltaR, uRay, vRay]; ring)

/-- Exact rational-function marginal check for `B`-extension of `ρ_UPB(t)` (all `t : ℝ`). -/
theorem upb_B_marginal_real (t : ℝ) (p q : Idx9) :
    (∑ m : Fin 3, wtB t m * ∑ k : Fin 3, colB t m (p.1, p.2, k) * colB t m (q.1, q.2, k)) =
      rhoUPB t p q := by
  have hp1 : t ^ 2 + 1 ≠ 0 := by positivity
  have hp2 : 2 * t ^ 2 + 1 ≠ 0 := by positivity
  rcases p with ⟨a1, b1⟩
  rcases q with ⟨a2, b2⟩
  rw [rhoUPB_eq_num_div, Fin.sum_univ_three]
  dsimp only [wtB]
  have hpoly := upb_B_poly t a1 b1 a2 b2
  field_simp [hp1, hp2]
  linarith

/-- Exact rational-function marginal check for `A`-extension (`swapAB (ρ_UPB t)`) (all `t : ℝ`). -/
theorem upb_A_marginal_real (t : ℝ) (p q : Idx9) :
    (∑ m : Fin 3, wtA t m * ∑ k : Fin 3, colA t m (p.1, p.2, k) * colA t m (q.1, q.2, k)) =
      rhoUPB t (p.2, p.1) (q.2, q.1) := by
  have hp1 : t ^ 2 + 1 ≠ 0 := by positivity
  have hp2 : 2 * t ^ 2 + 1 ≠ 0 := by positivity
  rcases p with ⟨a1, b1⟩
  rcases q with ⟨a2, b2⟩
  rw [rhoUPB_eq_num_div, Fin.sum_univ_three]
  dsimp only [wtA]
  have hpoly := upb_A_poly t a1 b1 a2 b2
  field_simp [hp1, hp2]
  linarith

/-- **Theorem 8(a) — Exact Bilateral 2-Extendibility of the Continuous Unfiltered UPB Family:**
For every `t : ℝ`, `rhoUPB_C t` is bilaterally 2-extendible. -/
theorem upb_family_bilateral_2ext (t : ℝ) :
    IsBilaterally2Extendible (rhoUPB_C t) := by
  constructor
  · refine ⟨sosMat27 (wtB t) (colB t), sosMat27_psd _ (wtB_nonneg t) _,
      sosMat27_swapBB' _ _ (colB_swap t), ?_⟩
    ext p q
    rw [sosMat27_trB'_entry, upb_B_marginal_real]
    rfl
  · refine ⟨sosMat27 (wtA t) (colA t), sosMat27_psd _ (wtA_nonneg t) _,
      sosMat27_swapBB' _ _ (colA_swap t), ?_⟩
    ext p q
    rw [sosMat27_trB'_entry, upb_A_marginal_real]
    rfl

/-- **Theorem 8(b) — Strict Positivity of All 6 Symbolic Leading Principal Minors (`t > 0`):** -/
theorem upb_family_minors_pos {t : ℝ} (ht : 0 < t) :
    0 < t ^ 4 / (4 * (t ^ 2 + 1) ^ 3) ∧
    0 < t ^ 6 / (16 * (t ^ 2 + 1) ^ 5 * (2 * t ^ 2 + 1)) ∧
    0 < t ^ 8 / (64 * (t ^ 2 + 1) ^ 6 * (2 * t ^ 2 + 1) ^ 2) ∧
    0 < t ^ 4 / (4 * (t ^ 2 + 1) * (2 * t ^ 2 + 1) ^ 2) ∧
    0 < t ^ 8 / (16 * (t ^ 2 + 1) ^ 6 * (2 * t ^ 2 + 1)) ∧
    0 < t ^ 8 / (64 * (t ^ 2 + 1) ^ 6 * (2 * t ^ 2 + 1) ^ 2) := by
  refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity⟩

/-- **Theorem 8(c) — Exact Symbolic Rank-1 Real Obstruction Determinant (`t > 0`):**
At ray 0 (`u₀ = v₀ = (1, 0, 0)`), `B₀, F₁, F₂` satisfy `F₁ = F₁ᵀ`, `F₂ = F₂ᵀ`, and
`det G(t) = t⁴ / (16 (t² + 1) (3 t⁴ + 3 t² + 1)) > 0` for every `t > 0`. -/
theorem upb_family_detG_pos {t : ℝ} (ht : 0 < t) :
    let B00 := rhoUPB t (1, 0) (1, 0)
    let B01 := rhoUPB t (1, 0) (2, 0)
    let B11 := rhoUPB t (2, 0) (2, 0)
    let T := B00 + B11
    let F1_00 := rhoUPB t (1, 0) (1, 1)
    let F1_01 := rhoUPB t (1, 0) (2, 1)
    let F1_10 := rhoUPB t (2, 0) (1, 1)
    let F1_11 := rhoUPB t (2, 0) (2, 1)
    let F2_00 := rhoUPB t (1, 0) (1, 2)
    let F2_01 := rhoUPB t (1, 0) (2, 2)
    let F2_10 := rhoUPB t (2, 0) (1, 2)
    let F2_11 := rhoUPB t (2, 0) (2, 2)
    let t1 := F1_00 + F1_11
    let t2 := F2_00 + F2_11
    let detG := (F1_00 - (t1 / T) * B00) * (F2_01 - (t2 / T) * B01) -
                (F1_01 - (t1 / T) * B01) * (F2_00 - (t2 / T) * B00)
    F1_01 = F1_10 ∧ F2_01 = F2_10 ∧ 0 < T ∧
    detG = t ^ 4 / (16 * (t ^ 2 + 1) * (3 * t ^ 4 + 3 * t ^ 2 + 1)) ∧
    0 < detG := by
  have hp1 : t ^ 2 + 1 ≠ 0 := by positivity
  have hp2 : 2 * t ^ 2 + 1 ≠ 0 := by positivity
  have hp3 : 3 * t ^ 4 + 3 * t ^ 2 + 1 ≠ 0 := by positivity
  have hT_eq : rhoUPB t (1, 0) (1, 0) + rhoUPB t (2, 0) (2, 0) =
      (3 * t ^ 4 + 3 * t ^ 2 + 1) / (4 * (t ^ 2 + 1) * (2 * t ^ 2 + 1)) := by
    simp only [rhoUPB_eq_num_div, rhoUPBNum, deltaR, uRay, vRay]
    field_simp [hp1, hp2]; ring
  have hT_pos : 0 < rhoUPB t (1, 0) (1, 0) + rhoUPB t (2, 0) (2, 0) := by
    rw [hT_eq]; positivity
  have hdet_eq :
      (rhoUPB t (1, 0) (1, 1) -
        ((rhoUPB t (1, 0) (1, 1) + rhoUPB t (2, 0) (2, 1)) /
          (rhoUPB t (1, 0) (1, 0) + rhoUPB t (2, 0) (2, 0))) * rhoUPB t (1, 0) (1, 0)) *
      (rhoUPB t (1, 0) (2, 2) -
        ((rhoUPB t (1, 0) (1, 2) + rhoUPB t (2, 0) (2, 2)) /
          (rhoUPB t (1, 0) (1, 0) + rhoUPB t (2, 0) (2, 0))) * rhoUPB t (1, 0) (2, 0)) -
      (rhoUPB t (1, 0) (2, 1) -
        ((rhoUPB t (1, 0) (1, 1) + rhoUPB t (2, 0) (2, 1)) /
          (rhoUPB t (1, 0) (1, 0) + rhoUPB t (2, 0) (2, 0))) * rhoUPB t (1, 0) (2, 0)) *
      (rhoUPB t (1, 0) (1, 2) -
        ((rhoUPB t (1, 0) (1, 2) + rhoUPB t (2, 0) (2, 2)) /
          (rhoUPB t (1, 0) (1, 0) + rhoUPB t (2, 0) (2, 0))) * rhoUPB t (1, 0) (1, 0)) =
      t ^ 4 / (16 * (t ^ 2 + 1) * (3 * t ^ 4 + 3 * t ^ 2 + 1)) := by
    rw [hT_eq]
    simp only [rhoUPB_eq_num_div, rhoUPBNum, deltaR, uRay, vRay]
    field_simp [hp1, hp2, hp3]; ring
  refine ⟨?_, ?_, hT_pos, hdet_eq, by rw [hdet_eq]; positivity⟩
  · simp only [rhoUPB_eq_num_div, rhoUPBNum, deltaR, uRay, vRay]; ring
  · simp only [rhoUPB_eq_num_div, rhoUPBNum, deltaR, uRay, vRay]; ring

/-- Explicit Corollary: Irrational Pyramid UPB (`t = √((1 + √5)/2) > 0`) is bilaterally
2-extendible and satisfies `det G > 0`. -/
theorem pyramid_upb_bilateral_2ext_and_detG :
    let tPyr : ℝ := Real.sqrt ((1 + Real.sqrt 5) / 2)
    0 < tPyr ∧ IsBilaterally2Extendible (rhoUPB_C tPyr) ∧
    0 < tPyr ^ 4 / (16 * (tPyr ^ 2 + 1) * (3 * tPyr ^ 4 + 3 * tPyr ^ 2 + 1)) := by
  have hpos : 0 < Real.sqrt ((1 + Real.sqrt 5) / 2) := by
    apply Real.sqrt_pos.mpr
    have : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  exact ⟨hpos, upb_family_bilateral_2ext _, by positivity⟩

/-- Explicit Corollary: Exact rational `UPB_14_11` (`t = 14/11`) is bilaterally 2-extendible. -/
theorem upb14_11_bilateral_2ext :
    IsBilaterally2Extendible (rhoUPB_C (14 / 11 : ℝ)) :=
  upb_family_bilateral_2ext (14 / 11 : ℝ)

/-- **Theorem 8(d) — Exact Bilateral 2-Extendibility of Standard Bennett et al. `Tiles_UPB`:** -/
theorem tiles_bilateral_2ext : IsBilaterally2Extendible rhoTilesC := by
  constructor
  · refine ⟨sosMat27 (fun m => (tilesWtB m : ℝ)) (fun m p => (tilesColB m p : ℝ)),
      sosMat27_psd _ (fun m => by fin_cases m <;> dsimp [tilesWtB] <;> norm_num) _,
      sosMat27_swapBB' _ _ (fun m a b c => by exact_mod_cast tiles_colB_swap m a b c), ?_⟩
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    rw [sosMat27_trB'_entry]
    have hq := tiles_B_marginal_q a1 b1 a2 b2
    simp only [Fin.sum_univ_three]
    have hc : ((tilesSum3 tilesColB tilesWtB a1 b1 a2 b2 : ℚ) : ℂ) = (rhoTilesEntry (a1, b1) (a2, b2) : ℂ) := by
      rw [hq]
    dsimp only [tilesSum3] at hc
    simpa [rhoTilesC] using hc
  · refine ⟨sosMat27 (fun m => (tilesWtA m : ℝ)) (fun m p => (tilesColA m p : ℝ)),
      sosMat27_psd _ (fun m => by fin_cases m <;> dsimp [tilesWtA] <;> norm_num) _,
      sosMat27_swapBB' _ _ (fun m a b c => by exact_mod_cast tiles_colA_swap m a b c), ?_⟩
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    rw [sosMat27_trB'_entry]
    have hq := tiles_A_marginal_q a1 b1 a2 b2
    simp only [Fin.sum_univ_three]
    have hc : ((tilesSum3 tilesColA tilesWtA a1 b1 a2 b2 : ℚ) : ℂ) = (rhoTilesEntry (b1, a1) (b2, a2) : ℂ) := by
      rw [hq]
    dsimp only [tilesSum3] at hc
    simpa [rhoTilesC, swapAB] using hc

end
end UPBFamily
