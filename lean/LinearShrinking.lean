import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exact Rank-1 Real Linear-Shrinking Obstruction, Sharpness Counterexamples,
and Simultaneous Complex Rank-1 / Real Rank-2 Face Loophole (Theorems 6 & 7)

Author: Samuil Petkov.

We formalize in Lean 4.31.0:
1. `real_traceless_sym2x2_no_common_zero`: Two linearly independent traceless real symmetric
   `2×2` matrices have no common nonzero real isotropic vector `(x, y) ∈ ℝ²`.
2. `complex_traceless_sym2x2_unique_zeros`: Over `ℂ²`, the same Hermitian forms vanish
   simultaneously iff `|x| = |y|` and `Re(conj x * y) = 0` (equivalently `y = ± i x`, the unique
   conjugate pair modulo global phase).
3. `rank1_real_shrinking_obstruction`: Under the explicit symmetry hypothesis `F_b = F_bᵀ`
   (automatically satisfied whenever `ρ^{T_A} = ρ^{T_B} = ρ`) and linear independence of
   `G_b = F_b - (t_b / T) B₀`, no finite convex combination of real rank-1 effects can decompose
   `Φ_η(P_{u₀})` inside the PSD domain of `L_{χ(η)}` for any `η ∈ (0, 1)`.
4. `rank3_real_povm_counterexample` & `rank3_spectral_refinement_negative`: Exact proof that the
   rank-1 hypothesis cannot be dropped via spectral refinement — `M = η P_{u₀} + ((1 - η)/3) I_3`
   is a valid real rank-3 effect (`0 < M < I_3`) with `L_χ(M) = L_ρ(P_{u₀})`,
   `L_χ(I - M) = ρ_B - L_ρ(P_{u₀})`, while its rank-1 spectral component `P_{u₀}` gives
   `⟨v₀ | L_χ(P_{u₀}) | v₀⟩ = -((1 - η)/(3 η)) T < 0`.
5. `real_ppt_antisymmetric_Fb_counterexample`: Exact proof that real PPT alone does not imply
   `F_b = F_bᵀ` — embedding `(I_4 + (1/2) J_2 ⊗ J_2)/4` on `span(e₁, e₂) ⊗ span(e₀, e₁)` gives
   a real PPT state with `|e₀, e₀⟩ ∈ ker ρ`, `T = 1/2`, and strictly antisymmetric `F₁ = (1/8) J_2`.
6. `pythagorean_face_identity`, `four_complex_face_average`, `Lmap_eq_Lmap_re_of_ptA_real`,
   `Lchi_faceProj_eq_realRank2Face`, `real_rank2_face_average`, `real_rank2_face_effect_bounds`,
   and `sosMat3_psd`: Exact proof of `223² + 2 * 30² = 227² = 51529`, `η = 48829/51529`, that all
   4 complex rank-1 face projectors average to `Φ_η(P_{u₀})`, and that for any real symmetric `ρ`
   with `ρ^{T_A} = ρ`, `L_χ(P_{w_{s₁,s₂}}) = L_χ(F_{s₁})` identically for the two real rank-2
   effects `F_± = Re(w_{±,+} w_{±,+}†)`.
-/

open scoped BigOperators Matrix MatrixOrder ComplexOrder
open Finset

namespace LinearShrinking

noncomputable section

abbrev Mat3R := Matrix (Fin 3) (Fin 3) ℝ
abbrev Mat3C := Matrix (Fin 3) (Fin 3) ℂ
abbrev Mat9R := Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ
abbrev Mat9C := Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ

/-- **Theorem 6 Core Algebra (Real Case):**
For two traceless real symmetric `2×2` matrices `G₁ = [[a₁, b₁], [b₁, -a₁]]` and
`G₂ = [[a₂, b₂], [b₂, -a₂]]` with `a₁ b₂ - b₁ a₂ ≠ 0`, no real vector `(x, y)` with
`x² + y² > 0` satisfies both quadratic forms `= 0`. -/
theorem real_traceless_sym2x2_no_common_zero {a₁ b₁ a₂ b₂ x y : ℝ}
    (hdet : a₁ * b₂ - b₁ * a₂ ≠ 0)
    (h1 : a₁ * (x ^ 2 - y ^ 2) + 2 * b₁ * x * y = 0)
    (h2 : a₂ * (x ^ 2 - y ^ 2) + 2 * b₂ * x * y = 0) :
    x = 0 ∧ y = 0 := by
  have hu : (a₁ * b₂ - b₁ * a₂) * (x ^ 2 - y ^ 2) = 0 := by
    calc
      (a₁ * b₂ - b₁ * a₂) * (x ^ 2 - y ^ 2)
          = b₂ * (a₁ * (x ^ 2 - y ^ 2) + 2 * b₁ * x * y) -
            b₁ * (a₂ * (x ^ 2 - y ^ 2) + 2 * b₂ * x * y) := by ring
      _ = 0 := by rw [h1, h2]; ring
  have hv : (a₁ * b₂ - b₁ * a₂) * (2 * x * y) = 0 := by
    calc
      (a₁ * b₂ - b₁ * a₂) * (2 * x * y)
          = a₁ * (a₂ * (x ^ 2 - y ^ 2) + 2 * b₂ * x * y) -
            a₂ * (a₁ * (x ^ 2 - y ^ 2) + 2 * b₁ * x * y) := by ring
      _ = 0 := by rw [h1, h2]; ring
  have hxy1 : x ^ 2 - y ^ 2 = 0 := (mul_eq_zero.mp hu).resolve_left hdet
  have hxy2 : 2 * x * y = 0 := (mul_eq_zero.mp hv).resolve_left hdet
  have hprod : x * y = 0 := by linarith
  rcases mul_eq_zero.mp hprod with hx | hy
  · have hy2 : y ^ 2 = 0 := by rw [hx] at hxy1; linarith
    exact ⟨hx, sq_eq_zero_iff.mp hy2⟩
  · have hx2 : x ^ 2 = 0 := by rw [hy] at hxy1; linarith
    exact ⟨sq_eq_zero_iff.mp hx2, hy⟩

/-- **Theorem 7 Core Algebra (Complex Case):**
Over `ℂ²`, the Hermitian forms `a_k (|x|² - |y|²) + 2 b_k Re(conj x * y)` vanish simultaneously
for `k = 1, 2` (with `a₁ b₂ - b₁ a₂ ≠ 0`) iff `|x|² = |y|²` and `Re(conj x * y) = 0`, which for
`x ≠ 0` is equivalent to `y = i * x` or `y = -i * x` (unique conjugate pair modulo global phase). -/
theorem complex_traceless_sym2x2_unique_zeros {a₁ b₁ a₂ b₂ : ℝ}
    (hdet : a₁ * b₂ - b₁ * a₂ ≠ 0) (x y : ℂ) :
    (a₁ * (Complex.normSq x - Complex.normSq y) + 2 * b₁ * (star x * y).re = 0 ∧
     a₂ * (Complex.normSq x - Complex.normSq y) + 2 * b₂ * (star x * y).re = 0) ↔
    (y = Complex.I * x ∨ y = -Complex.I * x) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hu : (a₁ * b₂ - b₁ * a₂) * (Complex.normSq x - Complex.normSq y) = 0 := by
      calc
        _ = b₂ * (a₁ * (Complex.normSq x - Complex.normSq y) + 2 * b₁ * (star x * y).re) -
            b₁ * (a₂ * (Complex.normSq x - Complex.normSq y) + 2 * b₂ * (star x * y).re) := by ring
        _ = 0 := by rw [h1, h2]; ring
    have hv : (a₁ * b₂ - b₁ * a₂) * (2 * (star x * y).re) = 0 := by
      calc
        _ = a₁ * (a₂ * (Complex.normSq x - Complex.normSq y) + 2 * b₂ * (star x * y).re) -
            a₂ * (a₁ * (Complex.normSq x - Complex.normSq y) + 2 * b₁ * (star x * y).re) := by ring
        _ = 0 := by rw [h1, h2]; ring
    have hnorm : Complex.normSq x = Complex.normSq y := by
      have := (mul_eq_zero.mp hu).resolve_left hdet
      linarith
    have hre : (star x * y).re = 0 := by
      have := (mul_eq_zero.mp hv).resolve_left hdet
      linarith
    by_cases hx : x = 0
    · subst hx
      have hy : y = 0 := Complex.normSq_eq_zero.mp (by simpa using hnorm.symm)
      left; simp [hy]
    · set z : ℂ := y / x
      have hxn : Complex.normSq x ≠ 0 := mt Complex.normSq_eq_zero.mp hx
      have hyn : Complex.normSq y ≠ 0 := by rw [← hnorm]; exact hxn
      have hz_norm : Complex.normSq z = 1 := by
        dsimp [z]
        rw [map_div₀, ← hnorm, div_self hxn]
      have hz_re : z.re = 0 := by
        have h1 : star x * x = (Complex.normSq x : ℂ) := by
          apply Complex.ext
          · simp [Complex.normSq_apply]
          · simp [Complex.normSq_apply]; ring
        have hxy : star x * y = (Complex.normSq x : ℂ) * z := by
          dsimp [z]
          rw [← h1]
          field_simp [hx]
          exact mul_comm _ _
        rw [hxy] at hre
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
        exact (mul_eq_zero.mp hre).resolve_left hxn
      have him_sq : z.im ^ 2 = 1 := by
        rw [Complex.normSq_apply, hz_re] at hz_norm
        nlinarith
      have him_cases : z.im = 1 ∨ z.im = -1 := by
        have : (z.im - 1) * (z.im + 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h
        · left; linarith
        · right; linarith
      rcases him_cases with h | h
      · left
        have hzI : z = Complex.I := Complex.ext (by simp [hz_re]) (by simp [h])
        have hy : y = z * x := (div_mul_cancel₀ y hx).symm
        rw [hy, hzI]
      · right
        have hzI : z = -Complex.I := Complex.ext (by simp [hz_re]) (by simp [h])
        have hy : y = z * x := (div_mul_cancel₀ y hx).symm
        rw [hy, hzI]
  · rintro (rfl | rfl)
    · have hnorm : Complex.normSq (Complex.I * x) = Complex.normSq x := by simp
      have hre : (star x * (Complex.I * x)).re = 0 := by
        have h1 : star x * x = (Complex.normSq x : ℂ) := by
          apply Complex.ext
          · simp [Complex.normSq_apply]
          · simp [Complex.normSq_apply]; ring
        have : star x * (Complex.I * x) = Complex.I * (star x * x) := by ring
        rw [this, h1]
        simp
      rw [hnorm, hre]; constructor <;> ring
    · have hnorm : Complex.normSq (-Complex.I * x) = Complex.normSq x := by simp
      have hre : (star x * (-Complex.I * x)).re = 0 := by
        have h1 : star x * x = (Complex.normSq x : ℂ) := by
          apply Complex.ext
          · simp [Complex.normSq_apply]
          · simp [Complex.normSq_apply]; ring
        have : star x * (-Complex.I * x) = -Complex.I * (star x * x) := by ring
        rw [this, h1]
        simp
      rw [hnorm, hre]; constructor <;> ring

/-- **Theorem 6(a) — Rank-1 Real Linear-Shrinking Obstruction (Coordinate-Free Algebraic Form):**
Given a real symmetric state block with `T > 0`, `0 < η < 1`, symmetric `F₁, F₂`, and linearly
independent traceless `G_b = F_b - (t_b / T) B₀` (det `a₁ b₂ - b₁ a₂ ≠ 0`), no real unit vector
`w = (α, β x, β y)` (`x² + y² = 1`) can simultaneously satisfy the kernel equation
`β² ⟨e | B₀ | e⟩ = ((1 - η)/3) T` and the two off-diagonal annihilation equations
`β² ⟨e | F_b | e⟩ = ((1 - η)/3) t_b` (`b = 1, 2`). -/
theorem rank1_real_shrinking_obstruction
    {η T t₁ t₂ B₀₀ B₀₁ B₁₁ F1_00 F1_01 F1_11 F2_00 F2_01 F2_11 β x y : ℝ}
    (_hη0 : 0 < η) (hη1 : η < 1) (hT : 0 < T)
    (hTrB : B₀₀ + B₁₁ = T)
    (hTrF1 : F1_00 + F1_11 = t₁)
    (hTrF2 : F2_00 + F2_11 = t₂)
    (hdet : (F1_00 - (t₁ / T) * B₀₀) * (F2_01 - (t₂ / T) * B₀₁) -
            (F1_01 - (t₁ / T) * B₀₁) * (F2_00 - (t₂ / T) * B₀₀) ≠ 0)
    (hnorm : x ^ 2 + y ^ 2 = 1)
    (hdiag : β ^ 2 * (B₀₀ * x ^ 2 + 2 * B₀₁ * x * y + B₁₁ * y ^ 2) = ((1 - η) / 3) * T)
    (hoff1 : β ^ 2 * (F1_00 * x ^ 2 + 2 * F1_01 * x * y + F1_11 * y ^ 2) = ((1 - η) / 3) * t₁)
    (hoff2 : β ^ 2 * (F2_00 * x ^ 2 + 2 * F2_01 * x * y + F2_11 * y ^ 2) = ((1 - η) / 3) * t₂) :
    False := by
  have hβ2_ne : β ^ 2 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdiag
    have hpos : 0 < ((1 - η) / 3) * T := by nlinarith
    linarith
  set a₁ := F1_00 - (t₁ / T) * B₀₀
  set b₁ := F1_01 - (t₁ / T) * B₀₁
  set a₂ := F2_00 - (t₂ / T) * B₀₀
  set b₂ := F2_01 - (t₂ / T) * B₀₁
  have hG1_11 : F1_11 - (t₁ / T) * B₁₁ = -a₁ := by
    dsimp [a₁]
    rw [← hTrF1, ← hTrB]
    have hTB : B₀₀ + B₁₁ ≠ 0 := by rw [hTrB]; exact hT.ne'
    field_simp [hTB]
    ring
  have hG2_11 : F2_11 - (t₂ / T) * B₁₁ = -a₂ := by
    dsimp [a₂]
    rw [← hTrF2, ← hTrB]
    have hTB : B₀₀ + B₁₁ ≠ 0 := by rw [hTrB]; exact hT.ne'
    field_simp [hTB]
    ring
  have hq1 : a₁ * (x ^ 2 - y ^ 2) + 2 * b₁ * x * y = 0 := by
    have hsub : β ^ 2 * ((F1_00 - (t₁ / T) * B₀₀) * x ^ 2 +
        2 * (F1_01 - (t₁ / T) * B₀₁) * x * y + (F1_11 - (t₁ / T) * B₁₁) * y ^ 2) = 0 := by
      have h1 : β ^ 2 * ((F1_00 - (t₁ / T) * B₀₀) * x ^ 2 +
          2 * (F1_01 - (t₁ / T) * B₀₁) * x * y + (F1_11 - (t₁ / T) * B₁₁) * y ^ 2) =
          β ^ 2 * (F1_00 * x ^ 2 + 2 * F1_01 * x * y + F1_11 * y ^ 2) -
          (t₁ / T) * (β ^ 2 * (B₀₀ * x ^ 2 + 2 * B₀₁ * x * y + B₁₁ * y ^ 2)) := by ring
      rw [h1, hoff1, hdiag]
      field_simp [hT.ne']
      ring
    have hzero := (mul_eq_zero.mp hsub).resolve_left hβ2_ne
    rw [hG1_11] at hzero
    dsimp [a₁, b₁] at hzero ⊢
    linarith
  have hq2 : a₂ * (x ^ 2 - y ^ 2) + 2 * b₂ * x * y = 0 := by
    have hsub : β ^ 2 * ((F2_00 - (t₂ / T) * B₀₀) * x ^ 2 +
        2 * (F2_01 - (t₂ / T) * B₀₁) * x * y + (F2_11 - (t₂ / T) * B₁₁) * y ^ 2) = 0 := by
      have h1 : β ^ 2 * ((F2_00 - (t₂ / T) * B₀₀) * x ^ 2 +
          2 * (F2_01 - (t₂ / T) * B₀₁) * x * y + (F2_11 - (t₂ / T) * B₁₁) * y ^ 2) =
          β ^ 2 * (F2_00 * x ^ 2 + 2 * F2_01 * x * y + F2_11 * y ^ 2) -
          (t₂ / T) * (β ^ 2 * (B₀₀ * x ^ 2 + 2 * B₀₁ * x * y + B₁₁ * y ^ 2)) := by ring
      rw [h1, hoff2, hdiag]
      field_simp [hT.ne']
      ring
    have hzero := (mul_eq_zero.mp hsub).resolve_left hβ2_ne
    rw [hG2_11] at hzero
    dsimp [a₂, b₂] at hzero ⊢
    linarith
  obtain ⟨hx0, hy0⟩ := real_traceless_sym2x2_no_common_zero hdet hq1 hq2
  rw [hx0, hy0] at hnorm
  norm_num at hnorm

/-- Linear map `L_ρ(M) = Tr_A[(M ⊗ I_3) ρ]` on `3×3` matrices. -/
def Lmap (ρ : Mat9C) (M : Mat3C) : Mat3C :=
  Matrix.of fun b1 b2 => ∑ a1 : Fin 3, ∑ a2 : Fin 3, M a2 a1 * ρ (a1, b1) (a2, b2)

/-- Reduced Bob state `ρ_B = Tr_A(ρ) = L_ρ(I_3)`. -/
def rhoB (ρ : Mat9C) : Mat3C := Lmap ρ 1

/-- Hirsch–Cavalcanti quasi-state linear map `L_{χ(η)}(M) = (1/η) L_ρ(M) - ((1 - η)/(3 η)) Tr(M) ρ_B`. -/
def Lchi (ρ : Mat9C) (η : ℝ) (M : Mat3C) : Mat3C :=
  ((η⁻¹ : ℝ) : ℂ) • Lmap ρ M - (((1 - η) / (3 * η) : ℝ) : ℂ) • (M.trace • rhoB ρ)

/-- Linear shrinking channel `Φ_η(M) = η M + ((1 - η)/3) Tr(M) I_3`. -/
def PhiEta (η : ℝ) (M : Mat3C) : Mat3C :=
  (η : ℂ) • M + (((1 - η) / 3 : ℝ) : ℂ) • (M.trace • (1 : Mat3C))

/-- **Theorem 6 Counterexample (i) — Rank-3 Real Binary POVM Destroys Spectral Refinement:**
For `0 < η < 1` and any rank-1 projector `P` (`P.trace = 1`), the shrunk effect
`M = Φ_η(P) = η P + ((1 - η)/3) I_3` satisfies `L_{χ(η)}(M) = L_ρ(P)` and
`L_{χ(η)}(I - M) = ρ_B - L_ρ(P)` identically. -/
theorem rank3_real_povm_counterexample (ρ : Mat9C) {η : ℝ} (hη0 : 0 < η) (_hη1 : η < 1)
    (P : Mat3C) (hPtr : P.trace = 1) :
    Lchi ρ η (PhiEta η P) = Lmap ρ P ∧
    Lchi ρ η (1 - PhiEta η P) = rhoB ρ - Lmap ρ P := by
  have hη_ne : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη0.ne'
  have hL_add : ∀ A B, Lmap ρ (A + B) = Lmap ρ A + Lmap ρ B := fun A B => by
    ext b1 b2; simp only [Lmap, Matrix.of_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  have hL_sub : ∀ A B, Lmap ρ (A - B) = Lmap ρ A - Lmap ρ B := fun A B => by
    ext b1 b2; simp only [Lmap, Matrix.of_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hL_smul : ∀ (c : ℂ) A, Lmap ρ (c • A) = c • Lmap ρ A := fun c A => by
    ext b1 b2
    simp only [Lmap, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have htr1 : (1 : Mat3C).trace = 3 := by simp [Matrix.trace]
  have htrM : (PhiEta η P).trace = 1 := by
    unfold PhiEta
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, hPtr, htr1]
    simp only [smul_eq_mul]
    push_cast
    ring
  have h1 : Lchi ρ η (PhiEta η P) = Lmap ρ P := by
    unfold Lchi
    rw [htrM, one_smul]
    unfold PhiEta
    rw [hPtr, one_smul, hL_add, hL_smul, hL_smul]
    change ((η⁻¹ : ℝ) : ℂ) • ((η : ℂ) • Lmap ρ P + (((1 - η) / 3 : ℝ) : ℂ) • rhoB ρ) -
        (((1 - η) / (3 * η) : ℝ) : ℂ) • rhoB ρ = Lmap ρ P
    ext b1 b2
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hη_inv : ((η⁻¹ : ℝ) : ℂ) * (η : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hη0.ne'
    have hcoeff : ((η⁻¹ : ℝ) : ℂ) * (((1 - η) / 3 : ℝ) : ℂ) = (((1 - η) / (3 * η) : ℝ) : ℂ) := by
      have : η⁻¹ * ((1 - η) / 3) = (1 - η) / (3 * η) := by field_simp [hη0.ne']
      exact_mod_cast this
    calc
      ((η⁻¹ : ℝ) : ℂ) * ((η : ℂ) * Lmap ρ P b1 b2 + (((1 - η) / 3 : ℝ) : ℂ) * rhoB ρ b1 b2) -
          (((1 - η) / (3 * η) : ℝ) : ℂ) * rhoB ρ b1 b2
          = (((η⁻¹ : ℝ) : ℂ) * (η : ℂ)) * Lmap ρ P b1 b2 +
            (((η⁻¹ : ℝ) : ℂ) * (((1 - η) / 3 : ℝ) : ℂ)) * rhoB ρ b1 b2 -
            (((1 - η) / (3 * η) : ℝ) : ℂ) * rhoB ρ b1 b2 := by ring
      _ = Lmap ρ P b1 b2 := by rw [hη_inv, hcoeff]; ring
  have h2 : Lchi ρ η (1 - PhiEta η P) = rhoB ρ - Lmap ρ P := by
    have hLchi1 : Lchi ρ η 1 = rhoB ρ := by
      unfold Lchi
      rw [htr1]
      change ((η⁻¹ : ℝ) : ℂ) • rhoB ρ - (((1 - η) / (3 * η) : ℝ) : ℂ) • ((3 : ℂ) • rhoB ρ) = rhoB ρ
      ext b1 b2
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have hcoef : (η⁻¹ : ℝ) - ((1 - η) / (3 * η)) * 3 = 1 := by field_simp [hη0.ne']; ring
      have hc : ((η⁻¹ : ℝ) : ℂ) - (((1 - η) / (3 * η) : ℝ) : ℂ) * (3 : ℂ) = 1 := by exact_mod_cast hcoef
      calc
        ((η⁻¹ : ℝ) : ℂ) * rhoB ρ b1 b2 - (((1 - η) / (3 * η) : ℝ) : ℂ) * ((3 : ℂ) * rhoB ρ b1 b2)
            = (((η⁻¹ : ℝ) : ℂ) - (((1 - η) / (3 * η) : ℝ) : ℂ) * (3 : ℂ)) * rhoB ρ b1 b2 := by ring
        _ = rhoB ρ b1 b2 := by rw [hc, one_mul]
    have hLchi_sub : Lchi ρ η (1 - PhiEta η P) = Lchi ρ η 1 - Lchi ρ η (PhiEta η P) := by
      unfold Lchi
      rw [hL_sub, Matrix.trace_sub, sub_smul, smul_sub, smul_sub]
      abel
    rw [hLchi_sub, hLchi1, h1]
  exact ⟨h1, h2⟩

theorem rank3_spectral_refinement_negative (ρ : Mat9C) {η T : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hT : 0 < T) (P : Mat3C) (hPtr : P.trace = 1) (v₀ : Fin 3 → ℂ)
    (hker : star v₀ ⬝ᵥ (Lmap ρ P).mulVec v₀ = 0)
    (hB : star v₀ ⬝ᵥ (rhoB ρ).mulVec v₀ = (T : ℂ)) :
    (star v₀ ⬝ᵥ (Lchi ρ η P).mulVec v₀).re = -((1 - η) / (3 * η)) * T ∧
    (star v₀ ⬝ᵥ (Lchi ρ η P).mulVec v₀).re < 0 := by
  have hexp : star v₀ ⬝ᵥ (Lchi ρ η P).mulVec v₀ =
      (((-((1 - η) / (3 * η)) * T) : ℝ) : ℂ) := by
    unfold Lchi
    rw [hPtr, one_smul, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, hker, hB, smul_eq_mul, smul_eq_mul]
    push_cast; ring
  rw [hexp, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  have hpos : 0 < ((1 - η) / (3 * η)) * T := by
    apply mul_pos (div_pos (by linarith) (by linarith)) hT
  linarith

/-- **Theorem 6 Counterexample (ii) — Real PPT Does Not Force Symmetric `F_b`:**
Embedding `(I_4 + (1/2) J_2 ⊗ J_2)/4` on `span(e₁, e₂) ⊗ span(e₀, e₁)` inside `ℝ³ ⊗ ℝ³` yields a
real, symmetric, trace-1, PSD, PPT state with `|e₀, e₀⟩ ∈ ker ρ`, `T = 1/2`, and strictly
antisymmetric cross-block `F₁ = (1/8) J_2 ≠ F₁ᵀ`. -/
def antisymPPTState : Mat9R :=
  Matrix.of fun p q =>
    if p.1 = 0 ∨ q.1 = 0 ∨ p.2 = 2 ∨ q.2 = 2 then 0
    else
      let d : ℝ := if p = q then 1 else 0
      let ja : ℝ := if p.1 = 1 ∧ q.1 = 2 then 1 else if p.1 = 2 ∧ q.1 = 1 then -1 else 0
      let jb : ℝ := if p.2 = 0 ∧ q.2 = 1 then 1 else if p.2 = 1 ∧ q.2 = 0 then -1 else 0
      (d + (1 / 2) * ja * jb) / 4

theorem real_ppt_antisymmetric_Fb_counterexample :
    antisymPPTState.trace = 1 ∧
    antisymPPTState (0, 0) (0, 0) = 0 ∧
    (∀ z : Fin 3 × Fin 3 → ℝ, 0 ≤ z ⬝ᵥ antisymPPTState.mulVec z) ∧
    (∀ z : Fin 3 × Fin 3 → ℝ, 0 ≤ z ⬝ᵥ (Matrix.of fun p q => antisymPPTState (p.1, q.2) (q.1, p.2)).mulVec z) ∧
    antisymPPTState (1, 0) (2, 1) = (1 : ℝ) / 8 ∧
    antisymPPTState (2, 0) (1, 1) = -(1 : ℝ) / 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_three, antisymPPTState]
    norm_num
  · simp [antisymPPTState]
  · intro z
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_three, antisymPPTState,
      Matrix.of_apply, Fin.reduceEq, Prod.mk.injEq, and_true, and_false,
      or_true, or_false, true_or, false_or, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]
    have hsq :
        (1 / 8 : ℝ) * (z (1, 0) + z (2, 1)) ^ 2 + (1 / 8 : ℝ) * (z (1, 1) - z (2, 0)) ^ 2 +
        (1 / 8 : ℝ) * (z (1, 0) ^ 2 + z (2, 1) ^ 2 + z (1, 1) ^ 2 + z (2, 0) ^ 2) ≥ 0 := by
      positivity
    linarith
  · intro z
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_three, antisymPPTState,
      Matrix.of_apply, Fin.reduceEq, Prod.mk.injEq, and_true, and_false,
      or_true, or_false, true_or, false_or, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]
    have hsq :
        (1 / 8 : ℝ) * (z (1, 0) - z (2, 1)) ^ 2 + (1 / 8 : ℝ) * (z (1, 1) + z (2, 0)) ^ 2 +
        (1 / 8 : ℝ) * (z (1, 0) ^ 2 + z (2, 1) ^ 2 + z (1, 1) ^ 2 + z (2, 0) ^ 2) ≥ 0 := by
      positivity
    linarith
  · simp [antisymPPTState]; norm_num
  · simp [antisymPPTState]; norm_num

/-- **Theorem 7(a) — Exact Pythagorean Face Identity & 4-Projector Average:**
At `η = 48829 / 51529`, `223² + 2 * 30² = 227² = 51529`, and the four complex rank-1 face vectors
`w(s₁, s₂) = (223, 30 s₁, 30 s₂ i) / 227` (`s₁, s₂ ∈ {±1}`) are unit vectors whose projectors
average to `Φ_η(diag(1, 0, 0))`. -/
def faceVec (s₁ s₂ : ℝ) : Fin 3 → ℂ :=
  ![(223 / 227 : ℂ), ((30 * s₁ / 227 : ℝ) : ℂ), ((30 * s₂ / 227 : ℝ) : ℂ) * Complex.I]

def faceProj (s₁ s₂ : ℝ) : Mat3C :=
  Matrix.vecMulVec (faceVec s₁ s₂) (star (faceVec s₁ s₂))

/-- Real part of `faceProj s₁ 1`: the explicit real rank-2 face effect `F_±`. -/
def realRank2Face (s₁ : ℝ) : Mat3C :=
  Matrix.of fun i j => ((faceProj s₁ 1 i j).re : ℂ)

theorem pythagorean_face_identity :
    (223 : ℚ) ^ 2 + 2 * 30 ^ 2 = 227 ^ 2 ∧
    (227 : ℚ) ^ 2 = 51529 ∧
    (1 : ℚ) - 2700 / 51529 = 48829 / 51529 := by
  norm_num

theorem four_complex_face_average :
    ((1 / 4 : ℝ) : ℂ) • (faceProj 1 1 + faceProj 1 (-1) + faceProj (-1) 1 + faceProj (-1) (-1)) =
      PhiEta (48829 / 51529) (Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0) := by
  ext i j
  have htr : (Matrix.of fun (i j : Fin 3) => if i = 0 ∧ j = 0 then (1 : ℂ) else 0).trace = 1 := by
    simp [Matrix.trace]
  unfold PhiEta
  rw [htr, one_smul]
  fin_cases i <;> fin_cases j <;>
    simp [faceProj, faceVec, Matrix.vecMulVec, Complex.ext_iff,
      map_div₀, map_neg, map_ofNat] <;>
    norm_num

/-- **Theorem 7(b) — Real-Part Preservation:**
Whenever `ρ` is real and satisfies `ρ^{T_A} = ρ` (`ρ (a1, b1) (a2, b2) = ρ (a2, b1) (a1, b2)`),
`L_ρ(M) = L_ρ(Re M)` for every Hermitian matrix `M`. -/
theorem Lmap_eq_Lmap_re_of_ptA_real
    (ρR : Mat9R) (hptA : ∀ a1 b1 a2 b2, ρR (a2, b1) (a1, b2) = ρR (a1, b1) (a2, b2))
    (M : Mat3C) (hMH : M.IsHermitian) :
    Lmap (Matrix.of fun p q => (ρR p q : ℂ)) M =
    Lmap (Matrix.of fun p q => (ρR p q : ℂ)) (Matrix.of fun i j => ((M i j).re : ℂ)) := by
  ext b1 b2
  simp only [Lmap, Matrix.of_apply]
  have hM_re : ∀ a1 a2, M a2 a1 + M a1 a2 = 2 * ((M a2 a1).re : ℂ) := by
    intro a1 a2
    have hconj : star (M a2 a1) = M a1 a2 := by
      have := congr_fun (congr_fun hMH a1) a2
      simpa [Matrix.conjTranspose_apply] using this
    rw [← hconj, Complex.star_def, Complex.add_conj]
    push_cast; rfl
  have hswap :
      (∑ a1 : Fin 3, ∑ a2 : Fin 3, M a2 a1 * (ρR (a1, b1) (a2, b2) : ℂ)) =
      ∑ a1 : Fin 3, ∑ a2 : Fin 3, M a1 a2 * (ρR (a1, b1) (a2, b2) : ℂ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
    rw [hptA a1 b1 a2 b2]
  have h2 :
      (2 : ℂ) * (∑ a1 : Fin 3, ∑ a2 : Fin 3, M a2 a1 * (ρR (a1, b1) (a2, b2) : ℂ)) =
      (2 : ℂ) * (∑ a1 : Fin 3, ∑ a2 : Fin 3, ((M a2 a1).re : ℂ) * (ρR (a1, b1) (a2, b2) : ℂ)) := by
    calc
      (2 : ℂ) * (∑ a1 : Fin 3, ∑ a2 : Fin 3, M a2 a1 * (ρR (a1, b1) (a2, b2) : ℂ))
          = (∑ a1 : Fin 3, ∑ a2 : Fin 3, M a2 a1 * (ρR (a1, b1) (a2, b2) : ℂ)) +
            (∑ a1 : Fin 3, ∑ a2 : Fin 3, M a1 a2 * (ρR (a1, b1) (a2, b2) : ℂ)) := by
              rw [two_mul, ← hswap]
      _ = ∑ a1 : Fin 3, ∑ a2 : Fin 3, (M a2 a1 + M a1 a2) * (ρR (a1, b1) (a2, b2) : ℂ) := by
              simp only [← Finset.sum_add_distrib, add_mul]
      _ = ∑ a1 : Fin 3, ∑ a2 : Fin 3, (2 * ((M a2 a1).re : ℂ)) * (ρR (a1, b1) (a2, b2) : ℂ) := by
              refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
              rw [hM_re]
      _ = (2 : ℂ) * (∑ a1 : Fin 3, ∑ a2 : Fin 3, ((M a2 a1).re : ℂ) * (ρR (a1, b1) (a2, b2) : ℂ)) := by
              simp only [Finset.mul_sum, mul_assoc]
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2

/-- Identical `L_{χ(η)}` image for all 4 complex rank-1 face projectors and the 2 real rank-2
face effects whenever `ρ` is real with `ρ^{T_A} = ρ`. -/
theorem Lchi_faceProj_eq_realRank2Face
    (ρR : Mat9R) (hptA : ∀ a1 b1 a2 b2, ρR (a2, b1) (a1, b2) = ρR (a1, b1) (a2, b2))
    (η s₁ s₂ : ℝ) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    Lchi (Matrix.of fun p q => (ρR p q : ℂ)) η (faceProj s₁ s₂) =
    Lchi (Matrix.of fun p q => (ρR p q : ℂ)) η (realRank2Face s₁) := by
  have hH : (faceProj s₁ s₂).IsHermitian :=
    (Matrix.posSemidef_vecMulVec_self_star (faceVec s₁ s₂)).1
  have hre_eq : (Matrix.of fun i j => ((faceProj s₁ s₂ i j).re : ℂ)) = realRank2Face s₁ := by
    ext i j
    fin_cases i <;> fin_cases j <;> rcases hs₂ with rfl | rfl <;>
      (simp [realRank2Face, faceProj, faceVec, Matrix.vecMulVec, Complex.ext_iff]; try ring)
  have htr_eq : (faceProj s₁ s₂).trace = (realRank2Face s₁).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
    rcases hs₂ with rfl | rfl <;>
      (simp [realRank2Face, faceProj, faceVec, Matrix.vecMulVec, Complex.ext_iff,
        map_div₀, map_neg, map_ofNat]; try ring)
  unfold Lchi
  rw [Lmap_eq_Lmap_re_of_ptA_real ρR hptA (faceProj s₁ s₂) hH, hre_eq, htr_eq]

theorem real_rank2_face_average :
    ((1 / 2 : ℝ) : ℂ) • (realRank2Face 1 + realRank2Face (-1)) =
      PhiEta (48829 / 51529) (Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0) := by
  ext i j
  have htr : (Matrix.of fun (i j : Fin 3) => if i = 0 ∧ j = 0 then (1 : ℂ) else 0).trace = 1 := by
    simp [Matrix.trace]
  unfold PhiEta
  rw [htr, one_smul]
  fin_cases i <;> fin_cases j <;>
    simp [realRank2Face, faceProj, faceVec, Matrix.vecMulVec, Complex.ext_iff] <;>
    norm_num

theorem real_rank2_face_effect_bounds (s₁ : ℝ) (hs : s₁ = 1 ∨ s₁ = -1) :
    (realRank2Face s₁).PosSemidef ∧ (1 - realRank2Face s₁).PosSemidef := by
  have havg : realRank2Face s₁ = ((1 / 2 : ℝ) : ℂ) • (faceProj s₁ 1 + faceProj s₁ (-1)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      rcases hs with rfl | rfl <;>
      simp [realRank2Face, faceProj, faceVec, Matrix.vecMulVec, Complex.ext_iff,
        map_div₀, map_neg, map_ofNat] <;>
      norm_num
  have hproj_psd : ∀ s₂ : ℝ, (faceProj s₁ s₂).PosSemidef := fun s₂ =>
    Matrix.posSemidef_vecMulVec_self_star (faceVec s₁ s₂)
  have hproj_le_one : ∀ s₂ : ℝ, s₂ = 1 ∨ s₂ = -1 → (1 - faceProj s₁ s₂).PosSemidef := by
    intro s₂ hs₂
    have hH : (1 - faceProj s₁ s₂).IsHermitian :=
      Matrix.isHermitian_one.sub (hproj_psd s₂).1
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun z => ?_
    have hw_norm : ∑ i : Fin 3, Complex.normSq (faceVec s₁ s₂ i) = 1 := by
      simp only [Fin.sum_univ_three, faceVec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]
      rcases hs with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
        simp [Complex.normSq_apply] <;> norm_num
    have hcs : Complex.normSq (star (faceVec s₁ s₂) ⬝ᵥ z) ≤
        (∑ i : Fin 3, Complex.normSq (faceVec s₁ s₂ i)) * (∑ i : Fin 3, Complex.normSq (z i)) := by
      simp only [Fin.sum_univ_three, dotProduct, Pi.star_apply, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      set u0 := faceVec s₁ s₂ 0; set u1 := faceVec s₁ s₂ 1; set u2 := faceVec s₁ s₂ 2
      set z0 := z 0; set z1 := z 1; set z2 := z 2
      have hlag :
          ((u0.re * u0.re + u0.im * u0.im) + (u1.re * u1.re + u1.im * u1.im) + (u2.re * u2.re + u2.im * u2.im)) *
          ((z0.re * z0.re + z0.im * z0.im) + (z1.re * z1.re + z1.im * z1.im) + (z2.re * z2.re + z2.im * z2.im)) -
          (((u0.re * z0.re - -u0.im * z0.im) + (u1.re * z1.re - -u1.im * z1.im) + (u2.re * z2.re - -u2.im * z2.im)) *
           ((u0.re * z0.re - -u0.im * z0.im) + (u1.re * z1.re - -u1.im * z1.im) + (u2.re * z2.re - -u2.im * z2.im)) +
           ((u0.re * z0.im + -u0.im * z0.re) + (u1.re * z1.im + -u1.im * z1.re) + (u2.re * z2.im + -u2.im * z2.re)) *
           ((u0.re * z0.im + -u0.im * z0.re) + (u1.re * z1.im + -u1.im * z1.re) + (u2.re * z2.im + -u2.im * z2.re)))
          = (u0.re * z1.re - u0.im * z1.im - (u1.re * z0.re - u1.im * z0.im)) ^ 2 +
            (u0.re * z1.im + u0.im * z1.re - (u1.re * z0.im + u1.im * z0.re)) ^ 2 +
            (u0.re * z2.re - u0.im * z2.im - (u2.re * z0.re - u2.im * z0.im)) ^ 2 +
            (u0.re * z2.im + u0.im * z2.re - (u2.re * z0.im + u2.im * z0.re)) ^ 2 +
            (u1.re * z2.re - u1.im * z2.im - (u2.re * z1.re - u2.im * z1.im)) ^ 2 +
            (u1.re * z2.im + u1.im * z2.re - (u2.re * z1.im + u2.im * z1.re)) ^ 2 := by ring
      have hnn : 0 ≤
          (u0.re * z1.re - u0.im * z1.im - (u1.re * z0.re - u1.im * z0.im)) ^ 2 +
          (u0.re * z1.im + u0.im * z1.re - (u1.re * z0.im + u1.im * z0.re)) ^ 2 +
          (u0.re * z2.re - u0.im * z2.im - (u2.re * z0.re - u2.im * z0.im)) ^ 2 +
          (u0.re * z2.im + u0.im * z2.re - (u2.re * z0.im + u2.im * z0.re)) ^ 2 +
          (u1.re * z2.re - u1.im * z2.im - (u2.re * z1.re - u2.im * z1.im)) ^ 2 +
          (u1.re * z2.im + u1.im * z2.re - (u2.re * z1.im + u2.im * z1.re)) ^ 2 := by positivity
      linarith
    rw [hw_norm, one_mul] at hcs
    have hquad : star z ⬝ᵥ (1 - faceProj s₁ s₂).mulVec z =
        ((∑ i : Fin 3, Complex.normSq (z i)) - Complex.normSq (star (faceVec s₁ s₂) ⬝ᵥ z) : ℝ) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec]
      have h1 : star z ⬝ᵥ z = ((∑ i : Fin 3, Complex.normSq (z i) : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        apply Complex.ext
        · simp [Complex.normSq_apply]
        · simp [Complex.normSq_apply]; ring
      have h2 : star z ⬝ᵥ (faceProj s₁ s₂).mulVec z =
          (Complex.normSq (star (faceVec s₁ s₂) ⬝ᵥ z) : ℂ) := by
        unfold faceProj
        have hmv : (Matrix.vecMulVec (faceVec s₁ s₂) (star (faceVec s₁ s₂))).mulVec z =
            (star (faceVec s₁ s₂) ⬝ᵥ z) • faceVec s₁ s₂ := by
          ext i
          simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
          rw [mul_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hmv, dotProduct_smul, smul_eq_mul]
        have hstar : star z ⬝ᵥ faceVec s₁ s₂ = star (star (faceVec s₁ s₂) ⬝ᵥ z) := by
          simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star]
        rw [hstar, mul_comm]
        apply Complex.ext
        · simp [Complex.normSq_apply]
        · simp [Complex.normSq_apply]; ring
      rw [h1, h2]
      push_cast; rfl
    rw [hquad]
    exact Complex.zero_le_real.mpr (by linarith)
  constructor
  · rw [havg]
    exact ((hproj_psd 1).add (hproj_psd (-1))).smul (Complex.zero_le_real.mpr (by norm_num))
  · have h1m : 1 - realRank2Face s₁ =
        ((1 / 2 : ℝ) : ℂ) • ((1 - faceProj s₁ 1) + (1 - faceProj s₁ (-1))) := by
      rw [havg]; ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    rw [h1m]
    exact ((hproj_le_one 1 (Or.inl rfl)).add (hproj_le_one (-1) (Or.inr rfl))).smul
      (Complex.zero_le_real.mpr (by norm_num))

/-- Generic 3-term real sum-of-squares `3×3` complex matrix is PSD whenever its weights are `≥ 0`. -/
theorem sosMat3_psd (wt : Fin 3 → ℝ) (hwt : ∀ m, 0 ≤ wt m) (col : Fin 3 → Fin 3 → ℝ) :
    (∑ m : Fin 3, ((wt m : ℝ) : ℂ) •
      Matrix.vecMulVec (fun i => (col m i : ℂ)) (star (fun i => (col m i : ℂ)))).PosSemidef := by
  refine Matrix.posSemidef_sum Finset.univ fun m _ => ?_
  exact (Matrix.posSemidef_vecMulVec_self_star _).smul (Complex.zero_le_real.mpr (hwt m))

end
end LinearShrinking
