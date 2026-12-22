import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Universal Finite-Ray LHS Bounds and Linear 6-Ray Steering Inequalities (Theorems 1 & 2)

Author: Samuil Petkov.

We formalize in Lean 4.31.0:
1. `psd_quad_zero_imp_mulVec_zero`: For any PSD `3×3` complex matrix `τ` and `v : Fin 3 → ℂ`,
   `⟨v | τ | v⟩ = 0 → τ v = 0`.
2. `three_indep_annihilate_zero`: Three linearly independent kernel directions (`det ≠ 0`) force
   `τ = 0`.
3. `pointwise_lhs_two_bound`: Explicit zero-state-safe pointwise bound — for general-position
   vectors `v : Fin K → (Fin 3 → ℂ)`, any PSD `τ`, and any `p : Fin K → ℝ` in `[0, 1]` satisfying
   `p j * Re⟨v j | τ | v j⟩ = 0`, we have `(∑ j, p j) * Re⟨ψ | τ | ψ⟩ ≤ 2 * Re⟨ψ | τ | ψ⟩`
   (holding identically even when `τ = 0`, without dividing by `Tr τ`).
4. `lhs_unweighted_operator_bound`: General measure-theoretic Bochner-integral LHS operator bound
   `∑ j, Σ j ≤ 2 • ρ_B` over an arbitrary measure space `(Ω, μ)` and measurable responses.
5. `lhs_weighted_from_unweighted`: Analytic proof that `∑ j, Σ j ≤ 2 • ρ_B` together with
   `0 ≤ Σ j ≤ ρ_B` implies the full weighted bound `∑ j, w j • Σ j ≤ max_{i≠j}(w i + w j) • ρ_B`.
6. `stochastic_convex_hull_bound`: Exact reduction from stochastic binary responses `p ∈ [0,1]^K`
   to deterministic vertices `S ⊆ Fin K`.
7. `schur_subset_criterion`, `psd_lift_from_vec_bound`, and `linear_6ray_lhs_nonpos`: Exact
   Schur-complement threshold, PSD operator lift via `CFC.sqrt`, and universal nonpositivity
   `W_6ray ≤ 0` for every measure-theoretic 1-copy LHS model.
8. `maxMix9_witness_value`, `white_noise_steering_pos_iff`, and `separable_lhs_nonpos`:
   Exact maximally mixed witness value `W_6ray(I_9/9) = -(2/3) Λ`, white-noise interpolation
   threshold `ε_max = W / (W + (2/3) Λ)`, and proof that every finite separable state obeys
   `W_6ray ≤ 0` (so `W_6ray > 0` proves entanglement).
-/

open scoped BigOperators Matrix MatrixOrder ComplexOrder
open Finset MeasureTheory

namespace LHSBounds

noncomputable section

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ
abbrev Vec3 := Fin 3 → ℂ

/-- Real quadratic form `Re(v† M v)`. -/
def qform (M : Mat3) (v : Vec3) : ℝ :=
  (star v ⬝ᵥ M.mulVec v).re

/-- Squared Euclidean norm `∑ i, ‖v i‖²` of `v : Fin 3 → ℂ`. -/
def vecNormSq (v : Vec3) : ℝ :=
  ∑ i : Fin 3, Complex.normSq (v i)

/-- Normalized rank-1 projector `P_v = (v v†) / (v† v)`. -/
def projVec (v : Vec3) : Mat3 :=
  ((vecNormSq v : ℝ)⁻¹ : ℂ) • Matrix.vecMulVec v (star v)

theorem vecNormSq_nonneg (v : Vec3) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (v i)

theorem vecNormSq_eq_zero_iff (v : Vec3) : vecNormSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext i
    have hi : Complex.normSq (v i) = 0 := by
      have hle : Complex.normSq (v i) ≤ vecNormSq v :=
        Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (v j)) (Finset.mem_univ i)
      linarith [Complex.normSq_nonneg (v i)]
    exact Complex.normSq_eq_zero.mp hi
  · rintro rfl
    simp [vecNormSq]

theorem vecNormSq_pos {v : Vec3} (hv : v ≠ 0) : 0 < vecNormSq v :=
  lt_of_le_of_ne (vecNormSq_nonneg v) (Ne.symm (mt (vecNormSq_eq_zero_iff v).mp hv))

theorem star_dot_self_eq_vecNormSq (v : Vec3) :
    star v ⬝ᵥ v = (vecNormSq v : ℂ) := by
  simp only [dotProduct, Pi.star_apply, vecNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  apply Complex.ext
  · simp [Complex.normSq_apply]
  · simp [Complex.normSq_apply]; ring

theorem star_mul_self_eq_normSq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  apply Complex.ext
  · simp [Complex.normSq_apply]
  · simp [Complex.normSq_apply]; ring

theorem star_dot_comm (u v : Vec3) : star (star v ⬝ᵥ u) = star u ⬝ᵥ v := by
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star]

theorem qform_eq_sum (M : Mat3) (v : Vec3) :
    qform M v = ∑ i : Fin 3, ∑ j : Fin 3, (star (v i) * M i j * v j).re := by
  unfold qform
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring_nf

theorem herm_dot_conj {M : Mat3} (hH : M.IsHermitian) (u v : Vec3) :
    star u ⬝ᵥ M.mulVec v = star (star v ⬝ᵥ M.mulVec u) := by
  rw [star_dot_comm]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : star (M i j) = M j i := by
    have := congr_fun (congr_fun hH j) i
    simpa [Matrix.conjTranspose_apply] using this
  rw [hij]
  ring

theorem psd_qform_nonneg {M : Mat3} (hM : M.PosSemidef) (v : Vec3) : 0 ≤ qform M v := by
  have h := hM.dotProduct_mulVec_nonneg v
  exact (Complex.nonneg_iff.mp h).1

theorem psd_dot_im_zero {M : Mat3} (hM : M.PosSemidef) (v : Vec3) :
    (star v ⬝ᵥ M.mulVec v).im = 0 :=
  (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg v)).2.symm

theorem psd_quad_zero_imp_mulVec_zero {τ : Mat3} (hτ : τ.PosSemidef) {v : Vec3}
    (hv : qform τ v = 0) : τ.mulVec v = 0 := by
  by_contra hne
  set w : Vec3 := τ.mulVec v
  have hw_pos : 0 < vecNormSq w := vecNormSq_pos hne
  have hvv : star v ⬝ᵥ w = 0 := by
    apply Complex.ext
    · simpa [qform, w] using hv
    · simpa [w] using psd_dot_im_zero hτ v
  have hvw : star w ⬝ᵥ w = (vecNormSq w : ℂ) := star_dot_self_eq_vecNormSq w
  have hwv : star v ⬝ᵥ τ.mulVec w = (vecNormSq w : ℂ) := by
    rw [herm_dot_conj hτ.1 v w, hvw]
    simp
  set c : ℝ := qform τ w
  have hc : 0 ≤ c := psd_qform_nonneg hτ w
  set t : ℝ := -(vecNormSq w) / (c + 1)
  have hquad : 0 ≤ qform τ (v + (t : ℂ) • w) := psd_qform_nonneg hτ (v + (t : ℂ) • w)
  have hexp : qform τ (v + (t : ℂ) • w) = 2 * t * vecNormSq w + t ^ 2 * c := by
    unfold qform
    have hmul : τ.mulVec (v + (t : ℂ) • w) = w + (t : ℂ) • τ.mulVec w := by
      simp [Matrix.mulVec_add, Matrix.mulVec_smul, w]
    rw [hmul, star_add, star_smul, Complex.star_def, Complex.conj_ofReal]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hvv, hvw, hwv]
    simp only [zero_add, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hc_def : (star w ⬝ᵥ τ.mulVec w).re = c := rfl
    rw [hc_def]
    ring
  rw [hexp] at hquad
  have hden : 0 < c + 1 := by linarith
  have hval : 2 * t * vecNormSq w + t ^ 2 * c =
      -(vecNormSq w) ^ 2 * (c + 2) / (c + 1) ^ 2 := by
    dsimp only [t]
    field_simp
    ring
  rw [hval] at hquad
  have hneg : -(vecNormSq w) ^ 2 * (c + 2) / (c + 1) ^ 2 < 0 := by
    apply div_neg_of_neg_of_pos
    · nlinarith
    · positivity
  linarith

theorem three_indep_annihilate_zero {τ : Mat3} {v₀ v₁ v₂ : Vec3}
    (hdet : (Matrix.of ![v₀, v₁, v₂]).det ≠ 0)
    (h0 : τ.mulVec v₀ = 0) (h1 : τ.mulVec v₁ = 0) (h2 : τ.mulVec v₂ = 0) :
    τ = 0 := by
  set V : Mat3 := Matrix.of ![v₀, v₁, v₂]
  have hVT : τ * Vᵀ = 0 := by
    ext i j
    have hcol : (τ * Vᵀ) i j = τ.mulVec (fun k => V j k) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [hcol]
    fin_cases j
    · simpa [V] using congr_fun h0 i
    · simpa [V] using congr_fun h1 i
    · simpa [V] using congr_fun h2 i
  have hdetT : Vᵀ.det ≠ 0 := by simpa [Matrix.det_transpose] using hdet
  have hinv : Vᵀ * Vᵀ⁻¹ = 1 := Matrix.mul_nonsing_inv Vᵀ (isUnit_iff_ne_zero.mpr hdetT)
  calc
    τ = τ * 1 := (Matrix.mul_one τ).symm
    _ = τ * (Vᵀ * Vᵀ⁻¹) := by rw [hinv]
    _ = (τ * Vᵀ) * Vᵀ⁻¹ := (Matrix.mul_assoc τ Vᵀ Vᵀ⁻¹).symm
    _ = 0 * Vᵀ⁻¹ := by rw [hVT]
    _ = 0 := Matrix.zero_mul _

/-- General-position predicate on `K` vectors in `ℂ³`: every triple of distinct indices is
linearly independent (`det ≠ 0`). -/
def GeneralPosition {K : ℕ} (v : Fin K → Vec3) : Prop :=
  ∀ i j k : Fin K, i ≠ j → i ≠ k → j ≠ k → (Matrix.of ![v i, v j, v k]).det ≠ 0

/-- **Zero-state-safe pointwise bound (Theorem 1 core):**
Even if `τ = 0` (where `∑ j, p j` may exceed `2`), the quadratic form inequality
`(∑ j, p j) * qform τ ψ ≤ 2 * qform τ ψ` holds unconditionally for all `ψ`. -/
theorem pointwise_lhs_two_bound {K : ℕ} {v : Fin K → Vec3} (hgp : GeneralPosition v)
    {τ : Mat3} (hτ : τ.PosSemidef) {p : Fin K → ℝ}
    (_hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1)
    (hker : ∀ j, p j * qform τ (v j) = 0) (ψ : Vec3) :
    (∑ j : Fin K, p j) * qform τ ψ ≤ 2 * qform τ ψ := by
  by_cases hzero : τ = 0
  · subst hzero
    simp [qform]
  · set S : Finset (Fin K) := Finset.univ.filter (fun j => p j ≠ 0)
    have hcard : S.card ≤ 2 := by
      by_contra hgt
      have hge3 : 3 ≤ S.card := by omega
      obtain ⟨t, htS, htcard⟩ := Finset.exists_subset_card_eq hge3
      obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.mp htcard
      have hi : p i ≠ 0 := (Finset.mem_filter.mp (htS (by simp))).2
      have hj : p j ≠ 0 := (Finset.mem_filter.mp (htS (by simp))).2
      have hk : p k ≠ 0 := (Finset.mem_filter.mp (htS (by simp))).2
      have hqi : qform τ (v i) = 0 := (mul_eq_zero.mp (hker i)).resolve_left hi
      have hqj : qform τ (v j) = 0 := (mul_eq_zero.mp (hker j)).resolve_left hj
      have hqk : qform τ (v k) = 0 := (mul_eq_zero.mp (hker k)).resolve_left hk
      exact hzero (three_indep_annihilate_zero (hgp i j k hij hik hjk)
        (psd_quad_zero_imp_mulVec_zero hτ hqi)
        (psd_quad_zero_imp_mulVec_zero hτ hqj)
        (psd_quad_zero_imp_mulVec_zero hτ hqk))
    have hsum : ∑ j : Fin K, p j ≤ 2 := by
      calc
        ∑ j : Fin K, p j = ∑ j ∈ S, p j := by
          symm
          refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS => ?_
          simpa [S] using hjS
        _ ≤ ∑ _j ∈ S, (1 : ℝ) := Finset.sum_le_sum fun j _ => hp1 j
        _ = (S.card : ℝ) := by simp
        _ ≤ 2 := by exact_mod_cast hcard
    exact mul_le_mul_of_nonneg_right hsum (psd_qform_nonneg hτ ψ)

/-- **Theorem 1(a) — Measure-Theoretic Universal LHS Unweighted Bound:**
For any measure space `(Ω, μ)`, integrable PSD hidden states `τ : Ω → Mat3`,
measurable responses `p : Fin K → Ω → ℝ` in `[0, 1]`, general-position rays `v`,
and zero kernel expectations `∫ ω, p j ω * qform (τ ω) (v j) ∂μ = 0`, we have
`∑ j, ∫ ω, p j ω * qform (τ ω) ψ ∂μ ≤ 2 * ∫ ω, qform (τ ω) ψ ∂μ` for every `ψ : ℂ³`. -/
theorem lhs_unweighted_operator_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ}
    {v : Fin K → Vec3} (hgp : GeneralPosition v)
    (τ : Ω → Mat3) (hτ_psd : ∀ᵐ ω ∂μ, (τ ω).PosSemidef)
    (p : Fin K → Ω → ℝ)
    (hp_bounds : ∀ j, ∀ᵐ ω ∂μ, 0 ≤ p j ω ∧ p j ω ≤ 1)
    (h_int_v : ∀ j, Integrable (fun ω => p j ω * qform (τ ω) (v j)) μ)
    (h_ker : ∀ j, ∫ ω, p j ω * qform (τ ω) (v j) ∂μ = 0)
    (ψ : Vec3)
    (h_int_τψ : Integrable (fun ω => qform (τ ω) ψ) μ)
    (h_int_pψ : ∀ j, Integrable (fun ω => p j ω * qform (τ ω) ψ) μ) :
    ∑ j : Fin K, (∫ ω, p j ω * qform (τ ω) ψ ∂μ) ≤ 2 * ∫ ω, qform (τ ω) ψ ∂μ := by
  have hker_ae : ∀ j, ∀ᵐ ω ∂μ, p j ω * qform (τ ω) (v j) = 0 := by
    intro j
    have hnonneg : 0 ≤ᵐ[μ] fun ω => p j ω * qform (τ ω) (v j) := by
      filter_upwards [hτ_psd, hp_bounds j] with ω hpsd ⟨hp0, _⟩
      exact mul_nonneg hp0 (psd_qform_nonneg hpsd (v j))
    exact (integral_eq_zero_iff_of_nonneg_ae hnonneg (h_int_v j)).mp (h_ker j)
  have hker_all : ∀ᵐ ω ∂μ, ∀ j : Fin K, p j ω * qform (τ ω) (v j) = 0 :=
    ae_all_iff.mpr hker_ae
  have hp_all : ∀ᵐ ω ∂μ, ∀ j : Fin K, 0 ≤ p j ω ∧ p j ω ≤ 1 :=
    ae_all_iff.mpr hp_bounds
  have hpt : (fun ω => ∑ j : Fin K, p j ω * qform (τ ω) ψ) ≤ᵐ[μ]
      (fun ω => 2 * qform (τ ω) ψ) := by
    filter_upwards [hτ_psd, hp_all, hker_all] with ω hpsd hpb hka
    rw [← Finset.sum_mul]
    exact pointwise_lhs_two_bound hgp hpsd (fun j => (hpb j).1) (fun j => (hpb j).2) hka ψ
  calc
    ∑ j : Fin K, (∫ ω, p j ω * qform (τ ω) ψ ∂μ)
        = ∫ ω, (∑ j : Fin K, p j ω * qform (τ ω) ψ) ∂μ :=
          (integral_finsetSum Finset.univ fun j _ => h_int_pψ j).symm
    _ ≤ ∫ ω, 2 * qform (τ ω) ψ ∂μ :=
          integral_mono_ae (integrable_finsetSum Finset.univ fun j _ => h_int_pψ j)
            (h_int_τψ.const_mul 2) hpt
    _ = 2 * ∫ ω, qform (τ ω) ψ ∂μ := integral_const_mul 2 _

/-- **Theorem 1(b) — Analytic Reduction: Unweighted Implies All Weighted Bounds:**
For any `K ≥ 2`, non-negative weights `w : Fin K → ℝ`, and scalars `s j, r ≥ 0` satisfying
`s j ≤ r` and `∑ j, s j ≤ 2 * r`, we have `∑ j, w j * s j ≤ M * r` whenever `M` dominates
every pair sum `w i + w j` (`i ≠ j`). -/
theorem lhs_weighted_from_unweighted {K : ℕ} (hK : 2 ≤ K) (w s : Fin K → ℝ) (r M : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs0 : ∀ j, 0 ≤ s j) (hsr : ∀ j, s j ≤ r)
    (hsum : ∑ j : Fin K, s j ≤ 2 * r)
    (hM : ∀ i j : Fin K, i ≠ j → w i + w j ≤ M) :
    ∑ j : Fin K, w j * s j ≤ M * r := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := by
    refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i₁, _, hi₁_max⟩ := Finset.exists_max_image Finset.univ w hne
  set rest : Finset (Fin K) := Finset.univ.erase i₁
  have hrest_ne : rest.Nonempty := by
    have hcard : 1 < (Finset.univ : Finset (Fin K)).card := by simp; omega
    have hrc : 0 < rest.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₁)]
      omega
    exact Finset.card_pos.mp hrc
  obtain ⟨i₂, hi₂_rest, hi₂_max⟩ := Finset.exists_max_image rest w hrest_ne
  have hne12 : i₁ ≠ i₂ := (Finset.ne_of_mem_erase hi₂_rest).symm
  have hw2_le_w1 : w i₂ ≤ w i₁ := hi₁_max i₂ (Finset.mem_univ i₂)
  have hsplit : ∑ j : Fin K, w j * s j = w i₁ * s i₁ + ∑ j ∈ rest, w j * s j :=
    (Finset.add_sum_erase Finset.univ (fun j => w j * s j) (Finset.mem_univ i₁)).symm
  have hsum_split : ∑ j : Fin K, s j = s i₁ + ∑ j ∈ rest, s j :=
    (Finset.add_sum_erase Finset.univ s (Finset.mem_univ i₁)).symm
  have hrest_bound : ∑ j ∈ rest, w j * s j ≤ w i₂ * ∑ j ∈ rest, s j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hi₂_max j hj) (hs0 j)
  have hr0 : 0 ≤ r := le_trans (hs0 i₁) (hsr i₁)
  calc
    ∑ j : Fin K, w j * s j = w i₁ * s i₁ + ∑ j ∈ rest, w j * s j := hsplit
    _ ≤ w i₁ * s i₁ + w i₂ * ∑ j ∈ rest, s j := by linarith
    _ = (w i₁ - w i₂) * s i₁ + w i₂ * (∑ j : Fin K, s j) := by rw [hsum_split]; ring
    _ ≤ (w i₁ - w i₂) * r + w i₂ * (2 * r) := by
      have h1 : (w i₁ - w i₂) * s i₁ ≤ (w i₁ - w i₂) * r :=
        mul_le_mul_of_nonneg_left (hsr i₁) (by linarith)
      have h2 : w i₂ * (∑ j : Fin K, s j) ≤ w i₂ * (2 * r) :=
        mul_le_mul_of_nonneg_left hsum (hw i₂)
      linarith
    _ = (w i₁ + w i₂) * r := by ring
    _ ≤ M * r := mul_le_mul_of_nonneg_right (hM i₁ i₂ hne12) hr0

/-- **Deterministic Vertex Convex-Hull Reduction:**
For any `p : Fin K → ℝ` in `[0, 1]^K` and any linear objective `∑ j, p j * c j`, there exists
a deterministic subset `S : Finset (Fin K)` achieving at least the same value. -/
theorem stochastic_convex_hull_bound {K : ℕ} (p c : Fin K → ℝ)
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) :
    ∃ S : Finset (Fin K), ∑ j : Fin K, p j * c j ≤ ∑ j ∈ S, c j := by
  refine ⟨Finset.univ.filter (fun j => 0 ≤ c j), ?_⟩
  have hle : ∑ j : Fin K, p j * c j ≤ ∑ j : Fin K, (if 0 ≤ c j then c j else 0) := by
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hc
    · nlinarith [hp1 j]
    · nlinarith [hp0 j]
  simpa [Finset.sum_filter] using hle

/-- **Theorem 2(a) — Linear 6-Ray Steering Inequality for Measure-Theoretic LHS Models:**
If `Λ ≥ 0` satisfies the deterministic-subset PSD condition
`((|S| - 2) * qform P_ψ τ) ≤ Λ * ∑ j ∈ S, qform P_{v_j} τ` for every subset `S ⊆ Fin K`
and every PSD `τ : Mat3`, then every measure-theoretic 1-copy LHS assemblage obeys
`W_6ray = ∑ j, σ_ψ(j) - 2 * ρ_ψ - Λ * ∑ j, σ_v(j) ≤ 0`. -/
theorem linear_6ray_lhs_nonpos
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ}
    (v : Fin K → Vec3) (ψ : Vec3) (Λ : ℝ)
    (τ : Ω → Mat3) (hτ_psd : ∀ᵐ ω ∂μ, (τ ω).PosSemidef)
    (p : Fin K → Ω → ℝ)
    (hp_bounds : ∀ j, ∀ᵐ ω ∂μ, 0 ≤ p j ω ∧ p j ω ≤ 1)
    (h_sub : ∀ (S : Finset (Fin K)) (M : Mat3), M.PosSemidef →
      ((S.card : ℝ) - 2) * (qform M ψ / vecNormSq ψ) ≤
        Λ * ∑ j ∈ S, (qform M (v j) / vecNormSq (v j)))
    (h_int_ψ : Integrable (fun ω => qform (τ ω) ψ / vecNormSq ψ) μ)
    (h_int_pψ : ∀ j, Integrable (fun ω => p j ω * (qform (τ ω) ψ / vecNormSq ψ)) μ)
    (h_int_pv : ∀ j, Integrable (fun ω => p j ω * (qform (τ ω) (v j) / vecNormSq (v j))) μ) :
    (∑ j : Fin K, ∫ ω, p j ω * (qform (τ ω) ψ / vecNormSq ψ) ∂μ)
      - 2 * (∫ ω, qform (τ ω) ψ / vecNormSq ψ ∂μ)
      - Λ * (∑ j : Fin K, ∫ ω, p j ω * (qform (τ ω) (v j) / vecNormSq (v j)) ∂μ) ≤ 0 := by
  have hp_all : ∀ᵐ ω ∂μ, ∀ j : Fin K, 0 ≤ p j ω ∧ p j ω ≤ 1 := ae_all_iff.mpr hp_bounds
  set F : Ω → ℝ := fun ω =>
    (∑ j : Fin K, p j ω * (qform (τ ω) ψ / vecNormSq ψ))
      - 2 * (qform (τ ω) ψ / vecNormSq ψ)
      - Λ * (∑ j : Fin K, p j ω * (qform (τ ω) (v j) / vecNormSq (v j)))
  have hF_nonpos : F ≤ᵐ[μ] 0 := by
    filter_upwards [hτ_psd, hp_all] with ω hpsd hpb
    dsimp only [F, Pi.zero_apply]
    set c : Fin K → ℝ := fun j =>
      qform (τ ω) ψ / vecNormSq ψ - Λ * (qform (τ ω) (v j) / vecNormSq (v j))
    obtain ⟨S, hS⟩ := stochastic_convex_hull_bound (fun j => p j ω) c
      (fun j => (hpb j).1) (fun j => (hpb j).2)
    have hrew : (∑ j : Fin K, p j ω * (qform (τ ω) ψ / vecNormSq ψ))
        - Λ * (∑ j : Fin K, p j ω * (qform (τ ω) (v j) / vecNormSq (v j)))
        = ∑ j : Fin K, p j ω * c j := by
      simp only [c, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hSrew : ∑ j ∈ S, c j =
        (S.card : ℝ) * (qform (τ ω) ψ / vecNormSq ψ)
          - Λ * ∑ j ∈ S, (qform (τ ω) (v j) / vecNormSq (v j)) := by
      simp only [c, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    have hsubω := h_sub S (τ ω) hpsd
    linarith
  have hF_int : Integrable F μ := by
    exact ((integrable_finsetSum Finset.univ fun j _ => h_int_pψ j).sub
      (h_int_ψ.const_mul 2)).sub
      ((integrable_finsetSum Finset.univ fun j _ => h_int_pv j).const_mul Λ)
  have hF_le : ∫ ω, F ω ∂μ ≤ 0 := by
    calc
      ∫ ω, F ω ∂μ ≤ ∫ _ω, (0 : ℝ) ∂μ := integral_mono_ae hF_int (integrable_zero _ _ _) hF_nonpos
      _ = 0 := integral_zero _ _
  have hF_eq : ∫ ω, F ω ∂μ =
      (∑ j : Fin K, ∫ ω, p j ω * (qform (τ ω) ψ / vecNormSq ψ) ∂μ)
        - 2 * (∫ ω, qform (τ ω) ψ / vecNormSq ψ ∂μ)
        - Λ * (∑ j : Fin K, ∫ ω, p j ω * (qform (τ ω) (v j) / vecNormSq (v j)) ∂μ) := by
    have hA : Integrable (fun ω => ∑ j : Fin K, p j ω * (qform (τ ω) ψ / vecNormSq ψ)) μ :=
      integrable_finsetSum Finset.univ fun j _ => h_int_pψ j
    have hB : Integrable (fun ω => 2 * (qform (τ ω) ψ / vecNormSq ψ)) μ := h_int_ψ.const_mul 2
    have hC : Integrable (fun ω => Λ * ∑ j : Fin K, p j ω * (qform (τ ω) (v j) / vecNormSq (v j))) μ :=
      (integrable_finsetSum Finset.univ fun j _ => h_int_pv j).const_mul Λ
    calc
      ∫ ω, F ω ∂μ
          = ∫ ω, ((∑ j : Fin K, p j ω * (qform (τ ω) ψ / vecNormSq ψ)) -
              2 * (qform (τ ω) ψ / vecNormSq ψ)) ∂μ -
            ∫ ω, (Λ * ∑ j : Fin K, p j ω * (qform (τ ω) (v j) / vecNormSq (v j))) ∂μ :=
            integral_sub (hA.sub hB) hC
      _ = (∫ ω, (∑ j : Fin K, p j ω * (qform (τ ω) ψ / vecNormSq ψ)) ∂μ -
            2 * ∫ ω, (qform (τ ω) ψ / vecNormSq ψ) ∂μ) -
            (Λ * ∫ ω, (∑ j : Fin K, p j ω * (qform (τ ω) (v j) / vecNormSq (v j))) ∂μ) := by
            rw [integral_sub hA hB, integral_const_mul, integral_const_mul]
      _ = _ := by
            rw [integral_finsetSum Finset.univ fun j _ => h_int_pψ j,
              integral_finsetSum Finset.univ fun j _ => h_int_pv j]
  linarith

/-- **Theorem 2(b) — Schur-Complement Subset Criterion:**
For a PSD `3×3` matrix `V` with inverse `Vinv` (`V * Vinv = 1`),
`(k - 2) * P_ψ ≤ Λ • V` (meaning `∀ x, (k - 2) * |⟨ψ|x⟩|² / ‖ψ‖² ≤ Λ * ⟨x|V|x⟩`)
holds whenever `k ≥ 3` and `Λ ≥ (k - 2) * ⟨ψ|V⁻¹|ψ⟩ / ‖ψ‖²`. -/
theorem schur_subset_criterion
    {V Vinv : Mat3} (hV : V.PosSemidef) (_hVinv_H : Vinv.IsHermitian)
    (hVV : V * Vinv = 1) (ψ : Vec3) (hψ : ψ ≠ 0) {k : ℕ} (hk : 3 ≤ k) {Λ : ℝ}
    (hΛ : ((k : ℝ) - 2) * (qform Vinv ψ / vecNormSq ψ) ≤ Λ) (x : Vec3) :
    ((k : ℝ) - 2) * (Complex.normSq (star ψ ⬝ᵥ x) / vecNormSq ψ) ≤ Λ * qform V x := by
  have hkpos : (0 : ℝ) < (k : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hψpos : 0 < vecNormSq ψ := vecNormSq_pos hψ
  set y : Vec3 := Vinv.mulVec ψ
  have hVy : V.mulVec y = ψ := by
    simp [y, Matrix.mulVec_mulVec, hVV]
  have hyVy : qform V y = qform Vinv ψ := by
    unfold qform
    rw [hVy]
    have h1 : star (Vinv.mulVec ψ) ⬝ᵥ ψ = star (star ψ ⬝ᵥ Vinv.mulVec ψ) := (star_dot_comm _ _).symm
    rw [h1, Complex.star_def, Complex.conj_re]
  have hxVy : star x ⬝ᵥ V.mulVec y = star x ⬝ᵥ ψ := by rw [hVy]
  have hcs : Complex.normSq (star ψ ⬝ᵥ x) ≤ qform V x * qform Vinv ψ := by
    set c : ℂ := star ψ ⬝ᵥ x
    have hcx : star y ⬝ᵥ V.mulVec x = c := by
      rw [herm_dot_conj hV.1 y x, hxVy]
      exact star_dot_comm ψ x
    have hxc : star x ⬝ᵥ V.mulVec y = star c := by
      rw [hxVy]
      exact (star_dot_comm x ψ).symm
    have hpoly : ∀ t : ℝ, 0 ≤ t ^ 2 * qform V x - 2 * t * Complex.normSq c + Complex.normSq c * qform Vinv ψ := by
      intro t
      have h0 := psd_qform_nonneg hV ((t : ℂ) • x - c • y)
      have hexp : qform V ((t : ℂ) • x - c • y) =
          t ^ 2 * qform V x - 2 * t * Complex.normSq c + Complex.normSq c * qform Vinv ψ := by
        unfold qform
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
          star_sub, star_smul, star_smul, Complex.star_def, Complex.conj_ofReal]
        simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          hcx, hxc]
        have hcstar : star c * c = (Complex.normSq c : ℂ) := star_mul_self_eq_normSq c
        have hccstar : c * star c = (Complex.normSq c : ℂ) := by rw [mul_comm, hcstar]
        have hy_re : (star y ⬝ᵥ V.mulVec y).re = qform Vinv ψ := hyVy
        have h_eq :
            (t : ℂ) * ((t : ℂ) * (star x ⬝ᵥ V.mulVec x) - (starRingEnd ℂ) c * c) -
              c * ((t : ℂ) * star c - (starRingEnd ℂ) c * (star y ⬝ᵥ V.mulVec y)) =
            ((t ^ 2 : ℝ) : ℂ) * (star x ⬝ᵥ V.mulVec x) -
              ((2 * t * Complex.normSq c : ℝ) : ℂ) +
              (Complex.normSq c : ℂ) * (star y ⬝ᵥ V.mulVec y) := by
          have hsc : (starRingEnd ℂ) c = star c := rfl
          rw [hsc]
          calc
            _ = (t : ℂ) ^ 2 * (star x ⬝ᵥ V.mulVec x) - (t : ℂ) * (star c * c) -
                (t : ℂ) * (c * star c) + (c * star c) * (star y ⬝ᵥ V.mulVec y) := by ring
            _ = ((t ^ 2 : ℝ) : ℂ) * (star x ⬝ᵥ V.mulVec x) -
                (t : ℂ) * (Complex.normSq c : ℂ) -
                (t : ℂ) * (Complex.normSq c : ℂ) +
                (Complex.normSq c : ℂ) * (star y ⬝ᵥ V.mulVec y) := by rw [hcstar, hccstar]; push_cast; rfl
            _ = _ := by push_cast; ring
        rw [show (t : ℂ) * ((t : ℂ) * (star x ⬝ᵥ V.mulVec x) - (starRingEnd ℂ) c * c) -
            c * ((t : ℂ) * star c - (starRingEnd ℂ) c * (star y ⬝ᵥ V.mulVec y)) = _ from h_eq]
        simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, hy_re]
        dsimp only [qform]
      linarith
    by_cases hcz : Complex.normSq c = 0
    · rw [hcz]
      exact mul_nonneg (psd_qform_nonneg hV x) (by rw [← hyVy]; exact psd_qform_nonneg hV y)
    · have hcpos : 0 < Complex.normSq c := lt_of_le_of_ne (Complex.normSq_nonneg c) (Ne.symm hcz)
      by_cases hax : qform V x = 0
      · have h1 := hpoly (qform Vinv ψ + 1)
        rw [hax] at h1
        nlinarith [psd_qform_nonneg hV y, hyVy]
      · have hapos : 0 < qform V x := lt_of_le_of_ne (psd_qform_nonneg hV x) (Ne.symm hax)
        have hmin := hpoly (Complex.normSq c / qform V x)
        have halg : (Complex.normSq c / qform V x) ^ 2 * qform V x -
            2 * (Complex.normSq c / qform V x) * Complex.normSq c +
            Complex.normSq c * qform Vinv ψ =
            Complex.normSq c * (qform V x * qform Vinv ψ - Complex.normSq c) / qform V x := by
          field_simp; ring
        rw [halg] at hmin
        have hnum : 0 ≤ Complex.normSq c * (qform V x * qform Vinv ψ - Complex.normSq c) :=
          (div_nonneg_iff.mp hmin).elim (fun h => h.1) (fun h => by linarith)
        nlinarith
  have h1 : ((k : ℝ) - 2) * (Complex.normSq (star ψ ⬝ᵥ x) / vecNormSq ψ) ≤
      ((k : ℝ) - 2) * ((qform V x * qform Vinv ψ) / vecNormSq ψ) := by
    apply mul_le_mul_of_nonneg_left _ hkpos.le
    exact div_le_div_of_nonneg_right hcs hψpos.le
  have h2 : ((k : ℝ) - 2) * ((qform V x * qform Vinv ψ) / vecNormSq ψ) =
      (((k : ℝ) - 2) * (qform Vinv ψ / vecNormSq ψ)) * qform V x := by ring
  have h3 : (((k : ℝ) - 2) * (qform Vinv ψ / vecNormSq ψ)) * qform V x ≤ Λ * qform V x :=
    mul_le_mul_of_nonneg_right hΛ (psd_qform_nonneg hV x)
  linarith

/-- Quadratic form of a normalized rank-1 projector `projVec u` on `x`. -/
theorem qform_projVec (u x : Vec3) :
    qform (projVec u) x = Complex.normSq (star u ⬝ᵥ x) / vecNormSq u := by
  unfold qform projVec
  have hmv : (Matrix.vecMulVec u (star u)).mulVec x = (star u ⬝ᵥ x) • u := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [Matrix.smul_mulVec, hmv, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hstar : star x ⬝ᵥ u = star (star u ⬝ᵥ x) := (star_dot_comm x u).symm
  rw [hstar, mul_comm (star u ⬝ᵥ x), star_mul_self_eq_normSq, ← Complex.ofReal_inv]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [inv_mul_eq_div]

/-- Lifting the single-vector Schur inequality `∀ x, (|S|-2) |⟨ψ|x⟩|²/‖ψ‖² ≤ Λ ⟨x|V_S|x⟩`
directly to EVERY PSD `3×3` matrix `M` (via `CFC.sqrt M`). -/
theorem psd_lift_from_vec_bound {K : ℕ} (v : Fin K → Vec3) (ψ : Vec3) (Λ : ℝ)
    (S : Finset (Fin K))
    (hvec : ∀ x : Vec3, ((S.card : ℝ) - 2) * (Complex.normSq (star ψ ⬝ᵥ x) / vecNormSq ψ) ≤
      Λ * qform (∑ j ∈ S, projVec (v j)) x)
    {M : Mat3} (hM : M.PosSemidef) :
    ((S.card : ℝ) - 2) * (qform M ψ / vecNormSq ψ) ≤
      Λ * ∑ j ∈ S, (qform M (v j) / vecNormSq (v j)) := by
  set R : Mat3 := CFC.sqrt M
  have hRR : R * R = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  have hRH : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).1
  have hqM : ∀ u : Vec3, qform M u = ∑ r : Fin 3, Complex.normSq (star u ⬝ᵥ fun i => R i r) := by
    intro u
    unfold qform
    rw [← hRR, ← Matrix.mulVec_mulVec]
    have hRdot : star u ⬝ᵥ R.mulVec (R.mulVec u) = star (R.mulVec u) ⬝ᵥ (R.mulVec u) := by
      rw [herm_dot_conj hRH u (R.mulVec u), star_dot_comm]
    have hRu_eq : ∀ r : Fin 3, R.mulVec u r = star (star u ⬝ᵥ fun i => R i r) := by
      intro r
      simp only [Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul, star_star]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hri : star (R i r) = R r i := by
        have := congr_fun (congr_fun hRH r) i
        simpa [Matrix.conjTranspose_apply] using this
      rw [hri, mul_comm]
    rw [hRdot, star_dot_self_eq_vecNormSq, Complex.ofReal_re]
    unfold vecNormSq
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hRu_eq r, Complex.star_def, Complex.normSq_conj]
  have hsum_vec :
      ∑ r : Fin 3, ((S.card : ℝ) - 2) * (Complex.normSq (star ψ ⬝ᵥ fun i => R i r) / vecNormSq ψ) ≤
      ∑ r : Fin 3, Λ * qform (∑ j ∈ S, projVec (v j)) (fun i => R i r) :=
    Finset.sum_le_sum fun r _ => hvec (fun i => R i r)
  have hlhs :
      ∑ r : Fin 3, ((S.card : ℝ) - 2) * (Complex.normSq (star ψ ⬝ᵥ fun i => R i r) / vecNormSq ψ) =
      ((S.card : ℝ) - 2) * (qform M ψ / vecNormSq ψ) := by
    rw [hqM ψ, Finset.sum_div, ← Finset.mul_sum]
  have hqsum : ∀ x : Vec3,
      qform (∑ j ∈ S, projVec (v j)) x = ∑ j ∈ S, Complex.normSq (star (v j) ⬝ᵥ x) / vecNormSq (v j) := by
    intro x
    have hmv : (∑ j ∈ S, projVec (v j)).mulVec x = ∑ j ∈ S, (projVec (v j)).mulVec x := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    unfold qform
    rw [hmv, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact qform_projVec (v j) x
  have hrhs :
      ∑ r : Fin 3, Λ * qform (∑ j ∈ S, projVec (v j)) (fun i => R i r) =
      Λ * ∑ j ∈ S, (qform M (v j) / vecNormSq (v j)) := by
    simp_rw [hqsum, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hqM (v j), Finset.sum_div]
  linarith

/-- Exact maximally mixed 6-ray witness value `W_6ray(I_9/9) = -(2/3) Λ` (Theorem 2(b) derivation):
on `I_9/9`, `ρ_B = (1/3) I_3` and each steered state is `σ_{0|j} = (1/9) I_3`. -/
theorem maxMix9_witness_value (v : Fin 6 → Vec3) (hv : ∀ j, v j ≠ 0)
    (ψ : Vec3) (hψ : ψ ≠ 0) (Λ : ℝ) :
    (∑ _j : Fin 6, qform (((1 / 9 : ℝ) : ℂ) • (1 : Mat3)) ψ / vecNormSq ψ)
      - 2 * (qform (((1 / 3 : ℝ) : ℂ) • (1 : Mat3)) ψ / vecNormSq ψ)
      - Λ * (∑ j : Fin 6, qform (((1 / 9 : ℝ) : ℂ) • (1 : Mat3)) (v j) / vecNormSq (v j)) =
      -(2 / 3) * Λ := by
  have hqI : ∀ (c : ℝ) (u : Vec3), u ≠ 0 →
      qform ((c : ℂ) • (1 : Mat3)) u / vecNormSq u = c := by
    intro c u hu
    unfold qform
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      star_dot_self_eq_vecNormSq]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hpos : vecNormSq u ≠ 0 := (vecNormSq_pos hu).ne'
    field_simp [hpos]
  rw [hqI (1 / 9) ψ hψ, hqI (1 / 3) ψ hψ]
  have hv_eq : ∀ j : Fin 6, qform (((1 / 9 : ℝ) : ℂ) • (1 : Mat3)) (v j) / vecNormSq (v j) = 1 / 9 :=
    fun j => hqI (1 / 9) (v j) (hv j)
  simp_rw [hv_eq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

/-- **Theorem 2(b) — Exact White-Noise Interpolation Formula:**
For `W(ρ_ε) = (1 - ε) W₀ - (2/3) Λ ε` with `W₀ > 0` and `Λ > 0`, `W(ρ_ε) > 0` holds iff
`ε < W₀ / (W₀ + (2/3) Λ)`. -/
theorem white_noise_steering_pos_iff {W₀ Λ ε : ℝ} (hW : 0 < W₀) (hΛ : 0 < Λ) :
    0 < (1 - ε) * W₀ - (2 / 3) * Λ * ε ↔ ε < W₀ / (W₀ + (2 / 3) * Λ) := by
  have hden : 0 < W₀ + (2 / 3) * Λ := by linarith
  rw [lt_div_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- **Steerable Implies Entangled (Theorem 2(c)):**
Any finite convex combination of product states `∑ t, q_t (σ_t ⊗ τ_t)` satisfies the finite-sum
version of any valid 1-copy LHS inequality `W ≤ 0`. Contrapositively, a strict violation `W > 0`
proves the state is NOT separable (i.e., entangled). -/
theorem separable_lhs_nonpos {m K : ℕ} (q : Fin m → ℝ) (hq0 : ∀ t, 0 ≤ q t)
    (p : Fin K → Fin m → ℝ) (hp0 : ∀ j t, 0 ≤ p j t) (hp1 : ∀ j t, p j t ≤ 1)
    (τ : Fin m → Mat3) (hτ : ∀ t, (τ t).PosSemidef)
    (v : Fin K → Vec3) (ψ : Vec3) (Λ : ℝ)
    (h_sub : ∀ (S : Finset (Fin K)) (M : Mat3), M.PosSemidef →
      ((S.card : ℝ) - 2) * (qform M ψ / vecNormSq ψ) ≤
        Λ * ∑ j ∈ S, (qform M (v j) / vecNormSq (v j))) :
    (∑ j : Fin K, ∑ t : Fin m, q t * p j t * (qform (τ t) ψ / vecNormSq ψ))
      - 2 * (∑ t : Fin m, q t * (qform (τ t) ψ / vecNormSq ψ))
      - Λ * (∑ j : Fin K, ∑ t : Fin m, q t * p j t * (qform (τ t) (v j) / vecNormSq (v j))) ≤ 0 := by
  have hrew :
      (∑ j : Fin K, ∑ t : Fin m, q t * p j t * (qform (τ t) ψ / vecNormSq ψ))
        - 2 * (∑ t : Fin m, q t * (qform (τ t) ψ / vecNormSq ψ))
        - Λ * (∑ j : Fin K, ∑ t : Fin m, q t * p j t * (qform (τ t) (v j) / vecNormSq (v j)))
      = ∑ t : Fin m, q t *
          ((∑ j : Fin K, p j t * (qform (τ t) ψ / vecNormSq ψ))
            - 2 * (qform (τ t) ψ / vecNormSq ψ)
            - Λ * (∑ j : Fin K, p j t * (qform (τ t) (v j) / vecNormSq (v j)))) := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j t => q t * p j t * (qform (τ t) ψ / vecNormSq ψ))]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j t => q t * p j t * (qform (τ t) (v j) / vecNormSq (v j)))]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h1 : ∑ j : Fin K, q t * p j t * (qform (τ t) ψ / vecNormSq ψ) =
        q t * ∑ j : Fin K, p j t * (qform (τ t) ψ / vecNormSq ψ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ j : Fin K, Λ * (q t * p j t * (qform (τ t) (v j) / vecNormSq (v j))) =
        q t * (Λ * ∑ j : Fin K, p j t * (qform (τ t) (v j) / vecNormSq (v j))) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    have h3 : ∑ j : Fin K, Λ * (p j t * (qform (τ t) (v j) / vecNormSq (v j))) =
        Λ * ∑ j : Fin K, p j t * (qform (τ t) (v j) / vecNormSq (v j)) :=
      (Finset.mul_sum _ _ _).symm
    calc
      (∑ j : Fin K, q t * p j t * (qform (τ t) ψ / vecNormSq ψ)) -
          2 * (q t * (qform (τ t) ψ / vecNormSq ψ)) -
          ∑ j : Fin K, Λ * (q t * p j t * (qform (τ t) (v j) / vecNormSq (v j)))
          = q t * (∑ j : Fin K, p j t * (qform (τ t) ψ / vecNormSq ψ)) -
            2 * (q t * (qform (τ t) ψ / vecNormSq ψ)) -
            q t * (Λ * ∑ j : Fin K, p j t * (qform (τ t) (v j) / vecNormSq (v j))) := by
            rw [h1, h2]
      _ = q t * ((∑ j : Fin K, p j t * (qform (τ t) ψ / vecNormSq ψ)) -
            2 * (qform (τ t) ψ / vecNormSq ψ) -
            (∑ j : Fin K, Λ * (p j t * (qform (τ t) (v j) / vecNormSq (v j))))) := by
            rw [h3]; ring
  rw [hrew]
  refine Finset.sum_nonpos fun t _ => ?_
  refine mul_nonpos_of_nonneg_of_nonpos (hq0 t) ?_
  set c : Fin K → ℝ := fun j =>
    qform (τ t) ψ / vecNormSq ψ - Λ * (qform (τ t) (v j) / vecNormSq (v j))
  obtain ⟨S, hS⟩ := stochastic_convex_hull_bound (fun j => p j t) c (fun j => hp0 j t) (fun j => hp1 j t)
  have h1 : (∑ j : Fin K, p j t * (qform (τ t) ψ / vecNormSq ψ))
      - Λ * (∑ j : Fin K, p j t * (qform (τ t) (v j) / vecNormSq (v j)))
      = ∑ j : Fin K, p j t * c j := by
    simp only [c, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h2 : ∑ j ∈ S, c j =
      (S.card : ℝ) * (qform (τ t) ψ / vecNormSq ψ)
        - Λ * ∑ j ∈ S, (qform (τ t) (v j) / vecNormSq (v j)) := by
    simp only [c, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have h3 := h_sub S (τ t) (hτ t)
  linarith

end
end LHSBounds
