import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Symmetric 2-Extendibility, Convex Mixing Persistence, Support-Intersection Obstruction,
Separating Witnesses, Gershgorin Perturbation Certification, and Directional 2-Setting
Unsteerability (Theorems 4 & 5 Theory)

Author: Samuil Petkov.

We formalize in Lean 4.31.0:
1. Exact definitions on `ℂ³ ⊗ ℂ³` and `ℂ³ ⊗ ℂ³ ⊗ ℂ³`: `swapAB`, `swapBB'`, `trB'`, `ptB`,
   `Is2ExtendibleB`, `IsStrictPD2ExtendibleB`, and `IsBilaterally2Extendible`
   (explicitly two separate 2-extensions — NOT a simultaneous 4-party `(2,2)`-extension).
2. `strict_2ext_convex_persistence` & `bilateral_strict_2ext_convex_persistence`:
   If `ρ_{ε₀}` has a strictly PD symmetric 2-extension at `0 ≤ ε₀ < 1`, then for every
   `ε ∈ [ε₀, 1]`, `ρ_ε = (1 - ε) ρ + ε (I_9 / 9)` has an explicit strictly PD symmetric
   2-extension (by convex mixing with `I_27 / 27`).
3. `strict_interior_ppt`: If `ρ` and `ρ^{T_B}` are PSD, then for `ε ∈ (0, 1]`,
   `ρ_ε ≥ (ε/9) I_9` and `ρ_ε^{T_B} ≥ (ε/9) I_9` (full-rank strictly interior PPT).
4. `support_intersection_obstruction`: Any PSD symmetric 2-extension `X` of `ρ` satisfies
   `X (c ⊗ e_{b'}) = 0` and `X (J (c ⊗ e_{b'})) = 0` for every `c ∈ ker ρ` and `b' : Fin 3`.
5. `separating_witness_sound`: If `W ⊗ I_3 + J (W ⊗ I_3) J` is PSD, then every `B`-2-extendible
   state `ρ` obeys `Re Tr(W ρ) ≥ 0`. Hence `Re Tr(W ρ) < 0` proves `¬ Is2ExtendibleB ρ`.
6. `two_ext_B_implies_two_setting_BA_lhs`:
   If `ρ` is `B`-2-extendible, then for any two POVMs `{E_a}`, `{F_{a'}}` on the untrusted
   Bob side (`B → A` steering), the resulting two-setting Alice assemblage admits an explicit
   finite 1-copy LHS model (and symmetrically `A`-2-extendibility implies `A → B` unsteerability
   for any two untrusted Alice settings).
7. `ger_psd_of_row_l1`, `realMat_psd_of_gram_add_ger`, `liftSym27`, and
   `strictPD2Ext_of_symGram_residual`: Exact Gershgorin / row-`L₁` perturbation bounds and
   swap-symmetric linear right-inverse of `trB'` enabling exact kernel-checked certification of
   `27×27` strict-PD symmetric 2-extensions and `27×27` separating witnesses directly in Lean.
-/

open scoped BigOperators Matrix MatrixOrder ComplexOrder
open Finset

namespace Extendibility

noncomputable section

abbrev Idx9 := Fin 3 × Fin 3
abbrev Idx27 := Fin 3 × Fin 3 × Fin 3
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ
abbrev Mat9 := Matrix Idx9 Idx9 ℂ
abbrev Mat27 := Matrix Idx27 Idx27 ℂ

/-- Party swap `A ↔ B` on `ℂ³ ⊗ ℂ³`. -/
def swapAB (ρ : Mat9) : Mat9 :=
  Matrix.of fun p q => ρ (p.2, p.1) (q.2, q.1)

/-- Partial transpose on Bob `B`. -/
def ptB (ρ : Mat9) : Mat9 :=
  Matrix.of fun p q => ρ (p.1, q.2) (q.1, p.2)

/-- Swap of `B` and `B'` on `ℂ³ ⊗ ℂ³ ⊗ ℂ³`. -/
def swapBB' (X : Mat27) : Mat27 :=
  Matrix.of fun p q => X (p.1, p.2.2, p.2.1) (q.1, q.2.2, q.2.1)

/-- Partial trace over the third qutrit `B'`. -/
def trB' (X : Mat27) : Mat9 :=
  Matrix.of fun p q => ∑ k : Fin 3, X (p.1, p.2, k) (q.1, q.2, k)

/-- Isotropic white-noise state `ρ_ε = (1 - ε) ρ + ε (I_9 / 9)`. -/
def whiteNoise9 (ρ : Mat9) (ε : ℝ) : Mat9 :=
  ((1 - ε : ℝ) : ℂ) • ρ + ((ε / 9 : ℝ) : ℂ) • (1 : Mat9)

/-- Maximally mixed 3-qutrit state `I_27 / 27`. -/
def maxMix27 : Mat27 :=
  ((1 / 27 : ℝ) : ℂ) • (1 : Mat27)

/-- `ρ` is `B`-2-extendible iff there exists a PSD swap-symmetric `X_{ABB'}` with `Tr_{B'}(X) = ρ`. -/
def Is2ExtendibleB (ρ : Mat9) : Prop :=
  ∃ X : Mat27, X.PosSemidef ∧ swapBB' X = X ∧ trB' X = ρ

/-- `ρ` is strictly positive-definite `B`-2-extendible iff `∃ X, ∃ δ > 0, X - δ I_27 ≥ 0 ∧ J X J = X ∧ Tr_{B'}(X) = ρ`. -/
def IsStrictPD2ExtendibleB (ρ : Mat9) : Prop :=
  ∃ X : Mat27, (∃ δ : ℝ, 0 < δ ∧ (X - (δ : ℂ) • (1 : Mat27)).PosSemidef) ∧
    swapBB' X = X ∧ trB' X = ρ

/-- Bilateral 2-extendibility: two separate 2-extensions (one on `B`, one on `A = swapAB`).
Note: This does NOT claim a simultaneous 4-party `(2,2)`-extension. -/
def IsBilaterally2Extendible (ρ : Mat9) : Prop :=
  Is2ExtendibleB ρ ∧ Is2ExtendibleB (swapAB ρ)

def IsBilaterallyStrictPD2Extendible (ρ : Mat9) : Prop :=
  IsStrictPD2ExtendibleB ρ ∧ IsStrictPD2ExtendibleB (swapAB ρ)

theorem strictPD_imp_psd {X : Mat27} {δ : ℝ} (hδ : 0 < δ)
    (h : (X - (δ : ℂ) • (1 : Mat27)).PosSemidef) : X.PosSemidef := by
  have h1 : ((δ : ℂ) • (1 : Mat27)).PosSemidef := by
    apply Matrix.PosSemidef.smul Matrix.PosSemidef.one
    exact Complex.zero_le_real.mpr hδ.le
  have heq : X = (X - (δ : ℂ) • (1 : Mat27)) + (δ : ℂ) • (1 : Mat27) := by abel
  rw [heq]
  exact h.add h1

theorem strictPD2Ext_imp_2Ext {ρ : Mat9} (h : IsStrictPD2ExtendibleB ρ) : Is2ExtendibleB ρ := by
  rcases h with ⟨X, ⟨δ, hδ, hpd⟩, hsw, htr⟩
  exact ⟨X, strictPD_imp_psd hδ hpd, hsw, htr⟩

theorem swapBB'_add (X Y : Mat27) : swapBB' (X + Y) = swapBB' X + swapBB' Y := by
  ext p q; rfl

theorem swapBB'_smul (c : ℂ) (X : Mat27) : swapBB' (c • X) = c • swapBB' X := by
  ext p q; rfl

theorem swapBB'_one : swapBB' (1 : Mat27) = (1 : Mat27) := by
  ext ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
  simp only [swapBB', Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> by_cases hc : c1 = c2 <;> simp [ha, hb, hc]

theorem trB'_add (X Y : Mat27) : trB' (X + Y) = trB' X + trB' Y := by
  ext p q; simp [trB', Finset.sum_add_distrib]

theorem trB'_smul (c : ℂ) (X : Mat27) : trB' (c • X) = c • trB' X := by
  ext p q; simp [trB', Finset.mul_sum]

theorem trB'_one : trB' (1 : Mat27) = (3 : ℂ) • (1 : Mat9) := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [trB', Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : (a1, b1) = (a2, b2)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    simp
  · have hne : ∀ k : Fin 3, (a1, b1, k) ≠ (a2, b2, k) := by
      intro k hk
      apply h
      rcases Prod.mk.inj hk with ⟨rfl, hk2⟩
      rcases Prod.mk.inj hk2 with ⟨rfl, _⟩
      rfl
    simp [h, hne]

theorem trB'_maxMix27 : trB' maxMix27 = ((1 / 9 : ℝ) : ℂ) • (1 : Mat9) := by
  unfold maxMix27
  rw [trB'_smul, trB'_one, smul_smul]
  congr 1
  push_cast
  ring

theorem swapBB'_maxMix27 : swapBB' maxMix27 = maxMix27 := by
  unfold maxMix27
  rw [swapBB'_smul, swapBB'_one]

theorem swapAB_whiteNoise9 (ρ : Mat9) (ε : ℝ) :
    swapAB (whiteNoise9 ρ ε) = whiteNoise9 (swapAB ρ) ε := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [swapAB, whiteNoise9, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  have hiff : (b1, a1) = (b2, a2) ↔ (a1, b1) = (a2, b2) := by
    constructor <;> intro h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩ <;> rfl
  simp [hiff]

/-- **Theorem 5 Core — Convex Mixing Persistence of Strict PD 2-Extendibility:**
If `ρ_{ε₀}` is strictly PD `B`-2-extendible (`0 ≤ ε₀ < 1`), then for every `ε ∈ [ε₀, 1]`,
`ρ_ε` is strictly PD `B`-2-extendible. -/
theorem strict_2ext_convex_persistence (ρ : Mat9) {ε₀ ε : ℝ}
    (hε₀_lt : ε₀ < 1) (hε_ge : ε₀ ≤ ε) (hε_le : ε ≤ 1)
    (h0 : IsStrictPD2ExtendibleB (whiteNoise9 ρ ε₀)) :
    IsStrictPD2ExtendibleB (whiteNoise9 ρ ε) := by
  rcases h0 with ⟨X₀, ⟨δ₀, hδ₀, hpd₀⟩, hsw₀, htr₀⟩
  set α : ℝ := (1 - ε) / (1 - ε₀)
  set β : ℝ := (ε - ε₀) / (1 - ε₀)
  have hden : 0 < 1 - ε₀ := by linarith
  have hα0 : 0 ≤ α := div_nonneg (by linarith) hden.le
  have hβ0 : 0 ≤ β := div_nonneg (by linarith) hden.le
  have hαβ : α + β = 1 := by dsimp [α, β]; field_simp; ring
  set X : Mat27 := (α : ℂ) • X₀ + (β : ℂ) • maxMix27
  refine ⟨X, ?_, ?_, ?_⟩
  · set δ : ℝ := α * δ₀ + β / 27
    have hδ_pos : 0 < δ := by
      have hpos_sum : 0 < α + β := by linarith
      by_cases hαz : α = 0
      · have hβ1 : β = 1 := by linarith
        dsimp [δ]; rw [hαz, hβ1]; norm_num
      · have hαp : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
        dsimp [δ]; nlinarith
    refine ⟨δ, hδ_pos, ?_⟩
    have hdiff : X - (δ : ℂ) • (1 : Mat27) = (α : ℂ) • (X₀ - (δ₀ : ℂ) • (1 : Mat27)) := by
      dsimp only [X, maxMix27, δ]
      ext p q
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [hdiff]
    exact hpd₀.smul (Complex.zero_le_real.mpr hα0)
  · dsimp only [X]
    rw [swapBB'_add, swapBB'_smul, swapBB'_smul, hsw₀, swapBB'_maxMix27]
  · dsimp only [X]
    rw [trB'_add, trB'_smul, trB'_smul, htr₀, trB'_maxMix27]
    unfold whiteNoise9
    ext p q
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 : α * (1 - ε₀) = 1 - ε := by dsimp [α]; field_simp
    have h2 : α * (ε₀ / 9) + β * (1 / 9) = ε / 9 := by dsimp [α, β]; field_simp; ring
    have hc1 : (α : ℂ) * ((1 - ε₀ : ℝ) : ℂ) = ((1 - ε : ℝ) : ℂ) := by exact_mod_cast h1
    have hc2 : (α : ℂ) * ((ε₀ / 9 : ℝ) : ℂ) + (β : ℂ) * ((1 / 9 : ℝ) : ℂ) = ((ε / 9 : ℝ) : ℂ) := by
      exact_mod_cast h2
    calc
      (α : ℂ) * (((1 - ε₀ : ℝ) : ℂ) * ρ p q + ((ε₀ / 9 : ℝ) : ℂ) * (1 : Mat9) p q) +
          (β : ℂ) * (((1 / 9 : ℝ) : ℂ) * (1 : Mat9) p q)
          = ((α : ℂ) * ((1 - ε₀ : ℝ) : ℂ)) * ρ p q +
            ((α : ℂ) * ((ε₀ / 9 : ℝ) : ℂ) + (β : ℂ) * ((1 / 9 : ℝ) : ℂ)) * (1 : Mat9) p q := by ring
      _ = ((1 - ε : ℝ) : ℂ) * ρ p q + ((ε / 9 : ℝ) : ℂ) * (1 : Mat9) p q := by rw [hc1, hc2]

theorem bilateral_strict_2ext_convex_persistence (ρ : Mat9) {ε₀ ε : ℝ}
    (hε₀_lt : ε₀ < 1) (hε_ge : ε₀ ≤ ε) (hε_le : ε ≤ 1)
    (h0 : IsBilaterallyStrictPD2Extendible (whiteNoise9 ρ ε₀)) :
    IsBilaterallyStrictPD2Extendible (whiteNoise9 ρ ε) := by
  refine ⟨strict_2ext_convex_persistence ρ hε₀_lt hε_ge hε_le h0.1, ?_⟩
  rw [swapAB_whiteNoise9]
  apply strict_2ext_convex_persistence (swapAB ρ) hε₀_lt hε_ge hε_le
  rw [← swapAB_whiteNoise9]
  exact h0.2

/-- **Strict Interior Full-Rank PPT:** For `ρ, ρ^{T_B} ≥ 0` and `0 < ε ≤ 1`,
both `ρ_ε - (ε/9) I_9 ≥ 0` and `ρ_ε^{T_B} - (ε/9) I_9 ≥ 0`. -/
theorem strict_interior_ppt (ρ : Mat9) (hρ : ρ.PosSemidef) (hpt : (ptB ρ).PosSemidef)
    {ε : ℝ} (_hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (whiteNoise9 ρ ε - ((ε / 9 : ℝ) : ℂ) • (1 : Mat9)).PosSemidef ∧
    (ptB (whiteNoise9 ρ ε) - ((ε / 9 : ℝ) : ℂ) • (1 : Mat9)).PosSemidef := by
  have h1m : 0 ≤ 1 - ε := by linarith
  constructor
  · have heq : whiteNoise9 ρ ε - ((ε / 9 : ℝ) : ℂ) • (1 : Mat9) = ((1 - ε : ℝ) : ℂ) • ρ := by
      unfold whiteNoise9; abel
    rw [heq]
    exact hρ.smul (Complex.zero_le_real.mpr h1m)
  · have hpt_eq : ptB (whiteNoise9 ρ ε) - ((ε / 9 : ℝ) : ℂ) • (1 : Mat9) =
        ((1 - ε : ℝ) : ℂ) • ptB ρ := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [ptB, whiteNoise9, Matrix.sub_apply, Matrix.of_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have hiff : (a1, b2) = (a2, b1) ↔ (a1, b1) = (a2, b2) := by
        constructor <;> intro h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩ <;> rfl
      simp [hiff]
    rw [hpt_eq]
    exact hpt.smul (Complex.zero_le_real.mpr h1m)

/-- **Theorem 4(a) — Support-Intersection Obstruction:**
If `X` is a PSD swap-symmetric 2-extension of `ρ` and `c ∈ ker ρ` (`c† ρ c = 0`), then for every
`b' : Fin 3`, both `c ⊗ e_{b'}` and `J (c ⊗ e_{b'})` have zero quadratic form under `X`. -/
theorem support_intersection_obstruction {ρ : Mat9} {X : Mat27}
    (hX : X.PosSemidef) (hsw : swapBB' X = X) (htr : trB' X = ρ)
    (c : Idx9 → ℂ) (hc : star c ⬝ᵥ ρ.mulVec c = 0) (b' : Fin 3) :
    let v1 : Idx27 → ℂ := fun p => if p.2.2 = b' then c (p.1, p.2.1) else 0
    let v2 : Idx27 → ℂ := fun p => if p.2.1 = b' then c (p.1, p.2.2) else 0
    star v1 ⬝ᵥ X.mulVec v1 = 0 ∧ star v2 ⬝ᵥ X.mulVec v2 = 0 := by
  intro v1 v2
  set fk : Fin 3 → ℂ := fun k =>
    let vk : Idx27 → ℂ := fun p => if p.2.2 = k then c (p.1, p.2.1) else 0
    star vk ⬝ᵥ X.mulVec vk
  have hsum : ∑ k : Fin 3, fk k = star c ⬝ᵥ ρ.mulVec c := by
    rw [← htr]
    have hterm : ∀ k : Fin 3,
        fk k = ∑ p : Idx9, ∑ q : Idx9, star (c p) * X (p.1, p.2, k) (q.1, q.2, k) * c q := by
      intro k
      dsimp only [fk]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ => ?_
      rw [Finset.sum_eq_single k]
      · refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b2 _ => ?_
        rw [Finset.sum_eq_single k]
        · simp [mul_assoc]
        · intro c2 _ hc2; simp [hc2]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · intro c1 _ hc1; simp [hc1]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    simp_rw [hterm]
    rw [Finset.sum_comm]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, trB', Matrix.of_apply,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hnonneg : ∀ k : Fin 3, 0 ≤ (fk k).re := fun k => (Complex.nonneg_iff.mp (hX.dotProduct_mulVec_nonneg _)).1
  have him : ∀ k : Fin 3, (fk k).im = 0 := fun k => (Complex.nonneg_iff.mp (hX.dotProduct_mulVec_nonneg _)).2.symm
  have hsum_re : ∑ k : Fin 3, (fk k).re = 0 := by
    have := congr_arg Complex.re hsum
    rw [hc] at this
    simpa [Complex.re_sum] using this
  have hfb_re : (fk b').re = 0 := by
    have hle : (fk b').re ≤ ∑ k : Fin 3, (fk k).re :=
      Finset.single_le_sum (fun k _ => hnonneg k) (Finset.mem_univ b')
    linarith [hnonneg b']
  have hv1 : star v1 ⬝ᵥ X.mulVec v1 = 0 := Complex.ext hfb_re (him b')
  have hv2_eq : star v2 ⬝ᵥ X.mulVec v2 = star v1 ⬝ᵥ X.mulVec v1 := by
    have hsw_entry : ∀ a1 b1 c1 a2 b2 c2, X (a1, c1, b1) (a2, c2, b2) = X (a1, b1, c1) (a2, b2, c2) := by
      intro a1 b1 c1 a2 b2 c2
      have := congr_fun (congr_fun hsw (a1, b1, c1)) (a2, b2, c2)
      simpa [swapBB', Matrix.of_apply] using this
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type, Finset.mul_sum, v1, v2]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun c1 _ => ?_
    refine Finset.sum_congr rfl fun a2 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun c2 _ => ?_
    rw [hsw_entry]
  exact ⟨hv1, hv2_eq.trans hv1⟩

/-- Symmetrized lifted witness `M27(W) = W ⊗ I_3 + J (W ⊗ I_3) J`. -/
def liftWitness27 (W : Mat9) : Mat27 :=
  Matrix.of fun p q =>
    (if p.2.2 = q.2.2 then W (p.1, p.2.1) (q.1, q.2.1) else 0) +
    (if p.2.1 = q.2.1 then W (p.1, p.2.2) (q.1, q.2.2) else 0)

/-- Trace of product of two PSD matrices is non-negative (`(A * B).trace.re ≥ 0`). -/
theorem trace_mul_psd_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  set S : Matrix n n ℂ := CFC.sqrt A
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hSH : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).1
  have htr : (A * B).trace = (S * B * S).trace := by
    rw [← hSS, Matrix.mul_assoc, Matrix.trace_mul_comm S (S * B)]
  rw [htr, Matrix.trace, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have hdiag : (S * B * S) i i = star (fun j => S j i) ⬝ᵥ B.mulVec (fun j => S j i) := by
    simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    have hki : star (S k i) = S i k := by
      have := congr_fun (congr_fun hSH i) k
      simpa [Matrix.conjTranspose_apply] using this
    rw [hki]
    ring
  rw [Matrix.diag_apply, hdiag]
  exact (Complex.nonneg_iff.mp (hB.dotProduct_mulVec_nonneg _)).1

/-- **Theorem 4(b) — Separating Witness Soundness:**
If `liftWitness27 W = W ⊗ I_3 + J (W ⊗ I_3) J` is PSD, then for every `B`-2-extendible state `ρ`,
`Re Tr(W * ρ) ≥ 0`. Contrapositively, `Re Tr(W * ρ) < 0` certifies `¬ Is2ExtendibleB ρ`. -/
theorem separating_witness_sound {W ρ : Mat9} (hM : (liftWitness27 W).PosSemidef)
    (hext : Is2ExtendibleB ρ) : 0 ≤ (W * ρ).trace.re := by
  rcases hext with ⟨X, hX, hsw, htr⟩
  have hge : 0 ≤ (liftWitness27 W * X).trace.re := trace_mul_psd_nonneg hM hX
  have hident : (liftWitness27 W * X).trace = 2 * (W * ρ).trace := by
    rw [← htr]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, liftWitness27, trB',
      Matrix.of_apply, Fintype.sum_prod_type]
    have hsw_entry : ∀ a1 b1 c1 a2 b2 c2, X (a1, c1, b1) (a2, c2, b2) = X (a1, b1, c1) (a2, b2, c2) := by
      intro a1 b1 c1 a2 b2 c2
      have := congr_fun (congr_fun hsw (a1, b1, c1)) (a2, b2, c2)
      simpa [swapBB', Matrix.of_apply] using this
    simp only [add_mul, Finset.sum_add_distrib]
    have hterm1 :
        (∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ c1 : Fin 3,
          ∑ a2 : Fin 3, ∑ b2 : Fin 3, ∑ c2 : Fin 3,
            (if c1 = c2 then W (a1, b1) (a2, b2) else 0) * X (a2, b2, c2) (a1, b1, c1)) =
        ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
          W (a1, b1) (a2, b2) * ∑ k : Fin 3, X (a2, b2, k) (a1, b1, k) := by
      calc
        _ = ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ c1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
              W (a1, b1) (a2, b2) * X (a2, b2, c1) (a1, b1, c1) := by
              refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ =>
                Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun a2 _ =>
                Finset.sum_congr rfl fun b2 _ => ?_
              rw [Finset.sum_eq_single c1]
              · simp
              · intro c2 _ hc2; simp [Ne.symm hc2]
              · intro h; exact absurd (Finset.mem_univ c1) h
        _ = ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
              W (a1, b1) (a2, b2) * ∑ k : Fin 3, X (a2, b2, k) (a1, b1, k) := by
              refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ => ?_
              simp only [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a2 _ => ?_
              rw [Finset.sum_comm]
    have hterm2 :
        (∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ c1 : Fin 3,
          ∑ a2 : Fin 3, ∑ b2 : Fin 3, ∑ c2 : Fin 3,
            (if b1 = b2 then W (a1, c1) (a2, c2) else 0) * X (a2, b2, c2) (a1, b1, c1)) =
        ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
          W (a1, b1) (a2, b2) * ∑ k : Fin 3, X (a2, b2, k) (a1, b1, k) := by
      calc
        _ = ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ c1 : Fin 3, ∑ a2 : Fin 3, ∑ c2 : Fin 3,
              W (a1, c1) (a2, c2) * X (a2, b1, c2) (a1, b1, c1) := by
              refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ =>
                Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun a2 _ => ?_
              rw [Finset.sum_eq_single b1]
              · simp
              · intro b2 _ hb2; simp [Ne.symm hb2]
              · intro h; exact absurd (Finset.mem_univ b1) h
        _ = ∑ a1 : Fin 3, ∑ c1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ c2 : Fin 3,
              W (a1, c1) (a2, c2) * X (a2, c2, b1) (a1, c1, b1) := by
              refine Finset.sum_congr rfl fun a1 _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun b1 _ =>
                Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun c2 _ => ?_
              rw [hsw_entry]
        _ = ∑ a1 : Fin 3, ∑ c1 : Fin 3, ∑ a2 : Fin 3, ∑ c2 : Fin 3,
              W (a1, c1) (a2, c2) * ∑ k : Fin 3, X (a2, c2, k) (a1, c1, k) := by
              refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun c1 _ => ?_
              simp only [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a2 _ => ?_
              rw [Finset.sum_comm]
    rw [hterm1, hterm2, two_mul]
  rw [hident] at hge
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hge
  linarith

theorem not_2ext_of_witness {W ρ : Mat9} (hM : (liftWitness27 W).PosSemidef)
    (hneg : (W * ρ).trace.re < 0) : ¬ Is2ExtendibleB ρ :=
  fun hext => not_le_of_gt hneg (separating_witness_sound hM hext)

/-- Steered Alice state `σ_E = Tr_B[(I_A ⊗ E) ρ]` for Bob effect `E : Mat3`. -/
def steeredA (ρ : Mat9) (E : Mat3) : Mat3 :=
  Matrix.of fun a1 a2 => ∑ b1 : Fin 3, ∑ b2 : Fin 3, E b2 b1 * ρ (a1, b1) (a2, b2)

/-- Joint hidden Alice state `τ_{a, a'} = Tr_{B B'}[(I_A ⊗ E_a ⊗ F_{a'}) X]` constructed from a
`B`-2-extension `X_{ABB'}` and two untrusted Bob POVMs `{E_a}`, `{F_{a'}}`. -/
def jointHiddenA (X : Mat27) (E F : Mat3) : Mat3 :=
  Matrix.of fun a1 a2 =>
    ∑ b1 : Fin 3, ∑ c1 : Fin 3, ∑ b2 : Fin 3, ∑ c2 : Fin 3,
      E b2 b1 * F c2 c1 * X (a1, b1, c1) (a2, b2, c2)

/-- **Directional 2-Setting Unsteerability from 2-Extendibility:**
If `ρ` is `B`-2-extendible (`X_{ABB'}`), then for any two POVMs `{E_j}` (summing to `I_3`) and
`{F_k}` (summing to `I_3`) on the untrusted Bob side, the joint states `τ_{j, k} = jointHiddenA X (E j) (F k)`
are PSD and reproduce both steered assemblages via deterministic marginals:
`∑ k, τ_{j, k} = steeredA ρ (E j)` and `∑ j, τ_{j, k} = steeredA ρ (F k)`. -/
theorem two_ext_B_implies_two_setting_BA_lhs
    {m0 m1 : ℕ} {ρ : Mat9} (hext : Is2ExtendibleB ρ)
    (E : Fin m0 → Mat3) (hE_psd : ∀ j, (E j).PosSemidef) (hE_sum : ∑ j, E j = 1)
    (F : Fin m1 → Mat3) (hF_psd : ∀ k, (F k).PosSemidef) (hF_sum : ∑ k, F k = 1) :
    ∃ τ : Fin m0 → Fin m1 → Mat3,
      (∀ j k, (τ j k).PosSemidef) ∧
      (∀ j, ∑ k, τ j k = steeredA ρ (E j)) ∧
      (∀ k, ∑ j, τ j k = steeredA ρ (F k)) := by
  rcases hext with ⟨X, hX, hsw, htr⟩
  refine ⟨fun j k => jointHiddenA X (E j) (F k), ?_, ?_, ?_⟩
  · intro j k
    set SE : Mat3 := CFC.sqrt (E j)
    set SF : Mat3 := CFC.sqrt (F k)
    have hSE_sq : SE * SE = E j := CFC.sqrt_mul_sqrt_self (E j) (hE_psd j).nonneg
    have hSF_sq : SF * SF = F k := CFC.sqrt_mul_sqrt_self (F k) (hF_psd k).nonneg
    have hSE_H : SE.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (E j))).1
    have hSF_H : SF.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (F k))).1
    have hHerm : (jointHiddenA X (E j) (F k)).IsHermitian := by
      ext a1 a2
      simp only [Matrix.conjTranspose_apply, jointHiddenA, Matrix.of_apply, star_sum, star_mul]
      rw [Finset.sum_comm]
      have swap2 : ∀ (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ),
          (∑ b1, ∑ c1, ∑ b2, ∑ c2, f b1 c1 b2 c2) = ∑ b2, ∑ c2, ∑ b1, ∑ c1, f b1 c1 b2 c2 := by
        intro f
        calc
          ∑ b1, ∑ c1, ∑ b2, ∑ c2, f b1 c1 b2 c2
              = ∑ b1, ∑ b2, ∑ c1, ∑ c2, f b1 c1 b2 c2 := by
                refine Finset.sum_congr rfl fun b1 _ => Finset.sum_comm
          _ = ∑ b2, ∑ b1, ∑ c1, ∑ c2, f b1 c1 b2 c2 := Finset.sum_comm
          _ = ∑ b2, ∑ b1, ∑ c2, ∑ c1, f b1 c1 b2 c2 := by
                refine Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun b1 _ => Finset.sum_comm
          _ = ∑ b2, ∑ c2, ∑ b1, ∑ c1, f b1 c1 b2 c2 := by
                refine Finset.sum_congr rfl fun b2 _ => Finset.sum_comm
      rw [← Finset.sum_comm]
      rw [swap2]
      refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun c1 _ =>
        Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun c2 _ => ?_
      have hEj : star (E j b1 b2) = E j b2 b1 := by
        have := congr_fun (congr_fun (hE_psd j).1 b2) b1
        simpa [Matrix.conjTranspose_apply] using this
      have hFk : star (F k c1 c2) = F k c2 c1 := by
        have := congr_fun (congr_fun (hF_psd k).1 c2) c1
        simpa [Matrix.conjTranspose_apply] using this
      have hXij : star (X (a2, b2, c2) (a1, b1, c1)) = X (a1, b1, c1) (a2, b2, c2) := by
        have := congr_fun (congr_fun hX.1 (a1, b1, c1)) (a2, b2, c2)
        simpa [Matrix.conjTranspose_apply] using this
      rw [hEj, hFk, hXij]; ring
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun z => ?_
    have hdecomp : star z ⬝ᵥ (jointHiddenA X (E j) (F k)).mulVec z =
        ∑ r : Fin 3, ∑ s : Fin 3,
          let w : Idx27 → ℂ := fun p => z p.1 * SE p.2.1 r * SF p.2.2 s
          star w ⬝ᵥ X.mulVec w := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, jointHiddenA, Matrix.of_apply,
        Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
      have hE_exp : ∀ b1 b2, E j b2 b1 = ∑ r : Fin 3, star (SE b1 r) * SE b2 r := by
        intro b1 b2
        rw [← hSE_sq, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ => ?_
        have h1 : star (SE b1 r) = SE r b1 := by
          have := congr_fun (congr_fun hSE_H r) b1
          simpa [Matrix.conjTranspose_apply] using this
        rw [h1, mul_comm]
      have hF_exp : ∀ c1 c2, F k c2 c1 = ∑ s : Fin 3, star (SF c1 s) * SF c2 s := by
        intro c1 c2
        rw [← hSF_sq, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun s _ => ?_
        have h1 : star (SF c1 s) = SF s c1 := by
          have := congr_fun (congr_fun hSF_H s) c1
          simpa [Matrix.conjTranspose_apply] using this
        rw [h1, mul_comm]
      simp_rw [hE_exp, hF_exp]
      simp only [Finset.sum_mul, Finset.mul_sum, star_mul]
      trans (∑ r : Fin 3, ∑ s : Fin 3,
        ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ c1 : Fin 3,
          ∑ a2 : Fin 3, ∑ b2 : Fin 3, ∑ c2 : Fin 3,
            star (z a1) * star (SE b1 r) * star (SF c1 s) *
              X (a1, b1, c1) (a2, b2, c2) * (z a2 * SE b2 r * SF c2 s))
      · trans (∑ a1 : Fin 3, ∑ a2 : Fin 3, ∑ b1 : Fin 3, ∑ c1 : Fin 3, ∑ b2 : Fin 3, ∑ c2 : Fin 3,
            ∑ r : Fin 3, ∑ s : Fin 3,
              star (z a1) * star (SE b1 r) * star (SF c1 s) *
                X (a1, b1, c1) (a2, b2, c2) * (z a2 * SE b2 r * SF c2 s))
        · refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
            Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun c1 _ =>
            Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun c2 _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
        · have pull : ∀ (g : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ),
              (∑ a1, ∑ a2, ∑ b1, ∑ c1, ∑ b2, ∑ c2, ∑ r, ∑ s, g a1 a2 b1 c1 b2 c2 r s) =
              ∑ r, ∑ s, ∑ a1, ∑ b1, ∑ c1, ∑ a2, ∑ b2, ∑ c2, g a1 a2 b1 c1 b2 c2 r s := by
            intro g
            have h1 : (∑ a1, ∑ a2, ∑ b1, ∑ c1, ∑ b2, ∑ c2, ∑ r, ∑ s, g a1 a2 b1 c1 b2 c2 r s) =
                ∑ a1, ∑ b1, ∑ c1, ∑ a2, ∑ b2, ∑ c2, ∑ r, ∑ s, g a1 a2 b1 c1 b2 c2 r s := by
              refine Finset.sum_congr rfl fun a1 _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b1 _ => Finset.sum_comm
            rw [h1]
            have pull1 : ∀ (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ),
                (∑ a1, ∑ b1, ∑ c1, ∑ a2, ∑ b2, ∑ c2, ∑ r, f a1 b1 c1 a2 b2 c2 r) =
                ∑ r, ∑ a1, ∑ b1, ∑ c1, ∑ a2, ∑ b2, ∑ c2, f a1 b1 c1 a2 b2 c2 r := by
              intro f
              calc
                _ = ∑ a1, ∑ b1, ∑ c1, ∑ a2, ∑ b2, ∑ r, ∑ c2, f a1 b1 c1 a2 b2 c2 r := by
                    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ a1, ∑ b1, ∑ c1, ∑ a2, ∑ r, ∑ b2, ∑ c2, f a1 b1 c1 a2 b2 c2 r := by
                    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ a1, ∑ b1, ∑ c1, ∑ r, ∑ a2, ∑ b2, ∑ c2, f a1 b1 c1 a2 b2 c2 r := by
                    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ a1, ∑ b1, ∑ r, ∑ c1, ∑ a2, ∑ b2, ∑ c2, f a1 b1 c1 a2 b2 c2 r := by
                    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ a1, ∑ r, ∑ b1, ∑ c1, ∑ a2, ∑ b2, ∑ c2, f a1 b1 c1 a2 b2 c2 r := by
                    refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ r, ∑ a1, ∑ b1, ∑ c1, ∑ a2, ∑ b2, ∑ c2, f a1 b1 c1 a2 b2 c2 r := Finset.sum_comm
            rw [pull1 (fun a1 b1 c1 a2 b2 c2 r => ∑ s, g a1 a2 b1 c1 b2 c2 r s)]
            refine Finset.sum_congr rfl fun r _ => ?_
            exact pull1 (fun a1 b1 c1 a2 b2 c2 s => g a1 a2 b1 c1 b2 c2 r s)
          exact pull _
      · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
          Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ =>
          Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun a2 _ =>
          Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun c2 _ => by ring
    rw [hdecomp]
    exact Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => hX.dotProduct_mulVec_nonneg _
  · intro j
    ext a1 a2
    simp only [Matrix.sum_apply, jointHiddenA, steeredA, Matrix.of_apply]
    rw [← htr]
    simp only [trB', Matrix.of_apply, Finset.mul_sum]
    trans (∑ b1 : Fin 3, ∑ c1 : Fin 3, ∑ b2 : Fin 3, ∑ c2 : Fin 3,
      E j b2 b1 * (∑ k : Fin m1, F k c2 c1) * X (a1, b1, c1) (a2, b2, c2))
    · simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b2 _ => ?_
      rw [Finset.sum_comm]
    · have hF1 : ∀ c2 c1, ∑ k : Fin m1, F k c2 c1 = (1 : Mat3) c2 c1 := fun c2 c1 => by
        simpa [Matrix.sum_apply] using congr_fun (congr_fun hF_sum c2) c1
      simp_rw [hF1, Matrix.one_apply]
      refine Finset.sum_congr rfl fun b1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun c1 _ => ?_
      rw [Finset.sum_eq_single c1]
      · simp
      · intro c2 _ hc2; simp [hc2]
      · intro h; exact absurd (Finset.mem_univ c1) h
  · intro k
    ext a1 a2
    simp only [Matrix.sum_apply, jointHiddenA, steeredA, Matrix.of_apply]
    rw [← htr]
    simp only [trB', Matrix.of_apply, Finset.mul_sum]
    have hsw_entry : ∀ b1 c1 b2 c2, X (a1, c1, b1) (a2, c2, b2) = X (a1, b1, c1) (a2, b2, c2) := by
      intro b1 c1 b2 c2
      have := congr_fun (congr_fun hsw (a1, b1, c1)) (a2, b2, c2)
      simpa [swapBB', Matrix.of_apply] using this
    trans (∑ b1 : Fin 3, ∑ c1 : Fin 3, ∑ b2 : Fin 3, ∑ c2 : Fin 3,
      (∑ j : Fin m0, E j b2 b1) * F k c2 c1 * X (a1, b1, c1) (a2, b2, c2))
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b2 _ => ?_
      rw [Finset.sum_comm]
    · have hE1 : ∀ b2 b1, ∑ j : Fin m0, E j b2 b1 = (1 : Mat3) b2 b1 := fun b2 b1 => by
        simpa [Matrix.sum_apply] using congr_fun (congr_fun hE_sum b2) b1
      simp_rw [hE1, Matrix.one_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c1 _ => ?_
      calc
        ∑ b1 : Fin 3, ∑ b2 : Fin 3, ∑ c2 : Fin 3,
            (if b2 = b1 then (1 : ℂ) else 0) * F k c2 c1 * X (a1, b1, c1) (a2, b2, c2)
            = ∑ b1 : Fin 3, ∑ c2 : Fin 3, F k c2 c1 * X (a1, b1, c1) (a2, b1, c2) := by
              refine Finset.sum_congr rfl fun b1 _ => ?_
              rw [Finset.sum_eq_single b1]
              · simp
              · intro b2 _ hb2; simp [hb2]
              · intro h; exact absurd (Finset.mem_univ b1) h
        _ = ∑ c2 : Fin 3, ∑ b1 : Fin 3, F k c2 c1 * X (a1, c1, b1) (a2, c2, b1) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c2 _ => Finset.sum_congr rfl fun b1 _ => ?_
              rw [hsw_entry]

/-! ### Exact Gershgorin / Row-`L₁` Perturbation Bounds and Swap-Symmetric Right-Inverse of `trB'` -/

/-- **Real Symmetric Gershgorin / Row-`L₁` PSD Lemma:**
If `E : Matrix n n ℝ` is symmetric (`E j i = E i j`) and every row `L₁` sum satisfies
`∑ j, |E i j| ≤ δ`, then `E_C + δ • 1` is positive semidefinite over `ℂ`. -/
theorem ger_psd_of_row_l1 {n : Type*} [Fintype n] [DecidableEq n]
    (E : Matrix n n ℝ) (hE_sym : ∀ i j, E j i = E i j) {δ : ℝ}
    (hrow : ∀ i : n, ∑ j : n, |E i j| ≤ δ) :
    ((Matrix.of fun i j => (E i j : ℂ)) + (δ : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := by
  set EC : Matrix n n ℂ := Matrix.of fun i j => (E i j : ℂ)
  have hH_EC : EC.IsHermitian := by
    ext i j
    simp only [EC, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def,
      Complex.conj_ofReal, hE_sym]
  have hH : (EC + (δ : ℂ) • (1 : Matrix n n ℂ)).IsHermitian := by
    refine hH_EC.add ?_
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      star_mul', Complex.star_def, Complex.conj_ofReal]
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_
  have him : (star v ⬝ᵥ (EC + (δ : ℂ) • 1).mulVec v).im = 0 := by
    have hconj : star (star v ⬝ᵥ (EC + (δ : ℂ) • 1).mulVec v) =
        star v ⬝ᵥ (EC + (δ : ℂ) • 1).mulVec v := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul, star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hij : star ((EC + (δ : ℂ) • 1) j i) = (EC + (δ : ℂ) • 1) i j := by
        have := congr_fun (congr_fun hH i) j
        simpa [Matrix.conjTranspose_apply] using this
      rw [hij]; ring
    have := congr_arg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  have hre_bound : 0 ≤ (star v ⬝ᵥ (EC + (δ : ℂ) • 1).mulVec v).re := by
    have hexp : (star v ⬝ᵥ (EC + (δ : ℂ) • 1).mulVec v).re =
        (∑ i : n, ∑ j : n, E i j * (star (v i) * v j).re) +
          δ * ∑ i : n, Complex.normSq (v i) := by
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul, Complex.add_re]
      congr 1
      · simp only [dotProduct, Matrix.mulVec, Pi.star_apply, EC, Matrix.of_apply,
          Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have : star (v i) * ((E i j : ℂ) * v j) = (E i j : ℂ) * (star (v i) * v j) := by ring
        rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      · have hv_dot : star v ⬝ᵥ v = ((∑ i : n, Complex.normSq (v i) : ℝ) : ℂ) := by
          simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          apply Complex.ext
          · simp [Complex.normSq_apply]
          · simp [Complex.normSq_apply]; ring
        rw [hv_dot, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hexp]
    have hterm : ∀ i j : n,
        -(|E i j| * ((Complex.normSq (v i) + Complex.normSq (v j)) / 2)) ≤
          E i j * (star (v i) * v j).re := by
      intro i j
      have hre_le : |(star (v i) * v j).re| ≤ (Complex.normSq (v i) + Complex.normSq (v j)) / 2 := by
        have h1 : (star (v i) * v j).re = (v i).re * (v j).re + (v i).im * (v j).im := by
          simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
        rw [h1, Complex.normSq_apply, Complex.normSq_apply, abs_le]
        constructor <;> nlinarith [sq_nonneg ((v i).re + (v j).re), sq_nonneg ((v i).im + (v j).im),
          sq_nonneg ((v i).re - (v j).re), sq_nonneg ((v i).im - (v j).im)]
      have habs : |E i j * (star (v i) * v j).re| ≤
          |E i j| * ((Complex.normSq (v i) + Complex.normSq (v j)) / 2) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hre_le (abs_nonneg _)
      exact (abs_le.mp habs).1
    have hsum_le :
        -(∑ i : n, ∑ j : n, |E i j| * ((Complex.normSq (v i) + Complex.normSq (v j)) / 2)) ≤
          ∑ i : n, ∑ j : n, E i j * (star (v i) * v j).re := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j _ => hterm i j
    have hsym_sum :
        ∑ i : n, ∑ j : n, |E i j| * ((Complex.normSq (v i) + Complex.normSq (v j)) / 2) =
          ∑ i : n, (∑ j : n, |E i j|) * Complex.normSq (v i) := by
      have hsplit :
          ∑ i : n, ∑ j : n, |E i j| * ((Complex.normSq (v i) + Complex.normSq (v j)) / 2) =
          (∑ i : n, ∑ j : n, |E i j| * (Complex.normSq (v i) / 2)) +
          (∑ i : n, ∑ j : n, |E i j| * (Complex.normSq (v j) / 2)) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit]
      have h2 :
          ∑ i : n, ∑ j : n, |E i j| * (Complex.normSq (v j) / 2) =
          ∑ i : n, ∑ j : n, |E i j| * (Complex.normSq (v i) / 2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [hE_sym j i]
      rw [h2, ← two_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hdom :
        ∑ i : n, (∑ j : n, |E i j|) * Complex.normSq (v i) ≤ δ * ∑ i : n, Complex.normSq (v i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hrow i) (Complex.normSq_nonneg _)
    linarith
  exact Complex.nonneg_iff.mpr ⟨hre_bound, him.symm⟩

/-- **Gram + Gershgorin PSD Certification Lemma:**
Given symmetric real `M : Matrix n n ℝ`, real factor `R : Matrix n n ℝ`, `scale > 0`, and `δ ≥ 0`:
if every row `L₁` sum of `M - (1/scale) Rᵀ R - δ • 1` is `≤ δ`, then `M_C` is PSD. -/
theorem realMat_psd_of_gram_add_ger {n : Type*} [Fintype n] [DecidableEq n]
    (M R : Matrix n n ℝ) (hM_sym : ∀ i j, M j i = M i j)
    {scale δ : ℝ} (hscale : 0 < scale)
    (hrow : ∀ i : n, ∑ j : n, |M i j - (∑ k : n, R k i * R k j) / scale - (if i = j then δ else 0)| ≤ δ) :
    (Matrix.of fun i j => (M i j : ℂ)).PosSemidef := by
  set E : Matrix n n ℝ := Matrix.of fun i j =>
    M i j - (∑ k : n, R k i * R k j) / scale - (if i = j then δ else 0)
  have hE_sym : ∀ i j, E j i = E i j := by
    intro i j
    simp only [E, Matrix.of_apply, hM_sym j i, eq_comm (a := j) (b := i)]
    have hsum : (∑ k : n, R k j * R k i) = ∑ k : n, R k i * R k j :=
      Finset.sum_congr rfl fun k _ => mul_comm (R k j) (R k i)
    rw [hsum]
  have hE_psd : ((Matrix.of fun i j => (E i j : ℂ)) + (δ : ℂ) • (1 : Matrix n n ℂ)).PosSemidef :=
    ger_psd_of_row_l1 E hE_sym hrow
  have hGram_psd :
      (((scale⁻¹ : ℝ) : ℂ) • ∑ k : n,
        Matrix.vecMulVec (fun i => (R k i : ℂ)) (star (fun i => (R k i : ℂ)))).PosSemidef := by
    refine (Matrix.posSemidef_sum Finset.univ fun k _ =>
      Matrix.posSemidef_vecMulVec_self_star _).smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hscale.le))
  have hM_eq : (Matrix.of fun i j => (M i j : ℂ)) =
      (((scale⁻¹ : ℝ) : ℂ) • ∑ k : n,
        Matrix.vecMulVec (fun i => (R k i : ℂ)) (star (fun i => (R k i : ℂ)))) +
      ((Matrix.of fun i j => (E i j : ℂ)) + (δ : ℂ) • (1 : Matrix n n ℂ)) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
      Matrix.of_apply, Matrix.one_apply, Pi.star_apply, smul_eq_mul, E,
      Complex.star_def, Complex.conj_ofReal]
    have hsplit : (M i j : ℂ) =
        ((scale⁻¹ : ℝ) : ℂ) * (∑ k : n, (R k i : ℂ) * (R k j : ℂ)) +
        (((M i j - (∑ k : n, R k i * R k j) / scale - (if i = j then δ else 0) : ℝ) : ℂ) +
          (δ : ℂ) * (if i = j then (1 : ℂ) else 0)) := by
      have hreal : M i j = scale⁻¹ * (∑ k : n, R k i * R k j) +
          ((M i j - (∑ k : n, R k i * R k j) / scale - (if i = j then δ else 0)) +
            δ * (if i = j then (1 : ℝ) else 0)) := by
        split_ifs <;> (rw [div_eq_inv_mul]; ring)
      have hcast := congr_arg (fun x : ℝ => (x : ℂ)) hreal
      push_cast at hcast
      by_cases hij : i = j <;> simp [hij] at hcast ⊢ <;> exact hcast
    exact hsplit
  rw [hM_eq]
  exact hGram_psd.add hE_psd

/-- Explicit swap-symmetric linear right-inverse of `trB'` on real `9×9` matrices:
`liftSym27 Δ = (1/3)(Δ ⊗ I_3 + J (Δ ⊗ I_3) J) - (1/9)(Tr_B(Δ) ⊗ I_9)`. -/
def liftSym27 (Δ : Matrix Idx9 Idx9 ℝ) : Matrix Idx27 Idx27 ℝ :=
  Matrix.of fun p q =>
    (if p.2.2 = q.2.2 then Δ (p.1, p.2.1) (q.1, q.2.1) / 3 else 0) +
    (if p.2.1 = q.2.1 then Δ (p.1, p.2.2) (q.1, q.2.2) / 3 else 0) -
    (if p.2.1 = q.2.1 ∧ p.2.2 = q.2.2 then
      (∑ b : Fin 3, Δ (p.1, b) (q.1, b)) / 9 else 0)

theorem liftSym27_symm (Δ : Matrix Idx9 Idx9 ℝ) (hΔ : ∀ u v, Δ v u = Δ u v) (p q : Idx27) :
    liftSym27 Δ q p = liftSym27 Δ p q := by
  simp only [liftSym27, Matrix.of_apply, eq_comm (a := q.2.2), eq_comm (a := q.2.1), hΔ]

theorem liftSym27_swapBB' (Δ : Matrix Idx9 Idx9 ℝ) :
    swapBB' (Matrix.of fun p q => (liftSym27 Δ p q : ℂ)) =
      Matrix.of fun p q => (liftSym27 Δ p q : ℂ) := by
  ext ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
  simp only [swapBB', liftSym27, Matrix.of_apply]
  have hiff : (c1 = c2 ∧ b1 = b2) ↔ (b1 = b2 ∧ c1 = c2) := and_comm
  simp only [hiff]
  push_cast
  ring

theorem liftSym27_trB' (Δ : Matrix Idx9 Idx9 ℝ) :
    trB' (Matrix.of fun p q => (liftSym27 Δ p q : ℂ)) =
      Matrix.of fun p q => (Δ p q : ℂ) := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [trB', liftSym27, Matrix.of_apply, Complex.ofReal_sub, Complex.ofReal_add,
    ↓reduceIte, and_true]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ _k : Fin 3, ((Δ (a1, b1) (a2, b2) / 3 : ℝ) : ℂ)) = (Δ (a1, b1) (a2, b2) : ℂ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have h2 : (∑ k : Fin 3, ((if b1 = b2 then Δ (a1, k) (a2, k) / 3 else 0 : ℝ) : ℂ)) =
      (∑ _k : Fin 3, ((if b1 = b2 then (∑ b : Fin 3, Δ (a1, b) (a2, b)) / 9 else 0 : ℝ) : ℂ)) := by
    by_cases hb : b1 = b2
    · simp only [hb, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Complex.ofReal_div, Complex.ofReal_sum, ← Finset.sum_div]
      push_cast; ring
    · simp [hb]
  rw [h1, h2, add_sub_cancel_right]

theorem liftSym27_row_l1_le (Δ : Matrix Idx9 Idx9 ℝ) {B : ℝ}
    (hrow : ∀ u : Idx9, ∑ v : Idx9, |Δ u v| ≤ B) (p : Idx27) :
    ∑ q : Idx27, |liftSym27 Δ p q| ≤ B := by
  rcases p with ⟨a1, b1, c1⟩
  have htri : ∀ q : Idx27, |liftSym27 Δ (a1, b1, c1) q| ≤
      (if c1 = q.2.2 then |Δ (a1, b1) (q.1, q.2.1)| / 3 else 0) +
      (if b1 = q.2.1 then |Δ (a1, c1) (q.1, q.2.2)| / 3 else 0) +
      (if b1 = q.2.1 ∧ c1 = q.2.2 then (∑ b : Fin 3, |Δ (a1, b) (q.1, b)|) / 9 else 0) := by
    intro q
    dsimp only [liftSym27, Matrix.of_apply]
    have hA : |(if c1 = q.2.2 then Δ (a1, b1) (q.1, q.2.1) / 3 else 0)| =
        if c1 = q.2.2 then |Δ (a1, b1) (q.1, q.2.1)| / 3 else 0 := by
      split_ifs <;> simp [abs_div]
    have hB : |(if b1 = q.2.1 then Δ (a1, c1) (q.1, q.2.2) / 3 else 0)| =
        if b1 = q.2.1 then |Δ (a1, c1) (q.1, q.2.2)| / 3 else 0 := by
      split_ifs <;> simp [abs_div]
    have hC : |(if b1 = q.2.1 ∧ c1 = q.2.2 then (∑ b : Fin 3, Δ (a1, b) (q.1, b)) / 9 else 0)| ≤
        if b1 = q.2.1 ∧ c1 = q.2.2 then (∑ b : Fin 3, |Δ (a1, b) (q.1, b)|) / 9 else 0 := by
      split_ifs
      · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 9)]
        exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
      · simp
    have habs1 := abs_sub
      ((if c1 = q.2.2 then Δ (a1, b1) (q.1, q.2.1) / 3 else 0) +
       (if b1 = q.2.1 then Δ (a1, c1) (q.1, q.2.2) / 3 else 0))
      (if b1 = q.2.1 ∧ c1 = q.2.2 then (∑ b : Fin 3, Δ (a1, b) (q.1, b)) / 9 else 0)
    have habs2 := abs_add_le
      (if c1 = q.2.2 then Δ (a1, b1) (q.1, q.2.1) / 3 else 0)
      (if b1 = q.2.1 then Δ (a1, c1) (q.1, q.2.2) / 3 else 0)
    linarith
  have hsum_le : ∑ q : Idx27, |liftSym27 Δ (a1, b1, c1) q| ≤
      (∑ q : Idx27, if c1 = q.2.2 then |Δ (a1, b1) (q.1, q.2.1)| / 3 else 0) +
      (∑ q : Idx27, if b1 = q.2.1 then |Δ (a1, c1) (q.1, q.2.2)| / 3 else 0) +
      (∑ q : Idx27, if b1 = q.2.1 ∧ c1 = q.2.2 then (∑ b : Fin 3, |Δ (a1, b) (q.1, b)|) / 9 else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun q _ => htri q
  have ht1 : (∑ q : Idx27, if c1 = q.2.2 then |Δ (a1, b1) (q.1, q.2.1)| / 3 else 0) =
      (∑ v : Idx9, |Δ (a1, b1) v|) / 3 := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a2 _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b2 _ => ?_
    rw [Finset.sum_eq_single c1]
    · simp
    · intro c2 _ hc2; simp [Ne.symm hc2]
    · intro h; exact absurd (Finset.mem_univ c1) h
  have ht2 : (∑ q : Idx27, if b1 = q.2.1 then |Δ (a1, c1) (q.1, q.2.2)| / 3 else 0) =
      (∑ v : Idx9, |Δ (a1, c1) v|) / 3 := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a2 _ => ?_
    rw [Finset.sum_div, Finset.sum_eq_single b1]
    · simp
    · intro b2 _ hb2; simp [Ne.symm hb2]
    · intro h; exact absurd (Finset.mem_univ b1) h
  have ht3 : (∑ q : Idx27, if b1 = q.2.1 ∧ c1 = q.2.2 then (∑ b : Fin 3, |Δ (a1, b) (q.1, b)|) / 9 else 0) ≤
      B / 3 := by
    have heq : (∑ q : Idx27, if b1 = q.2.1 ∧ c1 = q.2.2 then (∑ b : Fin 3, |Δ (a1, b) (q.1, b)|) / 9 else 0) =
        (∑ b : Fin 3, ∑ a2 : Fin 3, |Δ (a1, b) (a2, b)|) / 9 := by
      have hcomm : (∑ b : Fin 3, ∑ a2 : Fin 3, |Δ (a1, b) (a2, b)|) =
          ∑ a2 : Fin 3, ∑ b : Fin 3, |Δ (a1, b) (a2, b)| := Finset.sum_comm
      rw [hcomm, Finset.sum_div]
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a2 _ => ?_
      rw [Finset.sum_eq_single b1]
      · rw [Finset.sum_eq_single c1]
        · simp
        · intro c2 _ hc2; simp [Ne.symm hc2]
        · intro h; exact absurd (Finset.mem_univ c1) h
      · intro b2 _ hb2; simp [Ne.symm hb2]
      · intro h; exact absurd (Finset.mem_univ b1) h
    rw [heq]
    have hsub : ∀ b : Fin 3, ∑ a2 : Fin 3, |Δ (a1, b) (a2, b)| ≤ ∑ v : Idx9, |Δ (a1, b) v| := by
      intro b
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun a2 _ => ?_
      exact Finset.single_le_sum (f := fun b2 => |Δ (a1, b) (a2, b2)|)
        (fun b2 _ => abs_nonneg _) (Finset.mem_univ b)
    have hsum3 : ∑ b : Fin 3, ∑ a2 : Fin 3, |Δ (a1, b) (a2, b)| ≤ 3 * B := by
      calc
        ∑ b : Fin 3, ∑ a2 : Fin 3, |Δ (a1, b) (a2, b)|
            ≤ ∑ b : Fin 3, B := Finset.sum_le_sum fun b _ => le_trans (hsub b) (hrow (a1, b))
        _ = 3 * B := by simp
    linarith
  have hB1 : ∑ v : Idx9, |Δ (a1, b1) v| ≤ B := hrow (a1, b1)
  have hB2 : ∑ v : Idx9, |Δ (a1, c1) v| ≤ B := hrow (a1, c1)
  linarith

/-- **Master Exact Perturbation Lemma for `27×27` Strict-PD Symmetric 2-Extensions:**
Given a real symmetric target `ρ : Matrix Idx9 Idx9 ℝ`, any real `27×27` Gram factor `R`,
`scale > 0`, `δ₀ > 0`, and `B < δ₀`, let
`trApprox u w := (∑ k : Fin 3, ∑ r : Idx27, (R r (u.1, u.2, k) * R r (w.1, w.2, k) + R r (u.1, k, u.2) * R r (w.1, k, w.2))) / (2 * scale) + (if u = w then 3 * δ₀ else 0)`.
If every row `L₁` sum of `ρ - trApprox` is `≤ B < δ₀`, then `ρ_C` is strictly PD `B`-2-extendible! -/
theorem strictPD2Ext_of_symGram_residual
    (ρ : Matrix Idx9 Idx9 ℝ) (hρ_sym : ∀ u v, ρ v u = ρ u v)
    (R : Matrix Idx27 Idx27 ℝ) {scale δ₀ B : ℝ}
    (hscale : 0 < scale) (hB_lt : B < δ₀)
    (hrow : ∀ u : Idx9, ∑ v : Idx9,
      |ρ u v -
        ((∑ k : Fin 3, ∑ r : Idx27,
            (R r (u.1, u.2, k) * R r (v.1, v.2, k) + R r (u.1, k, u.2) * R r (v.1, k, v.2))) /
            (2 * scale) + (if u = v then 3 * δ₀ else 0))| ≤ B) :
    IsStrictPD2ExtendibleB (Matrix.of fun p q => (ρ p q : ℂ)) := by
  set G1 : Mat27 := ∑ r : Idx27,
    Matrix.vecMulVec (fun p => (R r p : ℂ)) (star (fun p => (R r p : ℂ)))
  set G2 : Mat27 := ∑ r : Idx27,
    Matrix.vecMulVec (fun p => (R r (p.1, p.2.2, p.2.1) : ℂ)) (star (fun p => (R r (p.1, p.2.2, p.2.1) : ℂ)))
  set c_sc : ℝ := (2 * scale)⁻¹
  have hc_nonneg : 0 ≤ c_sc := inv_nonneg.mpr (by linarith)
  set Xapprox : Mat27 := (c_sc : ℂ) • (G1 + G2) + (δ₀ : ℂ) • (1 : Mat27)
  set trApprox : Matrix Idx9 Idx9 ℝ := Matrix.of fun u v =>
    (∑ k : Fin 3, ∑ r : Idx27,
        (R r (u.1, u.2, k) * R r (v.1, v.2, k) + R r (u.1, k, u.2) * R r (v.1, k, v.2))) /
        (2 * scale) + (if u = v then 3 * δ₀ else 0)
  set Δ : Matrix Idx9 Idx9 ℝ := Matrix.of fun u v => ρ u v - trApprox u v
  have hΔ_sym : ∀ u v, Δ v u = Δ u v := by
    intro u v
    simp only [Δ, trApprox, Matrix.of_apply, hρ_sym v u, eq_comm (a := v) (b := u)]
    congr 2
    congr 1
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => by ring
  set X : Mat27 := Xapprox + Matrix.of fun p q => (liftSym27 Δ p q : ℂ)
  refine ⟨X, ?_, ?_, ?_⟩
  · -- Strict PD with margin `δ = δ₀ - B > 0`
    refine ⟨δ₀ - B, by linarith, ?_⟩
    have hdiff : X - ((δ₀ - B : ℝ) : ℂ) • (1 : Mat27) =
        (c_sc : ℂ) • (G1 + G2) +
        ((Matrix.of fun p q => (liftSym27 Δ p q : ℂ)) + (B : ℂ) • (1 : Mat27)) := by
      dsimp only [X, Xapprox]
      ext p q
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [hdiff]
    have hG_psd : ((c_sc : ℂ) • (G1 + G2)).PosSemidef := by
      have h1 : G1.PosSemidef :=
        Matrix.posSemidef_sum Finset.univ fun r _ => Matrix.posSemidef_vecMulVec_self_star _
      have h2 : G2.PosSemidef :=
        Matrix.posSemidef_sum Finset.univ fun r _ => Matrix.posSemidef_vecMulVec_self_star _
      exact (h1.add h2).smul (Complex.zero_le_real.mpr hc_nonneg)
    have hL_psd : ((Matrix.of fun p q => (liftSym27 Δ p q : ℂ)) + (B : ℂ) • (1 : Mat27)).PosSemidef :=
      ger_psd_of_row_l1 (liftSym27 Δ) (liftSym27_symm Δ hΔ_sym) (liftSym27_row_l1_le Δ hrow)
    exact hG_psd.add hL_psd
  · -- Swap symmetry
    dsimp only [X]
    rw [swapBB'_add, liftSym27_swapBB']
    congr 1
    dsimp only [Xapprox]
    rw [swapBB'_add, swapBB'_smul, swapBB'_smul, swapBB'_one]
    congr 2
    ext ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
    simp only [swapBB', Matrix.of_apply, Matrix.add_apply, G1, G2, Matrix.sum_apply,
      Matrix.vecMulVec_apply, Pi.star_apply]
    ring
  · -- Exact marginal `trB' X = ρ`
    dsimp only [X]
    rw [trB'_add, liftSym27_trB']
    have htrA : trB' Xapprox = Matrix.of fun u v => (trApprox u v : ℂ) := by
      dsimp only [Xapprox]
      rw [trB'_add, trB'_smul, trB'_smul, trB'_one]
      ext u v
      simp only [trB', trApprox, G1, G2, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.one_apply, Pi.star_apply, smul_eq_mul,
        Complex.star_def, Complex.conj_ofReal]
      have h1 :
          (c_sc : ℂ) * ∑ k : Fin 3,
            ((∑ r : Idx27, (R r (u.1, u.2, k) : ℂ) * (R r (v.1, v.2, k) : ℂ)) +
             (∑ r : Idx27, (R r (u.1, k, u.2) : ℂ) * (R r (v.1, k, v.2) : ℂ))) =
          (((∑ k : Fin 3, ∑ r : Idx27,
              (R r (u.1, u.2, k) * R r (v.1, v.2, k) + R r (u.1, k, u.2) * R r (v.1, k, v.2))) /
              (2 * scale) : ℝ) : ℂ) := by
        simp only [← Finset.sum_add_distrib, c_sc]
        push_cast
        rw [div_eq_inv_mul]
      rw [h1]
      by_cases huv : u = v
      · simp [huv]; ring
      · simp [huv]
    rw [htrA]
    ext u v
    simp only [Matrix.add_apply, Matrix.of_apply, Δ]
    push_cast; ring

end
end Extendibility
