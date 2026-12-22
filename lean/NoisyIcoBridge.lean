import LHSBounds
import Extendibility
import ConcreteSteeringAndFaces
import ConcreteExtendibility
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Exact Rational Arithmetic Bridge & Unconditional Crown-Jewel Theorem (Theorem 5)

Author: Samuil Petkov.

We formalize in Lean 4.31.0:
1. Exact rational constants and ordering inequalities for `S_ico`:
   - `Λ_min = 3198151598 / 357357637`, `8 < Λ_min < 9`, exact integer ceiling `9`;
   - Exact noise-window lower bound `ε₀ = 1 / 100000` strictly below both the integer-penalty
     upper threshold `87736283 / 10^12` (`Λ = 9`) and the optimal-penalty upper threshold
     `88231883 / 10^12` (`Λ = Λ_min`);
   - Exact boundary separation at `ε = 8823 / 10^8` (`W_{Λ=9} < 0 < W_{Λ_min}`).
2. Exact mod-1009 non-zero determinant witness check (`786 % 1009 ≠ 0`, `602 % 1009 ≠ 0`,
   strengthened to actual `7×7` matrix determinants in `ConcreteExtendibility`).
3. `noisy_ico_window_theorem`: General conditional closure theorem for any two-qutrit PPT state.
4. `sico_noisy_window_unconditional`: **Unconditional** instantiation on the concrete state
   `ConcreteSteeringAndFaces.rhoIcoC` (`S_ico`) discharging every hypothesis directly inside the
   Lean 4.31.0 kernel (zero external certificates, pure kernel reduction).
-/

open scoped Matrix MatrixOrder ComplexOrder

namespace NoisyIcoBridge

noncomputable section

/-- Exact optimal 6-ray steering penalty for `S_ico` (identical in both `A → B` and `B → A`). -/
def lamMinIco : ℚ := 3198151598 / 357357637

/-- Exact certified bilateral 2-extendibility noise floor `ε₀ = 1 / 100000`. -/
def eps0Ico : ℚ := 1 / 100000

/-- Exact rational separating-witness noise point `ε = 7 / 10^10` where `ρ_ε` is not 2-extendible. -/
def epsNonExtIco : ℚ := 7 / 10000000000

theorem lamMinIco_bounds : (8 : ℚ) < lamMinIco ∧ lamMinIco < 9 := by
  unfold lamMinIco
  norm_num

theorem lamMinIco_decimal_bounds :
    (8949442426 : ℚ) / 1000000000 < lamMinIco ∧ lamMinIco < (8949442427 : ℚ) / 1000000000 := by
  unfold lamMinIco
  norm_num

/-- Exact mod-1009 determinant witness non-vanishing (`786` for B-ext, `602` for A-ext). -/
theorem mod1009_witnesses_nonzero : 786 % 1009 ≠ 0 ∧ 602 % 1009 ≠ 0 := by
  norm_num

/-- Exact rational boundary separation at `ε = 8823 / 10^8` for `B → A` steering of `S_ico`. -/
theorem boundary_8823_separation {W_BA : ℝ}
    (hlo : (526463892481 : ℝ) / 1000000000000000 < W_BA)
    (hhi : W_BA < (526463892482 : ℝ) / 1000000000000000) :
    let ε : ℝ := 8823 / 100000000
    (1 - ε) * W_BA - (2 / 3) * (9 : ℝ) * ε < 0 ∧
    0 < (1 - ε) * W_BA - (2 / 3) * (lamMinIco : ℝ) * ε := by
  dsimp only [lamMinIco]
  push_cast
  constructor <;> linarith

/-- **Exact Window Width Bounds:** For `W_BA` in the verified rational enclosure of `S_ico`,
`ε₀ = 10⁻⁵` lies strictly inside both the optimal-penalty window `[10⁻⁵, 8.8231883 × 10⁻⁵)`
and the integer-penalty window `[10⁻⁵, 8.7736283 × 10⁻⁵)`. -/
theorem window_interval_bounds {W_BA : ℝ}
    (hlo : (526463892481 : ℝ) / 1000000000000000 < W_BA)
    (hhi : W_BA < (526463892482 : ℝ) / 1000000000000000) :
    let epsMaxOpt : ℝ := W_BA / (W_BA + (2 / 3) * (lamMinIco : ℝ))
    let epsMaxInt : ℝ := W_BA / (W_BA + (2 / 3) * (9 : ℝ))
    (eps0Ico : ℝ) < (87736283 : ℝ) / 1000000000000 ∧
    (87736283 : ℝ) / 1000000000000 < epsMaxInt ∧
    epsMaxInt < (88231883 : ℝ) / 1000000000000 ∧
    (88231883 : ℝ) / 1000000000000 < epsMaxOpt := by
  dsimp only [eps0Ico, lamMinIco]
  push_cast
  have hWpos : 0 < W_BA := by linarith
  have hdenInt : 0 < W_BA + 2 / 3 * (9 : ℝ) := by linarith
  have hdenOpt : 0 < W_BA + 2 / 3 * ((3198151598 : ℝ) / 357357637) := by linarith
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hdenInt]; linarith
  · rw [div_lt_iff₀ hdenInt]; linarith
  · rw [lt_div_iff₀ hdenOpt]; linarith

/-- **Theorem 5 — General Conditional Closure Theorem:**
Given any two-qutrit PPT state `ρ` (`ρ ≥ 0`, `ρ^{T_B} ≥ 0`), noise floor `0 < ε₀ < 1`,
bilateral strictly PD 2-extensions of `ρ_{ε₀}`, and positive 6-ray steering witness values
`W_AB > 0`, `W_BA > 0` at valid penalty `Λ > 0`: for every `ε` satisfying
`ε₀ ≤ ε < min(ε_max(W_AB, Λ), ε_max(W_BA, Λ))`, the noisy state `ρ_ε = (1 - ε) ρ + ε (I_9 / 9)`
is simultaneously full-rank strictly interior PPT, strictly interior bilaterally 2-extendible,
and strictly violating the 6-ray steering inequality in both directions. -/
theorem noisy_ico_window_theorem
    (ρ : Extendibility.Mat9) (hρ : ρ.PosSemidef) (hpt : (Extendibility.ptB ρ).PosSemidef)
    {ε₀ W_AB W_BA Λ ε : ℝ}
    (hε₀_pos : 0 < ε₀) (hε₀_lt : ε₀ < 1)
    (hW_AB : 0 < W_AB) (hW_BA : 0 < W_BA) (hΛ : 0 < Λ)
    (h2ext0 : Extendibility.IsBilaterallyStrictPD2Extendible (Extendibility.whiteNoise9 ρ ε₀))
    (hε_lo : ε₀ ≤ ε)
    (hε_hi_AB : ε < W_AB / (W_AB + (2 / 3) * Λ))
    (hε_hi_BA : ε < W_BA / (W_BA + (2 / 3) * Λ)) :
    (Extendibility.whiteNoise9 ρ ε - ((ε / 9 : ℝ) : ℂ) • (1 : Extendibility.Mat9)).PosSemidef ∧
    (Extendibility.ptB (Extendibility.whiteNoise9 ρ ε) - ((ε / 9 : ℝ) : ℂ) • (1 : Extendibility.Mat9)).PosSemidef ∧
    Extendibility.IsBilaterallyStrictPD2Extendible (Extendibility.whiteNoise9 ρ ε) ∧
    0 < (1 - ε) * W_AB - (2 / 3) * Λ * ε ∧
    0 < (1 - ε) * W_BA - (2 / 3) * Λ * ε := by
  have hε_pos : 0 < ε := lt_of_lt_of_le hε₀_pos hε_lo
  have hε_lt1 : ε < 1 := by
    have hlt : W_AB / (W_AB + (2 / 3) * Λ) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    linarith
  have hppt := Extendibility.strict_interior_ppt ρ hρ hpt hε_pos hε_lt1.le
  have h2ext := Extendibility.bilateral_strict_2ext_convex_persistence ρ hε₀_lt hε_lo hε_lt1.le h2ext0
  have hAB := (LHSBounds.white_noise_steering_pos_iff hW_AB hΛ).mpr hε_hi_AB
  have hBA := (LHSBounds.white_noise_steering_pos_iff hW_BA hΛ).mpr hε_hi_BA
  exact ⟨hppt.1, hppt.2, h2ext, hAB, hBA⟩

/-- **Theorem 5 — Unconditional Concrete Instantiation on `S_ico` inside Lean 4.31.0:**
For every white-noise fraction `ε` with `1/100000 ≤ ε < 88231883 / 10^12`, the explicit concrete
two-qutrit state `ρ_ε = whiteNoise9 rhoIcoC ε` is unconditionally:
1. Full-rank strictly interior PPT (`ρ_ε ≥ (ε/9) I_9` and `ρ_ε^{T_B} ≥ (ε/9) I_9`),
2. Strictly interior bilaterally 2-extendible (hence unsteerable for any `≤ 2` untrusted settings
   on either respective side by `Extendibility.two_ext_B_implies_two_setting_BA_lhs`), and
3. Strictly violating the certified 6-ray linear steering inequality in BOTH `A → B` and `B → A`
   directions at `Λ_min = 3198151598/357357637` (with all 64 subset Schur bounds certified in
   `ConcreteSteeringAndFaces.sico_schur_all_subsets_AB/BA`). -/
theorem sico_noisy_window_unconditional {ε : ℝ}
    (hε_lo : (1 / 100000 : ℝ) ≤ ε)
    (hε_hi : ε < (88231883 : ℝ) / 1000000000000) :
    (Extendibility.whiteNoise9 ConcreteSteeringAndFaces.rhoIcoC ε -
      ((ε / 9 : ℝ) : ℂ) • (1 : Extendibility.Mat9)).PosSemidef ∧
    (Extendibility.ptB (Extendibility.whiteNoise9 ConcreteSteeringAndFaces.rhoIcoC ε) -
      ((ε / 9 : ℝ) : ℂ) • (1 : Extendibility.Mat9)).PosSemidef ∧
    Extendibility.IsBilaterallyStrictPD2Extendible
      (Extendibility.whiteNoise9 ConcreteSteeringAndFaces.rhoIcoC ε) ∧
    0 < (1 - ε) * (ConcreteSteeringAndFaces.wIcoAB_Q : ℝ) - (2 / 3) * (lamMinIco : ℝ) * ε ∧
    0 < (1 - ε) * (ConcreteSteeringAndFaces.wIcoBA_Q : ℝ) - (2 / 3) * (lamMinIco : ℝ) * ε := by
  rcases ConcreteSteeringAndFaces.rhoIcoC_state_props with ⟨_, hpt_eq, hpsd⟩
  have hpt_psd : (Extendibility.ptB ConcreteSteeringAndFaces.rhoIcoC).PosSemidef := by
    rw [hpt_eq]; exact hpsd
  rcases ConcreteSteeringAndFaces.sico_witness_enclosures_q with ⟨_, _, hAB_lo_q, _, hBA_lo_q, hBA_hi_q⟩
  have hAB_lo : (694698014155 : ℝ) / 1000000000000000 < (ConcreteSteeringAndFaces.wIcoAB_Q : ℝ) := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr hAB_lo_q
  have hBA_lo : (526463892481 : ℝ) / 1000000000000000 < (ConcreteSteeringAndFaces.wIcoBA_Q : ℝ) := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr hBA_lo_q
  have hBA_hi : (ConcreteSteeringAndFaces.wIcoBA_Q : ℝ) < (526463892482 : ℝ) / 1000000000000000 := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr hBA_hi_q
  have hW_AB : 0 < (ConcreteSteeringAndFaces.wIcoAB_Q : ℝ) := by linarith
  have hW_BA : 0 < (ConcreteSteeringAndFaces.wIcoBA_Q : ℝ) := by linarith
  have hΛ : 0 < (lamMinIco : ℝ) := by
    dsimp [lamMinIco]; norm_num
  have hwin := window_interval_bounds hBA_lo hBA_hi
  have hε_hi_BA : ε < (ConcreteSteeringAndFaces.wIcoBA_Q : ℝ) /
      ((ConcreteSteeringAndFaces.wIcoBA_Q : ℝ) + (2 / 3) * (lamMinIco : ℝ)) :=
    lt_trans hε_hi hwin.2.2.2
  have hε_hi_AB : ε < (ConcreteSteeringAndFaces.wIcoAB_Q : ℝ) /
      ((ConcreteSteeringAndFaces.wIcoAB_Q : ℝ) + (2 / 3) * (lamMinIco : ℝ)) := by
    have hdenAB : 0 < (ConcreteSteeringAndFaces.wIcoAB_Q : ℝ) + (2 / 3) * (lamMinIco : ℝ) := by linarith
    have hlt : (88231883 : ℝ) / 1000000000000 < (ConcreteSteeringAndFaces.wIcoAB_Q : ℝ) /
        ((ConcreteSteeringAndFaces.wIcoAB_Q : ℝ) + (2 / 3) * (lamMinIco : ℝ)) := by
      rw [lt_div_iff₀ hdenAB]
      dsimp [lamMinIco]; push_cast; linarith
    exact lt_trans hε_hi hlt
  exact noisy_ico_window_theorem ConcreteSteeringAndFaces.rhoIcoC hpsd hpt_psd
    (by norm_num) (by norm_num) hW_AB hW_BA hΛ
    ConcreteExtendibility.sico_eps0_bilateral_strictPD_2ext
    hε_lo hε_hi_AB hε_hi_BA

end
end NoisyIcoBridge
