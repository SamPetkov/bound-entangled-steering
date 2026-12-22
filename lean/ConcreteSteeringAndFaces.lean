import LHSBounds
import Extendibility
import LinearShrinking
import UPBFamily
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exact Concrete Matrix Certificates in Lean 4.31.0:
# State Validity, Rank-1 Real Obstructions, Complex Rank-1 & Real Rank-2 Face Loopholes,
# and Bidirectional 1-Copy Steering of `S_ico` (Theorems 3, 6(a), and 7)

Author: Samuil Petkov.

Every concrete exact rational matrix check below is verified directly inside the Lean 4.31.0
kernel (pure integer kernel reduction + `norm_num`, zero floating point, standard axioms only):
1. Exact construction of `S_ico` (`rhoIcoQ` / `rhoIcoC`) from `UPB_14_11` (`rhoUPB (14/11)`)
   via `G_120 = (R_120⁻¹)ᵀ`, plus trace-1, PSD, and PT-invariance (`ptB rhoIcoC = rhoIcoC`).
2. Theorem 6(a) exact rational rank-1 real linear-shrinking obstruction determinants on
   `Tiles_UPB` (`-1/320`), `UPB_14_11` (`290521/63728729`), and `S_ico`
   (`1906109598128602439938590057704829262905600 / 274387136662529469346181743349490629018799053`).
3. Theorem 7 exact simultaneous complex rank-1 (`4/4` projectors) and real rank-2 (`F_±`)
   face loopholes at `η* = 48829/51529` on all three states `Tiles_UPB`, `UPB_14_11`, and `S_ico`
   (kernel equation `L_χ(M) v₀ = 0`, `L_χ(M) ≥ 0`, and `ρ_B - L_χ(M) ≥ 0`).
4. Theorem 3 exact bidirectional 1-copy steering of `S_ico`: all 6 kernel product ray equations,
   all `2 × 20` general-position determinants, exact witness violations `W_AB > 0` and `W_BA > 0`,
   and all `2 × 42` Schur-complement subset inequalities at `Λ_min = 3198151598/357357637`,
   proving unconditionally that `rhoIcoC` and its white-noise states `ρ_ε` (`ε < ε_max`)
   possess no measure-theoretic 1-copy LHS model in either direction and are entangled.
-/

open scoped BigOperators Matrix MatrixOrder ComplexOrder
open Finset Extendibility LinearShrinking LHSBounds

namespace ConcreteSteeringAndFaces

/-! ### Exact Computable Rational & Integer Data for `S_ico`, `UPB_14_11`, and `Tiles_UPB` -/

def idx9ToNat (p : Idx9) : Nat := p.1.val * 3 + p.2.val

def R120Q : Fin 3 → Fin 3 → ℚ
  | 0, 0 => 120 | 0, 1 => -54  | 0, 2 => 26
  | 1, 0 => 0   | 1, 1 => -107 | 1, 2 => -42
  | 2, 0 => 0   | 2, 1 => 0    | 2, 2 => 130

def G120Q : Fin 3 → Fin 3 → ℚ
  | 0, 0 => 1 / 120        | 0, 1 => 0           | 0, 2 => 0
  | 1, 0 => -9 / 2140      | 1, 1 => -1 / 107    | 1, 2 => 0
  | 2, 0 => -101 / 33384   | 2, 1 => -21 / 6955  | 2, 2 => 1 / 130

private def G120Z : Fin 3 → Fin 3 → ℤ
  | 0, 0 => 1391 | 0, 1 => 0 | 0, 2 => 0
  | 1, 0 => -702 | 1, 1 => -1560 | 1, 2 => 0
  | 2, 0 => -505 | 2, 1 => -504 | 2, 2 => 1284

private lemma G120Q_eq_z (i j : Fin 3) : G120Q i j = (G120Z i j : ℚ) / 166920 := by
  fin_cases i <;> fin_cases j <;> (simp [G120Q, G120Z]; try norm_num)

theorem G120_inv_R120 :
    ∀ i j : Fin 3, (∑ k : Fin 3, G120Q k i * R120Q k j) = if i = j then 1 else 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> (simp [G120Q, R120Q, Fin.sum_univ_three]; try norm_num)

def rhoIcoDenZ : ℤ := 365995556513069828

def rhoIcoTableZ : Array (Array ℤ) :=
#[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 61263106198403200, -16830523680880, 0, -9710021218934400, 29076538546779360, 0, 29042877499417600, 9385117958718320],
  #[0, -16830523680880, 60687498749917429, 0, 29076538546779360, 9214179909388662, 0, 9385117958718320, -28856864816537507],
  #[0, 0, 0, 61234018745354000, 24657802092924000, -18016692713110000, -7417056732540, 17954204518930680, 24614836011014340],
  #[0, -9710021218934400, 29076538546779360, 24657802092924000, 30707757559252800, -166091589037920, 17954204518930680, -220051884539760, -140518884553320],
  #[0, 29076538546779360, 9214179909388662, -18016692713110000, -166091589037920, 30479905527099236, 24614836011014340, -140518884553320, 34609156716714],
  #[0, 0, 0, -7417056732540, 17954204518930680, 24614836011014340, 60716322866853225, -24842502753551730, 17776663133119281],
  #[0, 29042877499417600, 9385117958718320, 17954204518930680, -220051884539760, -140518884553320, -24842502753551730, 30649133785082020, -73629349946482],
  #[0, 9385117958718320, -28856864816537507, 24614836011014340, -140518884553320, 34609156716714, 17776663133119281, -73629349946482, 30257813081107918]
]

def rhoIcoZ (p q : Idx9) : ℤ :=
  (rhoIcoTableZ.getD (idx9ToNat p) #[]).getD (idx9ToNat q) 0

def rhoIcoQ (p q : Idx9) : ℚ := (rhoIcoZ p q : ℚ) / (rhoIcoDenZ : ℚ)

def trRawIcoQ : ℚ := (91498889128267457 / 21377826561008766569760000 : ℚ)

def u14Q : Fin 5 → Fin 3 → ℚ
  | 0, 0 => 1       | 0, 1 => 0       | 0, 2 => 0
  | 1, 0 => 0       | 1, 1 => -1      | 1, 2 => 14 / 11
  | 2, 0 => 14 / 11 | 2, 1 => 14 / 11 | 2, 2 => 1
  | 3, 0 => -1      | 3, 1 => 0       | 3, 2 => 14 / 11
  | 4, 0 => 0       | 4, 1 => 1       | 4, 2 => 0

def v14Q : Fin 5 → Fin 3 → ℚ
  | 0 => u14Q 0
  | 1 => u14Q 3
  | 2 => u14Q 1
  | 3 => u14Q 4
  | 4 => u14Q 2

def qNormSq3 (u : Fin 3 → ℚ) : ℚ := u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2

def rhoUPB14Q (p q : Idx9) : ℚ :=
  ((if p = q then (1 : ℚ) else 0) -
    ∑ j : Fin 5,
      (u14Q j p.1 * v14Q j p.2 * (u14Q j q.1 * v14Q j q.2)) /
        (qNormSq3 (u14Q j) * qNormSq3 (v14Q j))) / 4

private def rhoUPB14TableZ : Array (Array ℤ) :=
#[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 24355744, 9568328, 0, -7517972, 9568328, 0, 19136656, 7517972],
  #[0, 9568328, 39372985, 0, 9568328, -12177872, 0, 7517972, -9568328],
  #[0, 0, 0, 24344180, -19695844, -5916064, 9559242, 0, -12166308],
  #[0, -7517972, 9568328, -19695844, 24337041, -5906978, 0, -5906978, 7517972],
  #[0, 9568328, -12177872, -5916064, -5906978, 15047508, -12166308, 7517972, 5916064],
  #[0, 0, 0, 9559242, 0, -12166308, 39384549, 0, 15484392],
  #[0, 19136656, 7517972, 0, -5906978, 7517972, 0, 15035944, 5906978],
  #[0, 7517972, -9568328, -12166308, 7517972, 5916064, 15484392, 5906978, 24325477]
]

private def rhoUPB14Z (p q : Idx9) : ℤ :=
  (rhoUPB14TableZ.getD (idx9ToNat p) #[]).getD (idx9ToNat q) 0

private def u14Z : Fin 5 → Fin 3 → ℤ
  | 0, 0 => 11  | 0, 1 => 0   | 0, 2 => 0
  | 1, 0 => 0   | 1, 1 => -11 | 1, 2 => 14
  | 2, 0 => 14  | 2, 1 => 14  | 2, 2 => 11
  | 3, 0 => -11 | 3, 1 => 0   | 3, 2 => 14
  | 4, 0 => 0   | 4, 1 => 11  | 4, 2 => 0

private def v14Z : Fin 5 → Fin 3 → ℤ
  | 0 => u14Z 0
  | 1 => u14Z 3
  | 2 => u14Z 1
  | 3 => u14Z 4
  | 4 => u14Z 2

private lemma rhoUPB14FormulaZ_eq_table : ∀ p q : Idx9,
    51550857 * (if p = q then (14641 : ℤ) else 0) -
      (51550857 * (u14Z 0 p.1 * v14Z 0 p.2 * (u14Z 0 q.1 * v14Z 0 q.2)) +
       7510833 * (u14Z 1 p.1 * v14Z 1 p.2 * (u14Z 1 q.1 * v14Z 1 q.2)) +
       4641197 * (u14Z 2 p.1 * v14Z 2 p.2 * (u14Z 2 q.1 * v14Z 2 q.2)) +
       19677141 * (u14Z 3 p.1 * v14Z 3 p.2 * (u14Z 3 q.1 * v14Z 3 q.2)) +
       12159169 * (u14Z 4 p.1 * v14Z 4 p.2 * (u14Z 4 q.1 * v14Z 4 q.2))) =
    14641 * rhoUPB14Z p q := by
  decide

private lemma rhoUPB14Q_eq_z (p q : Idx9) :
    rhoUPB14Q p q = (rhoUPB14Z p q : ℚ) / 206203428 := by
  have hu : ∀ j : Fin 5, ∀ i : Fin 3, u14Q j i = (u14Z j i : ℚ) / 11 := by
    intro j i; fin_cases j <;> fin_cases i <;> simp [u14Q, u14Z]
  have hv : ∀ j : Fin 5, ∀ i : Fin 3, v14Q j i = (v14Z j i : ℚ) / 11 := by
    intro j i; fin_cases j <;> simp [v14Q, v14Z, hu]
  have h0 : qNormSq3 (u14Q 0) * qNormSq3 (v14Q 0) = 1 := by simp [qNormSq3, u14Q, v14Q]
  have h1 : qNormSq3 (u14Q 1) * qNormSq3 (v14Q 1) = (317 / 121 : ℚ) ^ 2 := by
    simp [qNormSq3, u14Q, v14Q]; norm_num
  have h2 : qNormSq3 (u14Q 2) * qNormSq3 (v14Q 2) = (513 / 121 : ℚ) * (317 / 121 : ℚ) := by
    simp [qNormSq3, u14Q, v14Q]; norm_num
  have h3 : qNormSq3 (u14Q 3) * qNormSq3 (v14Q 3) = (317 / 121 : ℚ) := by
    simp [qNormSq3, u14Q, v14Q]; norm_num
  have h4 : qNormSq3 (u14Q 4) * qNormSq3 (v14Q 4) = (513 / 121 : ℚ) := by
    simp [qNormSq3, u14Q, v14Q]; norm_num
  have hz : (51550857 * (if p = q then (14641 : ℚ) else 0) -
      (51550857 * ((u14Z 0 p.1 : ℚ) * (v14Z 0 p.2 : ℚ) * ((u14Z 0 q.1 : ℚ) * (v14Z 0 q.2 : ℚ))) +
       7510833 * ((u14Z 1 p.1 : ℚ) * (v14Z 1 p.2 : ℚ) * ((u14Z 1 q.1 : ℚ) * (v14Z 1 q.2 : ℚ))) +
       4641197 * ((u14Z 2 p.1 : ℚ) * (v14Z 2 p.2 : ℚ) * ((u14Z 2 q.1 : ℚ) * (v14Z 2 q.2 : ℚ))) +
       19677141 * ((u14Z 3 p.1 : ℚ) * (v14Z 3 p.2 : ℚ) * ((u14Z 3 q.1 : ℚ) * (v14Z 3 q.2 : ℚ))) +
       12159169 * ((u14Z 4 p.1 : ℚ) * (v14Z 4 p.2 : ℚ) * ((u14Z 4 q.1 : ℚ) * (v14Z 4 q.2 : ℚ))))) =
      14641 * (rhoUPB14Z p q : ℚ) := by
    have h := congr_arg (fun x : ℤ => (x : ℚ)) (rhoUPB14FormulaZ_eq_table p q)
    by_cases hpq : p = q <;> (simp only [hpq, ↓reduceIte] at h ⊢; push_cast at h ⊢; linarith)
  simp only [rhoUPB14Q, Fin.sum_univ_five, h0, h1, h2, h3, h4, hu, hv]
  by_cases hpq : p = q
  · simp only [hpq, ↓reduceIte] at hz ⊢
    have hrew :
        (1 -
          ((u14Z 0 q.1 : ℚ) / 11 * ((v14Z 0 q.2 : ℚ) / 11) * ((u14Z 0 q.1 : ℚ) / 11 * ((v14Z 0 q.2 : ℚ) / 11)) / 1 +
           (u14Z 1 q.1 : ℚ) / 11 * ((v14Z 1 q.2 : ℚ) / 11) * ((u14Z 1 q.1 : ℚ) / 11 * ((v14Z 1 q.2 : ℚ) / 11)) / (317 / 121) ^ 2 +
           (u14Z 2 q.1 : ℚ) / 11 * ((v14Z 2 q.2 : ℚ) / 11) * ((u14Z 2 q.1 : ℚ) / 11 * ((v14Z 2 q.2 : ℚ) / 11)) / (513 / 121 * (317 / 121)) +
           (u14Z 3 q.1 : ℚ) / 11 * ((v14Z 3 q.2 : ℚ) / 11) * ((u14Z 3 q.1 : ℚ) / 11 * ((v14Z 3 q.2 : ℚ) / 11)) / (317 / 121) +
           (u14Z 4 q.1 : ℚ) / 11 * ((v14Z 4 q.2 : ℚ) / 11) * ((u14Z 4 q.1 : ℚ) / 11 * ((v14Z 4 q.2 : ℚ) / 11)) / (513 / 121))) / 4 =
        (51550857 * 14641 -
          (51550857 * ((u14Z 0 q.1 : ℚ) * (v14Z 0 q.2 : ℚ) * ((u14Z 0 q.1 : ℚ) * (v14Z 0 q.2 : ℚ))) +
           7510833 * ((u14Z 1 q.1 : ℚ) * (v14Z 1 q.2 : ℚ) * ((u14Z 1 q.1 : ℚ) * (v14Z 1 q.2 : ℚ))) +
           4641197 * ((u14Z 2 q.1 : ℚ) * (v14Z 2 q.2 : ℚ) * ((u14Z 2 q.1 : ℚ) * (v14Z 2 q.2 : ℚ))) +
           19677141 * ((u14Z 3 q.1 : ℚ) * (v14Z 3 q.2 : ℚ) * ((u14Z 3 q.1 : ℚ) * (v14Z 3 q.2 : ℚ))) +
           12159169 * ((u14Z 4 q.1 : ℚ) * (v14Z 4 q.2 : ℚ) * ((u14Z 4 q.1 : ℚ) * (v14Z 4 q.2 : ℚ))))) / (14641 * 206203428) := by ring
    rw [hrew, hz]; ring
  · simp only [hpq, ↓reduceIte] at hz ⊢
    have hrew :
        (0 -
          ((u14Z 0 p.1 : ℚ) / 11 * ((v14Z 0 p.2 : ℚ) / 11) * ((u14Z 0 q.1 : ℚ) / 11 * ((v14Z 0 q.2 : ℚ) / 11)) / 1 +
           (u14Z 1 p.1 : ℚ) / 11 * ((v14Z 1 p.2 : ℚ) / 11) * ((u14Z 1 q.1 : ℚ) / 11 * ((v14Z 1 q.2 : ℚ) / 11)) / (317 / 121) ^ 2 +
           (u14Z 2 p.1 : ℚ) / 11 * ((v14Z 2 p.2 : ℚ) / 11) * ((u14Z 2 q.1 : ℚ) / 11 * ((v14Z 2 q.2 : ℚ) / 11)) / (513 / 121 * (317 / 121)) +
           (u14Z 3 p.1 : ℚ) / 11 * ((v14Z 3 p.2 : ℚ) / 11) * ((u14Z 3 q.1 : ℚ) / 11 * ((v14Z 3 q.2 : ℚ) / 11)) / (317 / 121) +
           (u14Z 4 p.1 : ℚ) / 11 * ((v14Z 4 p.2 : ℚ) / 11) * ((u14Z 4 q.1 : ℚ) / 11 * ((v14Z 4 q.2 : ℚ) / 11)) / (513 / 121))) / 4 =
        (51550857 * 0 -
          (51550857 * ((u14Z 0 p.1 : ℚ) * (v14Z 0 p.2 : ℚ) * ((u14Z 0 q.1 : ℚ) * (v14Z 0 q.2 : ℚ))) +
           7510833 * ((u14Z 1 p.1 : ℚ) * (v14Z 1 p.2 : ℚ) * ((u14Z 1 q.1 : ℚ) * (v14Z 1 q.2 : ℚ))) +
           4641197 * ((u14Z 2 p.1 : ℚ) * (v14Z 2 p.2 : ℚ) * ((u14Z 2 q.1 : ℚ) * (v14Z 2 q.2 : ℚ))) +
           19677141 * ((u14Z 3 p.1 : ℚ) * (v14Z 3 p.2 : ℚ) * ((u14Z 3 q.1 : ℚ) * (v14Z 3 q.2 : ℚ))) +
           12159169 * ((u14Z 4 p.1 : ℚ) * (v14Z 4 p.2 : ℚ) * ((u14Z 4 q.1 : ℚ) * (v14Z 4 q.2 : ℚ))))) / (14641 * 206203428) := by ring
    rw [hrew, hz]; ring

private def filterRawIcoQ (p q : Idx9) : ℚ :=
  ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
    (G120Q p.1 a1 * G120Q p.2 b1) * rhoUPB14Q (a1, b1) (a2, b2) * (G120Q q.1 a2 * G120Q q.2 b2)

private def filterRawIcoZ (p q : Idx9) : ℤ :=
  ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
    (G120Z p.1 a1 * G120Z p.2 b1) * rhoUPB14Z (a1, b1) (a2, b2) * (G120Z q.1 a2 * G120Z q.2 b2)

private theorem rhoIcoZ_eq_filtered_z :
    ∀ p q : Idx9, rhoIcoZ p q * 685143681792466718016 = filterRawIcoZ p q * rhoIcoDenZ := by
  decide

private theorem rhoIcoZ_trace_z : (∑ p : Idx9, rhoIcoZ p p) = rhoIcoDenZ := by decide
private theorem rhoIcoZ_symm_z : ∀ p q : Idx9, rhoIcoZ q p = rhoIcoZ p q := by decide
private theorem rhoIcoZ_ptB_z : ∀ a1 b1 a2 b2 : Fin 3, rhoIcoZ (a1, b2) (a2, b1) = rhoIcoZ (a1, b1) (a2, b2) := by decide
private theorem rhoIcoZ_ptA_z : ∀ a1 b1 a2 b2 : Fin 3, rhoIcoZ (a2, b1) (a1, b2) = rhoIcoZ (a1, b1) (a2, b2) := by decide
private theorem rhoUPB14Z_ptA_z : ∀ a1 b1 a2 b2 : Fin 3, rhoUPB14Z (a2, b1) (a1, b2) = rhoUPB14Z (a1, b1) (a2, b2) := by decide
private theorem rhoTiles72_ptA_z : ∀ a1 b1 a2 b2 : Fin 3, UPBFamily.rhoTiles72 (a2, b1) (a1, b2) = UPBFamily.rhoTiles72 (a1, b1) (a2, b2) := by decide

theorem rhoIcoQ_eq_filtered :
    ∀ p q : Idx9, rhoIcoQ p q = filterRawIcoQ p q / trRawIcoQ := by
  intro p q
  have hraw : filterRawIcoQ p q = (filterRawIcoZ p q : ℚ) / ((166920 : ℚ) ^ 4 * 206203428) := by
    simp only [filterRawIcoQ, filterRawIcoZ, G120Q_eq_z, rhoUPB14Q_eq_z, Int.cast_sum, Int.cast_mul]
    simp_rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ =>
      Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b2 _ => by ring
  have hz : (rhoIcoZ p q : ℚ) * (685143681792466718016 : ℚ) = (filterRawIcoZ p q : ℚ) * (rhoIcoDenZ : ℚ) := by
    exact_mod_cast rhoIcoZ_eq_filtered_z p q
  rw [rhoIcoQ, hraw]
  have htr : trRawIcoQ = (685143681792466718016 : ℚ) / ((166920 : ℚ) ^ 4 * 206203428) := by
    dsimp [trRawIcoQ]; norm_num
  rw [htr]
  have hden : (rhoIcoDenZ : ℚ) ≠ 0 := by dsimp [rhoIcoDenZ]; norm_num
  have htz : (685143681792466718016 : ℚ) ≠ 0 := by norm_num
  have hbig : ((166920 : ℚ) ^ 4 * 206203428) ≠ 0 := by norm_num
  field_simp [hden, htz, hbig]
  linarith

theorem rhoIcoQ_trace : (∑ p : Idx9, rhoIcoQ p p) = 1 := by
  simp only [rhoIcoQ, ← Finset.sum_div]
  have hz : (∑ p : Idx9, (rhoIcoZ p p : ℚ)) = (rhoIcoDenZ : ℚ) := by
    exact_mod_cast rhoIcoZ_trace_z
  rw [hz]
  have hden : (rhoIcoDenZ : ℚ) ≠ 0 := by dsimp [rhoIcoDenZ]; norm_num
  exact div_self hden

theorem rhoIcoQ_symm : ∀ p q : Idx9, rhoIcoQ q p = rhoIcoQ p q := by
  intro p q; simp only [rhoIcoQ, rhoIcoZ_symm_z]

theorem rhoIcoQ_ptB : ∀ a1 b1 a2 b2 : Fin 3,
    rhoIcoQ (a1, b2) (a2, b1) = rhoIcoQ (a1, b1) (a2, b2) := by
  intro a1 b1 a2 b2; simp only [rhoIcoQ, rhoIcoZ_ptB_z]

theorem rhoIcoQ_ptA : ∀ a1 b1 a2 b2 : Fin 3,
    rhoIcoQ (a2, b1) (a1, b2) = rhoIcoQ (a1, b1) (a2, b2) := by
  intro a1 b1 a2 b2; simp only [rhoIcoQ, rhoIcoZ_ptA_z]

theorem rhoUPB14Q_ptA : ∀ a1 b1 a2 b2 : Fin 3,
    rhoUPB14Q (a2, b1) (a1, b2) = rhoUPB14Q (a1, b1) (a2, b2) := by
  intro a1 b1 a2 b2; simp only [rhoUPB14Q_eq_z, rhoUPB14Z_ptA_z]

theorem rhoTilesQ_ptA : ∀ a1 b1 a2 b2 : Fin 3,
    UPBFamily.rhoTilesEntry (a2, b1) (a1, b2) = UPBFamily.rhoTilesEntry (a1, b1) (a2, b2) := by
  intro a1 b1 a2 b2; simp only [UPBFamily.rhoTilesEntry_eq_72, rhoTiles72_ptA_z]

/-! ### Exact Rational Theorem 6(a) Rank-1 Real Obstruction Determinants -/

private def tilesMelQ (ua vb uc vd : Fin 3 → ℚ) : ℚ :=
  ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
    ua a1 * vb b1 * UPBFamily.rhoTilesEntry (a1, b1) (a2, b2) * uc a2 * vd b2

private def tilesUperp : Fin 2 → Fin 3 → ℚ
  | 0 => fun | 0 => 0 | 1 => 1 | 2 => 0
  | 1 => fun | 0 => 0 | 1 => 0 | 2 => 1

private def tilesV0 : Fin 3 → ℚ
  | 0 => 1 | 1 => -1 | 2 => 0

private def tilesVperp : Fin 2 → Fin 3 → ℚ
  | 0 => fun | 0 => 1 | 1 => 1 | 2 => 0
  | 1 => fun | 0 => 0 | 1 => 0 | 2 => 1

private def tilesMel72 (ua vb uc vd : Fin 3 → ℤ) : ℤ :=
  ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
    ua a1 * vb b1 * UPBFamily.rhoTiles72 (a1, b1) (a2, b2) * uc a2 * vd b2

private def tilesUperpZ : Fin 2 → Fin 3 → ℤ
  | 0 => fun | 0 => 0 | 1 => 1 | 2 => 0
  | 1 => fun | 0 => 0 | 1 => 0 | 2 => 1

private def tilesV0Z : Fin 3 → ℤ
  | 0 => 1 | 1 => -1 | 2 => 0

private def tilesVperpZ : Fin 2 → Fin 3 → ℤ
  | 0 => fun | 0 => 1 | 1 => 1 | 2 => 0
  | 1 => fun | 0 => 0 | 1 => 0 | 2 => 1

private lemma tilesMelQ_eq_72 (ua vb uc vd : Fin 3 → ℚ) (uaZ vbZ ucZ vdZ : Fin 3 → ℤ)
    (h1 : ∀ i, ua i = (uaZ i : ℚ)) (h2 : ∀ i, vb i = (vbZ i : ℚ))
    (h3 : ∀ i, uc i = (ucZ i : ℚ)) (h4 : ∀ i, vd i = (vdZ i : ℚ)) :
    tilesMelQ ua vb uc vd = (tilesMel72 uaZ vbZ ucZ vdZ : ℚ) / 72 := by
  simp only [tilesMelQ, tilesMel72, UPBFamily.rhoTilesEntry_eq_72, h1, h2, h3, h4, Int.cast_sum, Int.cast_mul]
  simp_rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ =>
    Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b2 _ => by ring

/-- Exact Theorem 6(a) obstruction data for standard Bennett et al. `Tiles_UPB`:
`F₁ = F₁ᵀ`, `F₂ = F₂ᵀ`, `T > 0`, and `det_num = -1/320 ≠ 0`. -/
theorem tiles_rank1_real_obstruction_data :
    let B0 := fun r c : Fin 2 => tilesMelQ (tilesUperp r) tilesV0 (tilesUperp c) tilesV0 / 2
    let F1 := fun r c : Fin 2 => tilesMelQ (tilesUperp r) tilesV0 (tilesUperp c) (tilesVperp 0) / 2
    let F2 := fun r c : Fin 2 => tilesMelQ (tilesUperp r) tilesV0 (tilesUperp c) (tilesVperp 1) / 2
    let T := B0 0 0 + B0 1 1
    let t1 := F1 0 0 + F1 1 1
    let t2 := F2 0 0 + F2 1 1
    let detG := (F1 0 0 - (t1 / T) * B0 0 0) * (F2 0 1 - (t2 / T) * B0 0 1) -
                (F1 0 1 - (t1 / T) * B0 0 1) * (F2 0 0 - (t2 / T) * B0 0 0)
    tilesMelQ (fun | 0 => 1 | _ => 0) tilesV0 (fun | 0 => 1 | _ => 0) tilesV0 = 0 ∧
    F1 0 1 = F1 1 0 ∧ F2 0 1 = F2 1 0 ∧ 0 < T ∧
    detG = (-1 / 320 : ℚ) ∧ detG ≠ 0 := by
  dsimp only
  have hu : ∀ r i, tilesUperp r i = (tilesUperpZ r i : ℚ) := by intro r i; fin_cases r <;> fin_cases i <;> simp [tilesUperp, tilesUperpZ]
  have hv0 : ∀ i, tilesV0 i = (tilesV0Z i : ℚ) := by intro i; fin_cases i <;> simp [tilesV0, tilesV0Z]
  have hvp : ∀ b i, tilesVperp b i = (tilesVperpZ b i : ℚ) := by intro b i; fin_cases b <;> fin_cases i <;> simp [tilesVperp, tilesVperpZ]
  let e0Z : Fin 3 → ℤ := fun | 0 => 1 | _ => 0
  have he0 : ∀ i : Fin 3, (match i with | 0 => (1 : ℚ) | _ => 0) = (e0Z i : ℚ) := by
    intro i; fin_cases i <;> simp [e0Z]
  simp only [tilesMelQ_eq_72 _ _ _ _ _ _ _ _ (hu _) hv0 (hu _) hv0,
    tilesMelQ_eq_72 _ _ _ _ _ _ _ _ (hu _) hv0 (hu _) (hvp _),
    tilesMelQ_eq_72 _ _ _ _ e0Z tilesV0Z e0Z tilesV0Z he0 hv0 he0 hv0]
  have hv :
      tilesMel72 e0Z tilesV0Z e0Z tilesV0Z = 0 ∧
      tilesMel72 (tilesUperpZ 0) tilesV0Z (tilesUperpZ 0) tilesV0Z = 27 ∧
      tilesMel72 (tilesUperpZ 0) tilesV0Z (tilesUperpZ 1) tilesV0Z = 9 ∧
      tilesMel72 (tilesUperpZ 1) tilesV0Z (tilesUperpZ 1) tilesV0Z = 18 ∧
      tilesMel72 (tilesUperpZ 0) tilesV0Z (tilesUperpZ 0) (tilesVperpZ 0) = -9 ∧
      tilesMel72 (tilesUperpZ 0) tilesV0Z (tilesUperpZ 1) (tilesVperpZ 0) = 9 ∧
      tilesMel72 (tilesUperpZ 1) tilesV0Z (tilesUperpZ 0) (tilesVperpZ 0) = 9 ∧
      tilesMel72 (tilesUperpZ 1) tilesV0Z (tilesUperpZ 1) (tilesVperpZ 0) = 0 ∧
      tilesMel72 (tilesUperpZ 0) tilesV0Z (tilesUperpZ 0) (tilesVperpZ 1) = 0 ∧
      tilesMel72 (tilesUperpZ 0) tilesV0Z (tilesUperpZ 1) (tilesVperpZ 1) = 0 ∧
      tilesMel72 (tilesUperpZ 1) tilesV0Z (tilesUperpZ 0) (tilesVperpZ 1) = 0 ∧
      tilesMel72 (tilesUperpZ 1) tilesV0Z (tilesUperpZ 1) (tilesVperpZ 1) = -9 := by decide
  simp only [hv]
  norm_num

/-- Exact Theorem 6(a) obstruction determinant for `UPB_14_11`: `det_num = 290521 / 63728729 ≠ 0`. -/
theorem upb14_11_rank1_real_obstruction_data :
    let B00 := rhoUPB14Q (1, 0) (1, 0)
    let B01 := rhoUPB14Q (1, 0) (2, 0)
    let B11 := rhoUPB14Q (2, 0) (2, 0)
    let T := B00 + B11
    let F1_00 := rhoUPB14Q (1, 0) (1, 1)
    let F1_01 := rhoUPB14Q (1, 0) (2, 1)
    let F1_10 := rhoUPB14Q (2, 0) (1, 1)
    let F1_11 := rhoUPB14Q (2, 0) (2, 1)
    let F2_00 := rhoUPB14Q (1, 0) (1, 2)
    let F2_01 := rhoUPB14Q (1, 0) (2, 2)
    let F2_10 := rhoUPB14Q (2, 0) (1, 2)
    let F2_11 := rhoUPB14Q (2, 0) (2, 2)
    let t1 := F1_00 + F1_11
    let t2 := F2_00 + F2_11
    let detG := (F1_00 - (t1 / T) * B00) * (F2_01 - (t2 / T) * B01) -
                (F1_01 - (t1 / T) * B01) * (F2_00 - (t2 / T) * B00)
    rhoUPB14Q (0, 0) (0, 0) = 0 ∧
    F1_01 = F1_10 ∧ F2_01 = F2_10 ∧ 0 < T ∧
    detG = (290521 / 63728729 : ℚ) ∧ detG ≠ 0 := by
  dsimp only
  simp only [rhoUPB14Q_eq_z]
  have hv :
      rhoUPB14Z (0, 0) (0, 0) = 0 ∧
      rhoUPB14Z (1, 0) (1, 0) = 24344180 ∧
      rhoUPB14Z (1, 0) (2, 0) = 9559242 ∧
      rhoUPB14Z (2, 0) (2, 0) = 39384549 ∧
      rhoUPB14Z (1, 0) (1, 1) = -19695844 ∧
      rhoUPB14Z (1, 0) (2, 1) = 0 ∧
      rhoUPB14Z (2, 0) (1, 1) = 0 ∧
      rhoUPB14Z (2, 0) (2, 1) = 0 ∧
      rhoUPB14Z (1, 0) (1, 2) = -5916064 ∧
      rhoUPB14Z (1, 0) (2, 2) = -12166308 ∧
      rhoUPB14Z (2, 0) (1, 2) = -12166308 ∧
      rhoUPB14Z (2, 0) (2, 2) = 15484392 := by decide
  simp only [hv]
  norm_num

/-- Exact Theorem 6(a) obstruction determinant for `S_ico_68copy`. -/
theorem sico_rank1_real_obstruction_data :
    let B00 := rhoIcoQ (1, 0) (1, 0)
    let B01 := rhoIcoQ (1, 0) (2, 0)
    let B11 := rhoIcoQ (2, 0) (2, 0)
    let T := B00 + B11
    let F1_00 := rhoIcoQ (1, 0) (1, 1)
    let F1_01 := rhoIcoQ (1, 0) (2, 1)
    let F1_10 := rhoIcoQ (2, 0) (1, 1)
    let F1_11 := rhoIcoQ (2, 0) (2, 1)
    let F2_00 := rhoIcoQ (1, 0) (1, 2)
    let F2_01 := rhoIcoQ (1, 0) (2, 2)
    let F2_10 := rhoIcoQ (2, 0) (1, 2)
    let F2_11 := rhoIcoQ (2, 0) (2, 2)
    let t1 := F1_00 + F1_11
    let t2 := F2_00 + F2_11
    let detG := (F1_00 - (t1 / T) * B00) * (F2_01 - (t2 / T) * B01) -
                (F1_01 - (t1 / T) * B01) * (F2_00 - (t2 / T) * B00)
    rhoIcoQ (0, 0) (0, 0) = 0 ∧
    F1_01 = F1_10 ∧ F2_01 = F2_10 ∧ 0 < T ∧
    detG = (1906109598128602439938590057704829262905600 / 274387136662529469346181743349490629018799053 : ℚ) ∧
    detG ≠ 0 := by
  dsimp only
  simp only [rhoIcoQ, rhoIcoDenZ]
  have hv :
      rhoIcoZ (0, 0) (0, 0) = 0 ∧
      rhoIcoZ (1, 0) (1, 0) = 61234018745354000 ∧
      rhoIcoZ (1, 0) (2, 0) = -7417056732540 ∧
      rhoIcoZ (2, 0) (2, 0) = 60716322866853225 ∧
      rhoIcoZ (1, 0) (1, 1) = 24657802092924000 ∧
      rhoIcoZ (1, 0) (2, 1) = 17954204518930680 ∧
      rhoIcoZ (2, 0) (1, 1) = 17954204518930680 ∧
      rhoIcoZ (2, 0) (2, 1) = -24842502753551730 ∧
      rhoIcoZ (1, 0) (1, 2) = -18016692713110000 ∧
      rhoIcoZ (1, 0) (2, 2) = 24614836011014340 ∧
      rhoIcoZ (2, 0) (1, 2) = 24614836011014340 ∧
      rhoIcoZ (2, 0) (2, 2) = 17776663133119281 := by decide
  simp only [hv]
  norm_num

/-! ### Exact Theorem 7 Complex Rank-1 & Real Rank-2 Face Certificates at `η* = 48829/51529` -/

def etaStarQ : ℚ := 48829 / 51529

def realFaceQ (s : ℚ) : Fin 3 → Fin 3 → ℚ
  | 0, 0 => 49729 / 51529
  | 0, 1 => (6690 * s) / 51529
  | 1, 0 => (6690 * s) / 51529
  | 1, 1 => 900 / 51529
  | 2, 2 => 900 / 51529
  | _, _ => 0

private def rhoBQ (ρ : Idx9 → Idx9 → ℚ) (b1 b2 : Fin 3) : ℚ :=
  ∑ a : Fin 3, ρ (a, b1) (a, b2)

private def LchiFaceQ (ρ : Idx9 → Idx9 → ℚ) (s : ℚ) (b1 b2 : Fin 3) : ℚ :=
  ((∑ a1 : Fin 3, ∑ a2 : Fin 3, realFaceQ s a2 a1 * ρ (a1, b1) (a2, b2)) -
    ((1 - etaStarQ) / 3) * rhoBQ ρ b1 b2) / etaStarQ

private def sos3Q (wt : Fin 3 → ℚ) (col : Fin 3 → Fin 3 → ℚ) (i j : Fin 3) : ℚ :=
  ∑ m : Fin 3, wt m * (col m i * col m j)

def sosL_tiles_pWt : Fin 3 → ℚ
  | 0 => (315043 / 3515688 : ℚ)
  | 1 => (0 : ℚ)
  | 2 => (13523303465 / 123065877176 : ℚ)

def sosL_tiles_pCol : Fin 3 → Fin 3 → ℚ
  | 0, 0 => (1 : ℚ)
  | 0, 1 => (1 : ℚ)
  | 0, 2 => (-124418 / 315043 : ℚ)
  | 1, 0 => (0 : ℚ)
  | 1, 1 => (1 : ℚ)
  | 1, 2 => (0 : ℚ)
  | 2, 0 => (0 : ℚ)
  | 2, 1 => (0 : ℚ)
  | 2, 2 => (1 : ℚ)
def sosR_tiles_pWt : Fin 3 → ℚ
  | 0 => (355183 / 1757844 : ℚ)
  | 1 => (896993 / 2841464 : ℚ)
  | 2 => (50023124423 / 350394169576 : ℚ)

def sosR_tiles_pCol : Fin 3 → Fin 3 → ℚ
  | 0, 0 => (1 : ℚ)
  | 0, 1 => (-84278 / 355183 : ℚ)
  | 0, 2 => (-84278 / 355183 : ℚ)
  | 1, 0 => (0 : ℚ)
  | 1, 1 => (1 : ℚ)
  | 1, 2 => (186627 / 896993 : ℚ)
  | 2, 0 => (0 : ℚ)
  | 2, 1 => (0 : ℚ)
  | 2, 2 => (1 : ℚ)
def sosL_tiles_mWt : Fin 3 → ℚ
  | 0 => (368563 / 3515688 : ℚ)
  | 1 => (0 : ℚ)
  | 2 => (9603311345 / 143972501816 : ℚ)

def sosL_tiles_mCol : Fin 3 → Fin 3 → ℚ
  | 0, 0 => (1 : ℚ)
  | 0, 1 => (1 : ℚ)
  | 0, 2 => (-70898 / 368563 : ℚ)
  | 1, 0 => (0 : ℚ)
  | 1, 1 => (1 : ℚ)
  | 1, 2 => (0 : ℚ)
  | 2, 0 => (0 : ℚ)
  | 2, 1 => (0 : ℚ)
  | 2, 2 => (1 : ℚ)
def sosR_tiles_mWt : Fin 3 → ℚ
  | 0 => (328423 / 1757844 : ℚ)
  | 1 => (763193 / 2627384 : ℚ)
  | 2 => (57863108663 / 298127607976 : ℚ)

def sosR_tiles_mCol : Fin 3 → Fin 3 → ℚ
  | 0, 0 => (1 : ℚ)
  | 0, 1 => (-111038 / 328423 : ℚ)
  | 0, 2 => (-111038 / 328423 : ℚ)
  | 1, 0 => (0 : ℚ)
  | 1, 1 => (1 : ℚ)
  | 1, 2 => (106347 / 763193 : ℚ)
  | 2, 0 => (0 : ℚ)
  | 2, 1 => (0 : ℚ)
  | 2, 2 => (1 : ℚ)
def sosL_upb14_pWt : Fin 3 → ℚ
  | 0 => (0 : ℚ)
  | 1 => (78052492 / 721874619 : ℚ)
  | 2 => (791162313 / 5554470196 : ℚ)

def sosL_upb14_pCol : Fin 3 → Fin 3 → ℚ
  | 0, 0 => (1 : ℚ)
  | 0, 1 => (0 : ℚ)
  | 0, 2 => (0 : ℚ)
  | 1, 0 => (0 : ℚ)
  | 1, 1 => (1 : ℚ)
  | 1, 2 => (435463 / 796454 : ℚ)
  | 2, 0 => (0 : ℚ)
  | 2, 1 => (0 : ℚ)
  | 2, 2 => (1 : ℚ)
def sosR_upb14_pWt : Fin 3 → ℚ
  | 0 => (201037 / 650484 : ℚ)
  | 1 => (99504064529039 / 580494031119612 : ℚ)
  | 2 => (277774862211336065 / 1387882692051035972 : ℚ)

def sosR_upb14_pCol : Fin 3 → Fin 3 → ℚ
  | 0, 0 => (1 : ℚ)
  | 0, 1 => (-62132 / 201037 : ℚ)
  | 0, 2 => (30184 / 201037 : ℚ)
  | 1, 0 => (0 : ℚ)
  | 1, 1 => (1 : ℚ)
  | 1, 2 => (943849201792 / 99504064529039 : ℚ)
  | 2, 0 => (0 : ℚ)
  | 2, 1 => (0 : ℚ)
  | 2, 2 => (1 : ℚ)
def sosL_upb14_mWt : Fin 3 → ℚ
  | 0 => (0 : ℚ)
  | 1 => (92476132 / 721874619 : ℚ)
  | 2 => (1304773683 / 6580903516 : ℚ)

def sosL_upb14_mCol : Fin 3 → Fin 3 → ℚ
  | 0, 0 => (1 : ℚ)
  | 0, 1 => (0 : ℚ)
  | 0, 2 => (0 : ℚ)
  | 1, 0 => (0 : ℚ)
  | 1, 1 => (1 : ℚ)
  | 1, 2 => (248143 / 943634 : ℚ)
  | 2, 0 => (0 : ℚ)
  | 2, 1 => (0 : ℚ)
  | 2, 2 => (1 : ℚ)
def sosR_upb14_mWt : Fin 3 → ℚ
  | 0 => (201037 / 650484 : ℚ)
  | 1 => (87905323270319 / 580494031119612 : ℚ)
  | 2 => (199804164789455585 / 1226103448974409412 : ℚ)

def sosR_upb14_mCol : Fin 3 → Fin 3 → ℚ
  | 0, 0 => (1 : ℚ)
  | 0, 1 => (-62132 / 201037 : ℚ)
  | 0, 2 => (30184 / 201037 : ℚ)
  | 1, 0 => (0 : ℚ)
  | 1, 1 => (1 : ℚ)
  | 1, 2 => (15705883531072 / 87905323270319 : ℚ)
  | 2, 0 => (0 : ℚ)
  | 2, 1 => (0 : ℚ)
  | 2, 2 => (1 : ℚ)
def sosL_ico_pWt : Fin 3 → ℚ
  | 0 => (0 : ℚ)
  | 1 => (715374032163121895200 / 4467799257244171657853 : ℚ)
  | 2 => (67543906166471109021611646591 / 397864293791958917573009022164 : ℚ)

def sosL_ico_pCol : Fin 3 → Fin 3 → ℚ
  | 0, 0 => (1 : ℚ)
  | 0, 1 => (0 : ℚ)
  | 0, 2 => (0 : ℚ)
  | 1, 0 => (0 : ℚ)
  | 1, 1 => (1 : ℚ)
  | 1, 2 => (17276852719 / 127343666840 : ℚ)
  | 2, 0 => (0 : ℚ)
  | 2, 1 => (0 : ℚ)
  | 2, 2 => (1 : ℚ)
def sosR_ico_pWt : Fin 3 → ℚ
  | 0 => (121950341612207225 / 365995556513069828 : ℚ)
  | 1 => (25612235231947407914894959381472 / 146428548190488235874741940767641 : ℚ)
  | 2 => (640643642138159953191096607842522962775608592135 / 4102033465215716722223588806204177564196698942196 : ℚ)

def sosR_ico_pCol : Fin 3 → Fin 3 → ℚ
  | 0, 0 => (1 : ℚ)
  | 0, 1 => (-26556529206 / 17534197212395 : ℚ)
  | 0, 2 => (-2243267102717 / 1139722818805675 : ℚ)
  | 1, 0 => (0 : ℚ)
  | 1, 1 => (1 : ℚ)
  | 1, 2 => (-12948367079059028566059210779 / 100994618422505551714885486520 : ℚ)
  | 2, 0 => (0 : ℚ)
  | 2, 1 => (0 : ℚ)
  | 2, 2 => (1 : ℚ)
def sosL_ico_mWt : Fin 3 → ℚ
  | 0 => (0 : ℚ)
  | 1 => (780334074117793031200 / 4467799257244171657853 : ℚ)
  | 2 => (3567681487655555147601578829 / 22841717932608798568757519036 : ℚ)

def sosL_ico_mCol : Fin 3 → Fin 3 → ℚ
  | 0, 0 => (1 : ℚ)
  | 0, 1 => (0 : ℚ)
  | 0, 2 => (0 : ℚ)
  | 1, 0 => (0 : ℚ)
  | 1, 1 => (1 : ℚ)
  | 1, 2 => (-913157819 / 7310905160 : ℚ)
  | 2, 0 => (0 : ℚ)
  | 2, 1 => (0 : ℚ)
  | 2, 2 => (1 : ℚ)
def sosR_ico_mWt : Fin 3 → ℚ
  | 0 => (121950341612207225 / 365995556513069828 : ℚ)
  | 1 => (23483221799127488513399318389472 / 146428548190488235874741940767641 : ℚ)
  | 2 => (639641235318144189485273565214106939120395493535 / 3761052513329578922672217431316689281547948386196 : ℚ)

def sosR_ico_mCol : Fin 3 → Fin 3 → ℚ
  | 0, 0 => (1 : ℚ)
  | 0, 1 => (-26556529206 / 17534197212395 : ℚ)
  | 0, 2 => (-2243267102717 / 1139722818805675 : ℚ)
  | 1, 0 => (0 : ℚ)
  | 1, 1 => (1 : ℚ)
  | 1, 2 => (12190845913511509032414707221 / 92599455043878109279965766520 : ℚ)
  | 2, 0 => (0 : ℚ)
  | 2, 1 => (0 : ℚ)
  | 2, 2 => (1 : ℚ)


private def realFaceZ (s : ℤ) : Fin 3 → Fin 3 → ℤ
  | 0, 0 => 49729
  | 0, 1 => 6690 * s
  | 1, 0 => 6690 * s
  | 1, 1 => 900
  | 2, 2 => 900
  | _, _ => 0

private def LchiFaceNumZ (ρZ : Idx9 → Idx9 → ℤ) (s : ℤ) (b1 b2 : Fin 3) : ℤ :=
  (∑ a1 : Fin 3, ∑ a2 : Fin 3, realFaceZ s a2 a1 * ρZ (a1, b1) (a2, b2)) -
    900 * (∑ a : Fin 3, ρZ (a, b1) (a, b2))

private lemma LchiFaceQ_of_z (ρ : Idx9 → Idx9 → ℚ) (ρZ : Idx9 → Idx9 → ℤ) (D : ℤ)
    (hρ : ∀ p q, ρ p q = (ρZ p q : ℚ) / (D : ℚ)) (s : ℤ) (b1 b2 : Fin 3) :
    LchiFaceQ ρ (s : ℚ) b1 b2 = (LchiFaceNumZ ρZ s b1 b2 : ℚ) / (48829 * (D : ℚ)) := by
  have hrf : ∀ a2 a1 : Fin 3, realFaceQ (s : ℚ) a2 a1 = (realFaceZ s a2 a1 : ℚ) / 51529 := by
    intro a2 a1; fin_cases a2 <;> fin_cases a1 <;> simp [realFaceQ, realFaceZ]
  simp only [LchiFaceQ, rhoBQ, etaStarQ, hρ, hrf, LchiFaceNumZ, Fin.sum_univ_three]
  push_cast
  ring

private lemma rhoBQ_of_z (ρ : Idx9 → Idx9 → ℚ) (ρZ : Idx9 → Idx9 → ℤ) (D : ℤ)
    (hρ : ∀ p q, ρ p q = (ρZ p q : ℚ) / (D : ℚ)) (b1 b2 : Fin 3) :
    rhoBQ ρ b1 b2 = ((∑ a : Fin 3, ρZ (a, b1) (a, b2) : ℤ) : ℚ) / (D : ℚ) := by
  simp only [rhoBQ, hρ, Fin.sum_univ_three]
  push_cast
  ring

theorem tiles_face_sos_q :
    (∀ i : Fin 3, (∑ j : Fin 3, LchiFaceQ UPBFamily.rhoTilesEntry 1 i j * tilesV0 j) = 0) ∧
    (∀ i : Fin 3, (∑ j : Fin 3, LchiFaceQ UPBFamily.rhoTilesEntry (-1) i j * tilesV0 j) = 0) ∧
    (∀ m : Fin 3, 0 ≤ sosL_tiles_pWt m ∧ 0 ≤ sosR_tiles_pWt m ∧ 0 ≤ sosL_tiles_mWt m ∧ 0 ≤ sosR_tiles_mWt m) ∧
    (∀ i j : Fin 3,
      LchiFaceQ UPBFamily.rhoTilesEntry 1 i j = sos3Q sosL_tiles_pWt sosL_tiles_pCol i j ∧
      rhoBQ UPBFamily.rhoTilesEntry i j - LchiFaceQ UPBFamily.rhoTilesEntry 1 i j = sos3Q sosR_tiles_pWt sosR_tiles_pCol i j ∧
      LchiFaceQ UPBFamily.rhoTilesEntry (-1) i j = sos3Q sosL_tiles_mWt sosL_tiles_mCol i j ∧
      rhoBQ UPBFamily.rhoTilesEntry i j - LchiFaceQ UPBFamily.rhoTilesEntry (-1) i j = sos3Q sosR_tiles_mWt sosR_tiles_mCol i j) := by
  have hL1 : ∀ i j, LchiFaceQ UPBFamily.rhoTilesEntry 1 i j = (LchiFaceNumZ UPBFamily.rhoTiles72 1 i j : ℚ) / (48829 * 72) := fun i j => by
    simpa using LchiFaceQ_of_z UPBFamily.rhoTilesEntry UPBFamily.rhoTiles72 72 UPBFamily.rhoTilesEntry_eq_72 1 i j
  have hLm : ∀ i j, LchiFaceQ UPBFamily.rhoTilesEntry (-1) i j = (LchiFaceNumZ UPBFamily.rhoTiles72 (-1) i j : ℚ) / (48829 * 72) := fun i j => by
    simpa using LchiFaceQ_of_z UPBFamily.rhoTilesEntry UPBFamily.rhoTiles72 72 UPBFamily.rhoTilesEntry_eq_72 (-1) i j
  have hB : ∀ i j, rhoBQ UPBFamily.rhoTilesEntry i j = ((∑ a : Fin 3, UPBFamily.rhoTiles72 (a, i) (a, j) : ℤ) : ℚ) / 72 := fun i j => by
    simpa using rhoBQ_of_z UPBFamily.rhoTilesEntry UPBFamily.rhoTiles72 72 UPBFamily.rhoTilesEntry_eq_72 i j
  have hk1 : ∀ i : Fin 3, LchiFaceNumZ UPBFamily.rhoTiles72 1 i 0 - LchiFaceNumZ UPBFamily.rhoTiles72 1 i 1 = 0 := by decide
  have hkm : ∀ i : Fin 3, LchiFaceNumZ UPBFamily.rhoTiles72 (-1) i 0 - LchiFaceNumZ UPBFamily.rhoTiles72 (-1) i 1 = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    simp only [Fin.sum_univ_three, tilesV0, hL1]
    have hi : (LchiFaceNumZ UPBFamily.rhoTiles72 1 i 0 : ℚ) - (LchiFaceNumZ UPBFamily.rhoTiles72 1 i 1 : ℚ) = 0 := by
      exact_mod_cast hk1 i
    linarith
  · intro i
    simp only [Fin.sum_univ_three, tilesV0, hLm]
    have hi : (LchiFaceNumZ UPBFamily.rhoTiles72 (-1) i 0 : ℚ) - (LchiFaceNumZ UPBFamily.rhoTiles72 (-1) i 1 : ℚ) = 0 := by
      exact_mod_cast hkm i
    linarith
  · intro m; fin_cases m <;> simp [sosL_tiles_pWt, sosR_tiles_pWt, sosL_tiles_mWt, sosR_tiles_mWt] <;> norm_num
  · intro i j
    simp only [hL1, hLm, hB, sos3Q, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> (
      simp only [LchiFaceNumZ, realFaceZ, UPBFamily.rhoTiles72, UPBFamily.deltaZ,
        UPBFamily.tilesUVZ, UPBFamily.tilesUZ, UPBFamily.tilesVZ, Fin.sum_univ_three,
        sosL_tiles_pWt, sosL_tiles_pCol, sosR_tiles_pWt, sosR_tiles_pCol,
        sosL_tiles_mWt, sosL_tiles_mCol, sosR_tiles_mWt, sosR_tiles_mCol]
      norm_num)

theorem upb14_face_sos_q :
    (∀ i : Fin 3, LchiFaceQ rhoUPB14Q 1 i 0 = 0) ∧
    (∀ i : Fin 3, LchiFaceQ rhoUPB14Q (-1) i 0 = 0) ∧
    (∀ m : Fin 3, 0 ≤ sosL_upb14_pWt m ∧ 0 ≤ sosR_upb14_pWt m ∧ 0 ≤ sosL_upb14_mWt m ∧ 0 ≤ sosR_upb14_mWt m) ∧
    (∀ i j : Fin 3,
      LchiFaceQ rhoUPB14Q 1 i j = sos3Q sosL_upb14_pWt sosL_upb14_pCol i j ∧
      rhoBQ rhoUPB14Q i j - LchiFaceQ rhoUPB14Q 1 i j = sos3Q sosR_upb14_pWt sosR_upb14_pCol i j ∧
      LchiFaceQ rhoUPB14Q (-1) i j = sos3Q sosL_upb14_mWt sosL_upb14_mCol i j ∧
      rhoBQ rhoUPB14Q i j - LchiFaceQ rhoUPB14Q (-1) i j = sos3Q sosR_upb14_mWt sosR_upb14_mCol i j) := by
  have hL1 : ∀ i j, LchiFaceQ rhoUPB14Q 1 i j = (LchiFaceNumZ rhoUPB14Z 1 i j : ℚ) / (48829 * 206203428) := fun i j => by
    simpa using LchiFaceQ_of_z rhoUPB14Q rhoUPB14Z 206203428 rhoUPB14Q_eq_z 1 i j
  have hLm : ∀ i j, LchiFaceQ rhoUPB14Q (-1) i j = (LchiFaceNumZ rhoUPB14Z (-1) i j : ℚ) / (48829 * 206203428) := fun i j => by
    simpa using LchiFaceQ_of_z rhoUPB14Q rhoUPB14Z 206203428 rhoUPB14Q_eq_z (-1) i j
  have hB : ∀ i j, rhoBQ rhoUPB14Q i j = ((∑ a : Fin 3, rhoUPB14Z (a, i) (a, j) : ℤ) : ℚ) / 206203428 := fun i j => by
    simpa using rhoBQ_of_z rhoUPB14Q rhoUPB14Z 206203428 rhoUPB14Q_eq_z i j
  have hk1 : ∀ i : Fin 3, LchiFaceNumZ rhoUPB14Z 1 i 0 = 0 := by decide
  have hkm : ∀ i : Fin 3, LchiFaceNumZ rhoUPB14Z (-1) i 0 = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; rw [hL1, hk1 i]; simp
  · intro i; rw [hLm, hkm i]; simp
  · intro m; fin_cases m <;> simp [sosL_upb14_pWt, sosR_upb14_pWt, sosL_upb14_mWt, sosR_upb14_mWt] <;> norm_num
  · intro i j
    have hvals :
        (∀ r c : Fin 3, LchiFaceNumZ rhoUPB14Z 1 r c = (match r, c with
          | 0, 0 => 0
          | 0, 1 => 0
          | 0, 2 => 0
          | 1, 0 => 0
          | 1, 1 => 1088676158416
          | 1, 2 => 595236116552
          | 2, 0 => 0
          | 2, 1 => 595236116552
          | 2, 2 => 1759603557205)) ∧
        (∀ r c : Fin 3, LchiFaceNumZ rhoUPB14Z (-1) r c = (match r, c with
          | 0, 0 => 0
          | 0, 1 => 0
          | 0, 2 => 0
          | 1, 0 => 0
          | 1, 1 => 1289857089136
          | 1, 2 => 339187659272
          | 2, 0 => 0
          | 2, 1 => 339187659272
          | 2, 2 => 2085483411925)) ∧
        (∀ r c : Fin 3, (∑ a : Fin 3, rhoUPB14Z (a, r) (a, c)) = (match r, c with
          | 0, 0 => 63728729
          | 0, 1 => -19695844
          | 0, 2 => 9568328
          | 1, 0 => -19695844
          | 1, 1 => 63728729
          | 1, 2 => 9568328
          | 2, 0 => 9568328
          | 2, 1 => 9568328
          | 2, 2 => 78745970)) := by decide
    simp only [hL1, hLm, hB, hvals.1, hvals.2.1, hvals.2.2, sos3Q, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> (
      simp only [sosL_upb14_pWt, sosL_upb14_pCol, sosR_upb14_pWt, sosR_upb14_pCol,
        sosL_upb14_mWt, sosL_upb14_mCol, sosR_upb14_mWt, sosR_upb14_mCol]
      norm_num)

theorem ico_face_sos_q :
    (∀ i : Fin 3, LchiFaceQ rhoIcoQ 1 i 0 = 0) ∧
    (∀ i : Fin 3, LchiFaceQ rhoIcoQ (-1) i 0 = 0) ∧
    (∀ m : Fin 3, 0 ≤ sosL_ico_pWt m ∧ 0 ≤ sosR_ico_pWt m ∧ 0 ≤ sosL_ico_mWt m ∧ 0 ≤ sosR_ico_mWt m) ∧
    (∀ i j : Fin 3,
      LchiFaceQ rhoIcoQ 1 i j = sos3Q sosL_ico_pWt sosL_ico_pCol i j ∧
      rhoBQ rhoIcoQ i j - LchiFaceQ rhoIcoQ 1 i j = sos3Q sosR_ico_pWt sosR_ico_pCol i j ∧
      LchiFaceQ rhoIcoQ (-1) i j = sos3Q sosL_ico_mWt sosL_ico_mCol i j ∧
      rhoBQ rhoIcoQ i j - LchiFaceQ rhoIcoQ (-1) i j = sos3Q sosR_ico_mWt sosR_ico_mCol i j) := by
  have hL1 : ∀ i j, LchiFaceQ rhoIcoQ 1 i j = (LchiFaceNumZ rhoIcoZ 1 i j : ℚ) / (48829 * (rhoIcoDenZ : ℚ)) := fun i j => by
    simpa using LchiFaceQ_of_z rhoIcoQ rhoIcoZ rhoIcoDenZ (fun _ _ => rfl) 1 i j
  have hLm : ∀ i j, LchiFaceQ rhoIcoQ (-1) i j = (LchiFaceNumZ rhoIcoZ (-1) i j : ℚ) / (48829 * (rhoIcoDenZ : ℚ)) := fun i j => by
    simpa using LchiFaceQ_of_z rhoIcoQ rhoIcoZ rhoIcoDenZ (fun _ _ => rfl) (-1) i j
  have hB : ∀ i j, rhoBQ rhoIcoQ i j = ((∑ a : Fin 3, rhoIcoZ (a, i) (a, j) : ℤ) : ℚ) / (rhoIcoDenZ : ℚ) := fun i j => by
    simpa using rhoBQ_of_z rhoIcoQ rhoIcoZ rhoIcoDenZ (fun _ _ => rfl) i j
  have hk1 : ∀ i : Fin 3, LchiFaceNumZ rhoIcoZ 1 i 0 = 0 := by decide
  have hkm : ∀ i : Fin 3, LchiFaceNumZ rhoIcoZ (-1) i 0 = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; rw [hL1, hk1 i]; simp
  · intro i; rw [hLm, hkm i]; simp
  · intro m; fin_cases m <;> simp [sosL_ico_pWt, sosR_ico_pWt, sosL_ico_mWt, sosR_ico_mWt] <;> norm_num
  · intro i j
    have hvals :
        (∀ r c : Fin 3, LchiFaceNumZ rhoIcoZ 1 r c = (match r, c with
          | 0, 0 => 0
          | 0, 1 => 0
          | 0, 2 => 0
          | 1, 0 => 0
          | 1, 1 => 2861496128652487580800
          | 1, 2 => 388222268115094147280
          | 2, 0 => 0
          | 2, 1 => 388222268115094147280
          | 2, 2 => 3086595603647338438201)) ∧
        (∀ r c : Fin 3, LchiFaceNumZ rhoIcoZ (-1) r c = (match r, c with
          | 0, 0 => 0
          | 0, 1 => 0
          | 0, 2 => 0
          | 1, 0 => 0
          | 1, 1 => 3121336296471172124800
          | 1, 2 => -389865903396721526320
          | 2, 0 => 0
          | 2, 1 => -389865903396721526320
          | 2, 2 => 2840024149272097843081)) ∧
        (∀ r c : Fin 3, (∑ a : Fin 3, rhoIcoZ (a, r) (a, c)) = (match r, c with
          | 0, 0 => 121950341612207225
          | 0, 1 => -184700660627730
          | 0, 2 => -240029579990719
          | 1, 0 => -184700660627730
          | 1, 1 => 122619997542738020
          | 1, 2 => -256551462665282
          | 2, 0 => -240029579990719
          | 2, 1 => -256551462665282
          | 2, 2 => 121425217358124583)) := by decide
    simp only [hL1, hLm, hB, hvals.1, hvals.2.1, hvals.2.2, rhoIcoDenZ, sos3Q, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> (
      simp only [sosL_ico_pWt, sosL_ico_pCol, sosR_ico_pWt, sosR_ico_pCol,
        sosL_ico_mWt, sosL_ico_mCol, sosR_ico_mWt, sosR_ico_mCol]
      norm_num)

/-! ### Exact Theorem 3 Bidirectional 6-Ray Steering Certificates for `S_ico_68copy` -/

def uIcoQ : Fin 6 → Fin 3 → ℚ
  | 0, 0 => (120 : ℚ)
  | 0, 1 => (0 : ℚ)
  | 0, 2 => (0 : ℚ)
  | 1, 0 => (958 / 11 : ℚ)
  | 1, 1 => (589 / 11 : ℚ)
  | 1, 2 => (1820 / 11 : ℚ)
  | 2, 0 => (110 : ℚ)
  | 2, 1 => (-1960 / 11 : ℚ)
  | 2, 2 => (130 : ℚ)
  | 3, 0 => (-956 / 11 : ℚ)
  | 3, 1 => (-588 / 11 : ℚ)
  | 3, 2 => (1820 / 11 : ℚ)
  | 4, 0 => (-54 : ℚ)
  | 4, 1 => (-107 : ℚ)
  | 4, 2 => (0 : ℚ)
  | 5, 0 => (-149484026467429 / 1362455970806 : ℚ)
  | 5, 1 => (67873451829 / 380893478 : ℚ)
  | 5, 2 => (130 : ℚ)

def vIcoQ : Fin 6 → Fin 3 → ℚ
  | 0, 0 => (120 : ℚ)
  | 0, 1 => (0 : ℚ)
  | 0, 2 => (0 : ℚ)
  | 1, 0 => (-956 / 11 : ℚ)
  | 1, 1 => (-588 / 11 : ℚ)
  | 1, 2 => (1820 / 11 : ℚ)
  | 2, 0 => (958 / 11 : ℚ)
  | 2, 1 => (589 / 11 : ℚ)
  | 2, 2 => (1820 / 11 : ℚ)
  | 3, 0 => (-54 : ℚ)
  | 3, 1 => (-107 : ℚ)
  | 3, 2 => (0 : ℚ)
  | 4, 0 => (110 : ℚ)
  | 4, 1 => (-1960 / 11 : ℚ)
  | 4, 2 => (130 : ℚ)
  | 5, 0 => (-149484207582797 / 1363392579640 : ℚ)
  | 5, 1 => (67848843637 / 381155320 : ℚ)
  | 5, 2 => (130 : ℚ)

def uIcoZ : Fin 6 → Fin 3 → ℤ
  | 0, 0 => (1 : ℤ)
  | 0, 1 => (0 : ℤ)
  | 0, 2 => (0 : ℤ)
  | 1, 0 => (958 : ℤ)
  | 1, 1 => (589 : ℤ)
  | 1, 2 => (1820 : ℤ)
  | 2, 0 => (121 : ℤ)
  | 2, 1 => (-196 : ℤ)
  | 2, 2 => (143 : ℤ)
  | 3, 0 => (-239 : ℤ)
  | 3, 1 => (-147 : ℤ)
  | 3, 2 => (455 : ℤ)
  | 4, 0 => (-54 : ℤ)
  | 4, 1 => (-107 : ℤ)
  | 4, 2 => (0 : ℤ)
  | 5, 0 => (-149484026467429 : ℤ)
  | 5, 1 => (242783337192333 : ℤ)
  | 5, 2 => (177119276204780 : ℤ)

def vIcoZ : Fin 6 → Fin 3 → ℤ
  | 0, 0 => (1 : ℤ)
  | 0, 1 => (0 : ℤ)
  | 0, 2 => (0 : ℤ)
  | 1, 0 => (-239 : ℤ)
  | 1, 1 => (-147 : ℤ)
  | 1, 2 => (455 : ℤ)
  | 2, 0 => (958 : ℤ)
  | 2, 1 => (589 : ℤ)
  | 2, 2 => (1820 : ℤ)
  | 3, 0 => (-54 : ℤ)
  | 3, 1 => (-107 : ℤ)
  | 3, 2 => (0 : ℤ)
  | 4, 0 => (121 : ℤ)
  | 4, 1 => (-196 : ℤ)
  | 4, 2 => (143 : ℤ)
  | 5, 0 => (-149484207582797 : ℤ)
  | 5, 1 => (242695313689549 : ℤ)
  | 5, 2 => (177241035353200 : ℤ)

def uIcoScQ : Fin 6 → ℚ
  | 0 => (120 : ℚ)
  | 1 => (1 / 11 : ℚ)
  | 2 => (10 / 11 : ℚ)
  | 3 => (4 / 11 : ℚ)
  | 4 => (1 : ℚ)
  | 5 => (1 / 1362455970806 : ℚ)

def vIcoScQ : Fin 6 → ℚ
  | 0 => (120 : ℚ)
  | 1 => (4 / 11 : ℚ)
  | 2 => (1 / 11 : ℚ)
  | 3 => (1 : ℚ)
  | 4 => (10 / 11 : ℚ)
  | 5 => (1 / 1363392579640 : ℚ)


private lemma uIcoQ_eq_sc (j : Fin 6) (i : Fin 3) : uIcoQ j i = uIcoScQ j * (uIcoZ j i : ℚ) := by
  fin_cases j <;> fin_cases i <;> simp [uIcoQ, uIcoScQ, uIcoZ] <;> norm_num

private lemma vIcoQ_eq_sc (j : Fin 6) (i : Fin 3) : vIcoQ j i = vIcoScQ j * (vIcoZ j i : ℚ) := by
  fin_cases j <;> fin_cases i <;> simp [vIcoQ, vIcoScQ, vIcoZ] <;> norm_num

private lemma uIcoScQ_ne (j : Fin 6) : uIcoScQ j ≠ 0 := by
  fin_cases j <;> simp [uIcoScQ]

private lemma vIcoScQ_ne (j : Fin 6) : vIcoScQ j ≠ 0 := by
  fin_cases j <;> simp [vIcoScQ]

def psiIcoQ : Fin 3 → ℚ
  | 0 => 0 | 1 => 1 | 2 => 1

private def psiIcoZ : Fin 3 → ℤ
  | 0 => 0 | 1 => 1 | 2 => 1

def lamMinIcoQ : ℚ := 3198151598 / 357357637

def det3Q (a b c : Fin 3 → ℚ) : ℚ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) -
  a 1 * (b 0 * c 2 - b 2 * c 0) +
  a 2 * (b 0 * c 1 - b 1 * c 0)

private def det3Z (a b c : Fin 3 → ℤ) : ℤ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) -
  a 1 * (b 0 * c 2 - b 2 * c 0) +
  a 2 * (b 0 * c 1 - b 1 * c 0)

private theorem sico_kernel_rays_z :
    ∀ j : Fin 6,
      (∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
        (uIcoZ j a1 * vIcoZ j b1) * rhoIcoZ (a1, b1) (a2, b2) * (uIcoZ j a2 * vIcoZ j b2)) = 0 := by
  decide

theorem sico_kernel_rays_q :
    ∀ j : Fin 6,
      (∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
        (uIcoQ j a1 * vIcoQ j b1) * rhoIcoQ (a1, b1) (a2, b2) * (uIcoQ j a2 * vIcoQ j b2)) = 0 := by
  intro j
  have hsc :
      (∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
        (uIcoQ j a1 * vIcoQ j b1) * rhoIcoQ (a1, b1) (a2, b2) * (uIcoQ j a2 * vIcoQ j b2)) =
      ((uIcoScQ j * vIcoScQ j) ^ 2 / (rhoIcoDenZ : ℚ)) *
      ((∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
        (uIcoZ j a1 * vIcoZ j b1) * rhoIcoZ (a1, b1) (a2, b2) * (uIcoZ j a2 * vIcoZ j b2) : ℤ) : ℚ) := by
    simp only [uIcoQ_eq_sc, vIcoQ_eq_sc, rhoIcoQ, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ =>
      Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b2 _ => by ring
  rw [hsc, sico_kernel_rays_z j]
  simp

private theorem sico_general_position_z :
    (∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k → det3Z (uIcoZ i) (uIcoZ j) (uIcoZ k) ≠ 0) ∧
    (∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k → det3Z (vIcoZ i) (vIcoZ j) (vIcoZ k) ≠ 0) := by
  decide

theorem sico_general_position_q :
    (∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k → det3Q (uIcoQ i) (uIcoQ j) (uIcoQ k) ≠ 0) ∧
    (∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k → det3Q (vIcoQ i) (vIcoQ j) (vIcoQ k) ≠ 0) := by
  rcases sico_general_position_z with ⟨huZ, hvZ⟩
  refine ⟨fun i j k hij hik hjk => ?_, fun i j k hij hik hjk => ?_⟩
  · have hdet : det3Q (uIcoQ i) (uIcoQ j) (uIcoQ k) =
        uIcoScQ i * uIcoScQ j * uIcoScQ k * (det3Z (uIcoZ i) (uIcoZ j) (uIcoZ k) : ℚ) := by
      simp only [det3Q, det3Z, uIcoQ_eq_sc, Int.cast_add, Int.cast_sub, Int.cast_mul]; ring
    rw [hdet]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (uIcoScQ_ne i) (uIcoScQ_ne j)) (uIcoScQ_ne k))
      (by exact_mod_cast huZ i j k hij hik hjk)
  · have hdet : det3Q (vIcoQ i) (vIcoQ j) (vIcoQ k) =
        vIcoScQ i * vIcoScQ j * vIcoScQ k * (det3Z (vIcoZ i) (vIcoZ j) (vIcoZ k) : ℚ) := by
      simp only [det3Q, det3Z, vIcoQ_eq_sc, Int.cast_add, Int.cast_sub, Int.cast_mul]; ring
    rw [hdet]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (vIcoScQ_ne i) (vIcoScQ_ne j)) (vIcoScQ_ne k))
      (by exact_mod_cast hvZ i j k hij hik hjk)

def steeredBQ (ρ : Idx9 → Idx9 → ℚ) (u : Fin 3 → ℚ) (b1 b2 : Fin 3) : ℚ :=
  (∑ a1 : Fin 3, ∑ a2 : Fin 3, u a1 * u a2 * ρ (a1, b1) (a2, b2)) / qNormSq3 u

def witness6RayQ (ρ : Idx9 → Idx9 → ℚ) (uA : Fin 6 → Fin 3 → ℚ) (ψ : Fin 3 → ℚ) : ℚ :=
  ((∑ j : Fin 6, ∑ b1 : Fin 3, ∑ b2 : Fin 3, ψ b1 * steeredBQ ρ (uA j) b1 b2 * ψ b2) -
    2 * (∑ b1 : Fin 3, ∑ b2 : Fin 3, ψ b1 * rhoBQ ρ b1 b2 * ψ b2)) / qNormSq3 ψ

def wIcoAB_Q : ℚ := witness6RayQ rhoIcoQ uIcoQ psiIcoQ
def wIcoBA_Q : ℚ := witness6RayQ (fun p q => rhoIcoQ (p.2, p.1) (q.2, q.1)) vIcoQ psiIcoQ

private def zNormSq3 (u : Fin 3 → ℤ) : ℤ := u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2

private lemma witness_term_AB_z :
    ∀ j : Fin 6,
      (∑ b1 : Fin 3, ∑ b2 : Fin 3, psiIcoQ b1 * steeredBQ rhoIcoQ (uIcoQ j) b1 b2 * psiIcoQ b2) =
      ((∑ b1 : Fin 3, ∑ b2 : Fin 3, ∑ a1 : Fin 3, ∑ a2 : Fin 3,
        psiIcoZ b1 * psiIcoZ b2 * uIcoZ j a1 * uIcoZ j a2 * rhoIcoZ (a1, b1) (a2, b2) : ℤ) : ℚ) /
      ((zNormSq3 (uIcoZ j) * rhoIcoDenZ : ℤ) : ℚ) := by
  have hnz_all : ∀ k : Fin 6, zNormSq3 (uIcoZ k) ≠ 0 := by decide
  intro j
  have hns : qNormSq3 (uIcoQ j) = uIcoScQ j ^ 2 * (zNormSq3 (uIcoZ j) : ℚ) := by
    simp only [qNormSq3, zNormSq3, uIcoQ_eq_sc, Int.cast_add, Int.cast_pow]; ring
  have hsc : uIcoScQ j ≠ 0 := uIcoScQ_ne j
  have hnz : (zNormSq3 (uIcoZ j) : ℚ) ≠ 0 := by exact_mod_cast hnz_all j
  have hd : (rhoIcoDenZ : ℚ) ≠ 0 := by dsimp [rhoIcoDenZ]; norm_num
  simp only [steeredBQ, rhoIcoQ, uIcoQ_eq_sc, hns, Fin.sum_univ_three, psiIcoQ, psiIcoZ]
  push_cast
  field_simp [hsc, hnz, hd]
  ring

private lemma witness_term_BA_z :
    ∀ j : Fin 6,
      (∑ b1 : Fin 3, ∑ b2 : Fin 3,
        psiIcoQ b1 * steeredBQ (fun p q => rhoIcoQ (p.2, p.1) (q.2, q.1)) (vIcoQ j) b1 b2 * psiIcoQ b2) =
      ((∑ b1 : Fin 3, ∑ b2 : Fin 3, ∑ a1 : Fin 3, ∑ a2 : Fin 3,
        psiIcoZ b1 * psiIcoZ b2 * vIcoZ j a1 * vIcoZ j a2 * rhoIcoZ (b1, a1) (b2, a2) : ℤ) : ℚ) /
      ((zNormSq3 (vIcoZ j) * rhoIcoDenZ : ℤ) : ℚ) := by
  have hnz_all : ∀ k : Fin 6, zNormSq3 (vIcoZ k) ≠ 0 := by decide
  intro j
  have hns : qNormSq3 (vIcoQ j) = vIcoScQ j ^ 2 * (zNormSq3 (vIcoZ j) : ℚ) := by
    simp only [qNormSq3, zNormSq3, vIcoQ_eq_sc, Int.cast_add, Int.cast_pow]; ring
  have hsc : vIcoScQ j ≠ 0 := vIcoScQ_ne j
  have hnz : (zNormSq3 (vIcoZ j) : ℚ) ≠ 0 := by exact_mod_cast hnz_all j
  have hd : (rhoIcoDenZ : ℚ) ≠ 0 := by dsimp [rhoIcoDenZ]; norm_num
  simp only [steeredBQ, rhoIcoQ, vIcoQ_eq_sc, hns, Fin.sum_univ_three, psiIcoQ, psiIcoZ]
  push_cast
  field_simp [hsc, hnz, hd]
  ring

private def witNumABZ (j : Fin 6) : ℤ :=
  ∑ b1 : Fin 3, ∑ b2 : Fin 3, ∑ a1 : Fin 3, ∑ a2 : Fin 3,
    psiIcoZ b1 * psiIcoZ b2 * uIcoZ j a1 * uIcoZ j a2 * rhoIcoZ (a1, b1) (a2, b2)

private def witNumBAZ (j : Fin 6) : ℤ :=
  ∑ b1 : Fin 3, ∑ b2 : Fin 3, ∑ a1 : Fin 3, ∑ a2 : Fin 3,
    psiIcoZ b1 * psiIcoZ b2 * vIcoZ j a1 * vIcoZ j a2 * rhoIcoZ (b1, a1) (b2, a2)

private def witBgABZ : ℤ :=
  ∑ b1 : Fin 3, ∑ b2 : Fin 3, ∑ a : Fin 3, psiIcoZ b1 * psiIcoZ b2 * rhoIcoZ (a, b1) (a, b2)

private def witBgBAZ : ℤ :=
  ∑ b1 : Fin 3, ∑ b2 : Fin 3, ∑ a : Fin 3, psiIcoZ b1 * psiIcoZ b2 * rhoIcoZ (b1, a) (b2, a)

theorem sico_witness_enclosures_q :
    wIcoAB_Q = (811484092072211892278025279675039759835641476272751887783577 / 1168110568241404531390122610210981112351140959988612165068591336 : ℚ) ∧
    wIcoBA_Q = (309185815487466824126635945125204840333283407647244425141 / 587287789158620236304598258980162361825852243699694230366408 : ℚ) ∧
    (694698014155 / 1000000000000000 : ℚ) < wIcoAB_Q ∧
    wIcoAB_Q < (694698014157 / 1000000000000000 : ℚ) ∧
    (526463892481 / 1000000000000000 : ℚ) < wIcoBA_Q ∧
    wIcoBA_Q < (526463892482 / 1000000000000000 : ℚ) := by
  have hAB : wIcoAB_Q = (811484092072211892278025279675039759835641476272751887783577 / 1168110568241404531390122610210981112351140959988612165068591336 : ℚ) := by
    simp only [wIcoAB_Q, witness6RayQ, witness_term_AB_z]
    have hbg : (∑ b1 : Fin 3, ∑ b2 : Fin 3, psiIcoQ b1 * rhoBQ rhoIcoQ b1 b2 * psiIcoQ b2) =
        (witBgABZ : ℚ) / (rhoIcoDenZ : ℚ) := by
      simp only [rhoBQ, rhoIcoQ, witBgABZ, Fin.sum_univ_three, psiIcoQ, psiIcoZ]; push_cast; ring
    rw [hbg]
    have hvals :
        witNumABZ 0 = 121916943900958869 ∧
        witNumABZ 1 = 464433589578477381200000 ∧
        witNumABZ 2 = 3312635917214031546281 ∧
        witNumABZ 3 = 20848768178123096947125 ∧
        witNumABZ 4 = 1718531214605104250000 ∧
        witNumABZ 5 = 2988520110573510768460363958066442279278884125 ∧
        zNormSq3 (uIcoZ 0) = 1 ∧
        zNormSq3 (uIcoZ 1) = 4577085 ∧
        zNormSq3 (uIcoZ 2) = 73506 ∧
        zNormSq3 (uIcoZ 3) = 285755 ∧
        zNormSq3 (uIcoZ 4) = 14365 ∧
        zNormSq3 (uIcoZ 5) = 112660460990466224664726701330 ∧
        witBgABZ = 243532111975532039 := by decide
    simp only [Fin.sum_univ_six, show ∀ j, (∑ b1 : Fin 3, ∑ b2 : Fin 3, ∑ a1 : Fin 3, ∑ a2 : Fin 3,
      psiIcoZ b1 * psiIcoZ b2 * uIcoZ j a1 * uIcoZ j a2 * rhoIcoZ (a1, b1) (a2, b2)) = witNumABZ j from fun _ => rfl,
      hvals, rhoIcoDenZ, qNormSq3, psiIcoQ]
    norm_num
  have hBA : wIcoBA_Q = (309185815487466824126635945125204840333283407647244425141 / 587287789158620236304598258980162361825852243699694230366408 : ℚ) := by
    simp only [wIcoBA_Q, witness6RayQ, witness_term_BA_z]
    have hbg : (∑ b1 : Fin 3, ∑ b2 : Fin 3, psiIcoQ b1 * rhoBQ (fun p q => rhoIcoQ (p.2, p.1) (q.2, q.1)) b1 b2 * psiIcoQ b2) =
        (witBgBAZ : ℚ) / (rhoIcoDenZ : ℚ) := by
      simp only [rhoBQ, rhoIcoQ, witBgBAZ, Fin.sum_univ_three, psiIcoQ, psiIcoZ]; push_cast; ring
    rw [hbg]
    have hvals :
        witNumBAZ 0 = 121935507498742145 ∧
        witNumBAZ 1 = 12795051753249184126825 ∧
        witNumBAZ 2 = 544489568211102742930000 ∧
        witNumBAZ 3 = 1465823414822741852800 ∧
        witNumBAZ 4 = 5398958410631691201621 ∧
        witNumBAZ 5 = 2990200585502063846589498797645310799587383825 ∧
        zNormSq3 (vIcoZ 0) = 1 ∧
        zNormSq3 (vIcoZ 1) = 285755 ∧
        zNormSq3 (vIcoZ 2) = 4577085 ∧
        zNormSq3 (vIcoZ 3) = 14365 ∧
        zNormSq3 (vIcoZ 4) = 73506 ∧
        zNormSq3 (vIcoZ 5) = 112660928216599626605512406610 ∧
        witBgBAZ = 243659231995638027 := by decide
    simp only [Fin.sum_univ_six, show ∀ j, (∑ b1 : Fin 3, ∑ b2 : Fin 3, ∑ a1 : Fin 3, ∑ a2 : Fin 3,
      psiIcoZ b1 * psiIcoZ b2 * vIcoZ j a1 * vIcoZ j a2 * rhoIcoZ (b1, a1) (b2, a2)) = witNumBAZ j from fun _ => rfl,
      hvals, rhoIcoDenZ, qNormSq3, psiIcoQ]
    norm_num
  rw [hAB, hBA]
  refine ⟨rfl, rfl, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! #### Pure-Integer `3×3` Adjugate & Exact Schur Verification across All 64 Subsets -/

private def maskHas (mask : Fin 64) (j : Fin 6) : Bool :=
  (mask.val >>> j.val) % 2 == 1

private def maskCard (mask : Fin 64) : ℕ :=
  (List.finRange 6).countP (maskHas mask)

private def maskProdNormZ (raysZ : Fin 6 → Fin 3 → ℤ) (mask : Fin 64) : ℤ :=
  (List.finRange 6).foldl (fun p j => if maskHas mask j then p * zNormSq3 (raysZ j) else p) 1

private def maskProdExclZ (raysZ : Fin 6 → Fin 3 → ℤ) (mask : Fin 64) (skip : Fin 6) : ℤ :=
  (List.finRange 6).foldl (fun p j => if maskHas mask j && j != skip then p * zNormSq3 (raysZ j) else p) 1

private def matVSZ (raysZ : Fin 6 → Fin 3 → ℤ) (mask : Fin 64) (r c : Fin 3) : ℤ :=
  ∑ j : Fin 6, if maskHas mask j then maskProdExclZ raysZ mask j * (raysZ j r * raysZ j c) else 0

private def adj3Z (M : Fin 3 → Fin 3 → ℤ) : Fin 3 → Fin 3 → ℤ
  | 0, 0 => M 1 1 * M 2 2 - M 1 2 * M 2 1
  | 0, 1 => -(M 0 1 * M 2 2 - M 0 2 * M 2 1)
  | 0, 2 => M 0 1 * M 1 2 - M 0 2 * M 1 1
  | 1, 0 => -(M 1 0 * M 2 2 - M 1 2 * M 2 0)
  | 1, 1 => M 0 0 * M 2 2 - M 0 2 * M 2 0
  | 1, 2 => -(M 0 0 * M 1 2 - M 0 2 * M 1 0)
  | 2, 0 => M 1 0 * M 2 1 - M 1 1 * M 2 0
  | 2, 1 => -(M 0 0 * M 2 1 - M 0 1 * M 2 0)
  | 2, 2 => M 0 0 * M 1 1 - M 0 1 * M 1 0

private def schurCheckMaskZ (raysZ : Fin 6 → Fin 3 → ℤ) (mask : Fin 64) : Bool :=
  let k := maskCard mask
  if k < 3 then true
  else
    let DS := maskProdNormZ raysZ mask
    let V := matVSZ raysZ mask
    let d := det3Z (V 0) (V 1) (V 2)
    let A := adj3Z V
    let mulOk := (List.finRange 3).all fun r => (List.finRange 3).all fun c =>
      decide ((∑ t : Fin 3, V r t * A t c) = if r = c then d else 0)
    let symOk := (List.finRange 3).all fun r => (List.finRange 3).all fun c =>
      decide (A r c = A c r)
    let qnum := ∑ r : Fin 3, ∑ c : Fin 3, psiIcoZ r * A r c * psiIcoZ c
    decide (0 < DS) && decide (0 < d) && mulOk && symOk &&
      decide ((((k : ℤ) - 2) * DS * qnum * 357357637) ≤ 3198151598 * d * 2)

theorem sico_schur_all_masks_AB : ∀ mask : Fin 64, schurCheckMaskZ vIcoZ mask = true := by decide
theorem sico_schur_all_masks_BA : ∀ mask : Fin 64, schurCheckMaskZ uIcoZ mask = true := by decide

/-! ### Complex Matrix Lifts and Unconditional Concrete Theorems in Lean 4.31.0 -/

noncomputable section

def rhoIcoC : Mat9 := Matrix.of fun p q => (rhoIcoQ p q : ℂ)

def uIcoC (j : Fin 6) : Vec3 := fun i => (uIcoQ j i : ℂ)
def vIcoC (j : Fin 6) : Vec3 := fun i => (vIcoQ j i : ℂ)
def psiIcoC : Vec3 := fun i => (psiIcoQ i : ℂ)

private lemma rhoUPB14Q_eq_rhoUPB (p q : Idx9) :
    (rhoUPB14Q p q : ℝ) = UPBFamily.rhoUPB (14 / 11 : ℝ) p q := by
  have hu : ∀ j : Fin 5, ∀ i : Fin 3, (u14Q j i : ℝ) = UPBFamily.uRay (14 / 11 : ℝ) j i := by
    intro j i; fin_cases j <;> fin_cases i <;> simp [u14Q, UPBFamily.uRay]
  have hv : ∀ j : Fin 5, ∀ i : Fin 3, (v14Q j i : ℝ) = UPBFamily.vRay (14 / 11 : ℝ) j i := by
    intro j i; fin_cases j <;> simp [v14Q, UPBFamily.vRay, hu]
  have hnq : ∀ u : Fin 3 → ℚ, (qNormSq3 u : ℝ) = UPBFamily.rayNormSq (fun i => (u i : ℝ)) := by
    intro u; simp [qNormSq3, UPBFamily.rayNormSq]
  by_cases hpq : p = q <;> (
    simp only [rhoUPB14Q, UPBFamily.rhoUPB, Matrix.of_apply, hpq, ↓reduceIte,
      Rat.cast_div, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, Rat.cast_ofNat,
      Rat.cast_one, Rat.cast_zero]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hu, hv, hnq])

/-- **Concrete `S_ico` State Validity:** `rhoIcoC` has trace `1`, is partial-transpose-invariant
(`ptB rhoIcoC = rhoIcoC`), and is positive semidefinite (hence PPT). -/
theorem rhoIcoC_state_props :
    rhoIcoC.trace = 1 ∧ ptB rhoIcoC = rhoIcoC ∧ rhoIcoC.PosSemidef := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.trace, Matrix.diag_apply, rhoIcoC, Matrix.of_apply]
    have h := congr_arg (fun x : ℚ => (x : ℂ)) rhoIcoQ_trace
    simpa [Rat.cast_sum] using h
  · ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [ptB, rhoIcoC, Matrix.of_apply, rhoIcoQ_ptB]
  · set GG : Mat9 := Matrix.of fun p q => ((G120Q p.1 q.1 * G120Q p.2 q.2 : ℚ) : ℂ)
    have htr_pos : (0 : ℝ) < (trRawIcoQ : ℝ) := by
      dsimp [trRawIcoQ]; norm_num
    have hEq : rhoIcoC = (((trRawIcoQ : ℝ)⁻¹ : ℝ) : ℂ) • (GG * UPBFamily.rhoUPB_C (14 / 11 : ℝ) * GGᴴ) := by
      ext p q
      have hf := congr_arg (fun x : ℚ => (x : ℂ)) (rhoIcoQ_eq_filtered p q)
      simp only [rhoIcoC, GG, UPBFamily.rhoUPB_C, Matrix.of_apply, Matrix.smul_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply, smul_eq_mul, Fintype.sum_prod_type,
        Complex.star_def, map_ratCast] at hf ⊢
      rw [hf]
      simp only [filterRawIcoQ, Rat.cast_div, Rat.cast_sum, Rat.cast_mul]
      rw [div_eq_inv_mul]
      have hcast_tr : ((trRawIcoQ : ℚ) : ℂ)⁻¹ = (((trRawIcoQ : ℝ)⁻¹ : ℝ) : ℂ) := by
        simp only [Complex.ofReal_inv, Complex.ofReal_ratCast]
      rw [hcast_tr]
      congr 1
      have hmul :
          (∑ a2 : Fin 3, ∑ b2 : Fin 3,
            (∑ a1 : Fin 3, ∑ b1 : Fin 3,
              ((G120Q p.1 a1 : ℂ) * (G120Q p.2 b1 : ℂ)) * (UPBFamily.rhoUPB (14 / 11 : ℝ) (a1, b1) (a2, b2) : ℂ)) *
              ((G120Q q.1 a2 : ℂ) * (G120Q q.2 b2 : ℂ))) =
          ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
            ((G120Q p.1 a1 : ℂ) * (G120Q p.2 b1 : ℂ)) *
              ((rhoUPB14Q (a1, b1) (a2, b2) : ℚ) : ℂ) *
              ((G120Q q.1 a2 : ℂ) * (G120Q q.2 b2 : ℂ)) := by
        simp_rw [Finset.sum_mul]
        have h1 : ∀ x : Fin 3,
            (∑ b2 : Fin 3, ∑ a1 : Fin 3, ∑ b1 : Fin 3,
              ((G120Q p.1 a1 : ℂ) * (G120Q p.2 b1 : ℂ)) * (UPBFamily.rhoUPB (14 / 11 : ℝ) (a1, b1) (x, b2) : ℂ) *
              ((G120Q q.1 x : ℂ) * (G120Q q.2 b2 : ℂ))) =
            ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ b2 : Fin 3,
              ((G120Q p.1 a1 : ℂ) * (G120Q p.2 b1 : ℂ)) * (UPBFamily.rhoUPB (14 / 11 : ℝ) (a1, b1) (x, b2) : ℂ) *
              ((G120Q q.1 x : ℂ) * (G120Q q.2 b2 : ℂ)) := by
          intro x
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a1 _ => Finset.sum_comm
        have hstep1 :
            (∑ a2 : Fin 3, ∑ b2 : Fin 3, ∑ a1 : Fin 3, ∑ b1 : Fin 3,
              ((G120Q p.1 a1 : ℂ) * (G120Q p.2 b1 : ℂ)) * (UPBFamily.rhoUPB (14 / 11 : ℝ) (a1, b1) (a2, b2) : ℂ) *
              ((G120Q q.1 a2 : ℂ) * (G120Q q.2 b2 : ℂ))) =
            ∑ a2 : Fin 3, ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ b2 : Fin 3,
              ((G120Q p.1 a1 : ℂ) * (G120Q p.2 b1 : ℂ)) * (UPBFamily.rhoUPB (14 / 11 : ℝ) (a1, b1) (a2, b2) : ℂ) *
              ((G120Q q.1 a2 : ℂ) * (G120Q q.2 b2 : ℂ)) :=
          Finset.sum_congr rfl fun a2 _ => h1 a2
        rw [hstep1]
        have h2 :
            (∑ a2 : Fin 3, ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ b2 : Fin 3,
              ((G120Q p.1 a1 : ℂ) * (G120Q p.2 b1 : ℂ)) * (UPBFamily.rhoUPB (14 / 11 : ℝ) (a1, b1) (a2, b2) : ℂ) *
              ((G120Q q.1 a2 : ℂ) * (G120Q q.2 b2 : ℂ))) =
            ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
              ((G120Q p.1 a1 : ℂ) * (G120Q p.2 b1 : ℂ)) * (UPBFamily.rhoUPB (14 / 11 : ℝ) (a1, b1) (a2, b2) : ℂ) *
              ((G120Q q.1 a2 : ℂ) * (G120Q q.2 b2 : ℂ)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a1 _ => Finset.sum_comm
        rw [h2]
        refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ =>
          Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b2 _ => ?_
        have hr : ((rhoUPB14Q (a1, b1) (a2, b2) : ℚ) : ℂ) = (UPBFamily.rhoUPB (14 / 11 : ℝ) (a1, b1) (a2, b2) : ℂ) := by
          rw [← rhoUPB14Q_eq_rhoUPB]; simp
        rw [hr]
      simpa [mul_assoc] using hmul.symm
    rw [hEq]
    have hpsd14 : (UPBFamily.rhoUPB_C (14 / 11 : ℝ)).PosSemidef := (UPBFamily.rhoUPB_C_state_props (14 / 11 : ℝ)).2.2
    exact (hpsd14.mul_mul_conjTranspose_same GG).smul (Complex.zero_le_real.mpr (inv_nonneg.mpr htr_pos.le))

/-! #### Theorem 7 Concrete Complex Rank-1 & Real Rank-2 Face Loophole in `Mat3C` -/

private lemma realRank2Face_eq_q (sQ : ℚ) (hs : sQ = 1 ∨ sQ = -1) (i j : Fin 3) :
    realRank2Face (sQ : ℝ) i j = ((realFaceQ sQ i j : ℚ) : ℂ) := by
  rcases hs with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
    simp [realRank2Face, faceProj, faceVec, Matrix.vecMulVec, realFaceQ] <;> norm_num

private lemma Lchi_realFace_eq_q (ρQ : Idx9 → Idx9 → ℚ) (sQ : ℚ) (hs : sQ = 1 ∨ sQ = -1) (i j : Fin 3) :
    Lchi (Matrix.of fun p q => ((ρQ p q : ℚ) : ℂ)) (48829 / 51529 : ℝ) (realRank2Face (sQ : ℝ)) i j =
      ((LchiFaceQ ρQ sQ i j : ℚ) : ℂ) := by
  have htr : (realRank2Face (sQ : ℝ)).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
    rcases hs with rfl | rfl <;>
      simp [realRank2Face, faceProj, faceVec, Matrix.vecMulVec] <;> norm_num
  unfold Lchi rhoB Lmap LchiFaceQ rhoBQ etaStarQ
  rw [htr, one_smul]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
  have h1 : (∑ a1 : Fin 3, ∑ a2 : Fin 3, (if a2 = a1 then (1 : ℂ) else 0) * ((ρQ (a1, i) (a2, j) : ℚ) : ℂ)) =
      ∑ a : Fin 3, ((ρQ (a, i) (a, j) : ℚ) : ℂ) := by
    refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [Finset.sum_eq_single a1]
    · simp
    · intro a2 _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ a1) h
  rw [h1]
  have hF : ∀ a1 a2 : Fin 3, realRank2Face (sQ : ℝ) a2 a1 = ((realFaceQ sQ a2 a1 : ℚ) : ℂ) :=
    fun a1 a2 => realRank2Face_eq_q sQ hs a2 a1
  simp_rw [hF]
  push_cast
  ring

private lemma mat3_psd_of_sos3Q {M : Mat3C} {wt : Fin 3 → ℚ} {col : Fin 3 → Fin 3 → ℚ}
    (hwt : ∀ m, 0 ≤ wt m)
    (heq : ∀ i j, M i j = ((sos3Q wt col i j : ℚ) : ℂ)) :
    M.PosSemidef := by
  have hM : M = ∑ m : Fin 3, (((wt m : ℝ) : ℂ) •
      Matrix.vecMulVec (fun i => ((col m i : ℝ) : ℂ)) (star (fun i => ((col m i : ℝ) : ℂ)))) := by
    ext i j
    rw [heq i j]
    simp only [sos3Q, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, smul_eq_mul, Complex.star_def, Rat.cast_sum, Rat.cast_mul,
      Complex.ofReal_ratCast, map_ratCast]
  rw [hM]
  exact LinearShrinking.sosMat3_psd (fun m => (wt m : ℝ)) (fun m => by exact_mod_cast hwt m)
    (fun m i => (col m i : ℝ))

/-- **Concrete Theorem 7 — Simultaneous Complex Rank-1 & Real Rank-2 Face Loophole on All Three States:**
At `η* = 48829 / 51529`, for `Tiles_UPB`, `UPB_14_11`, and `S_ico`, every one of the 4 complex
rank-1 face projectors `faceProj s₁ s₂` and both real rank-2 face effects `realRank2Face s₁`
(`s₁, s₂ ∈ {±1}`) satisfy `L_χ(M) ≥ 0`, `ρ_B - L_χ(M) ≥ 0`, and `L_χ(M) v₀ = 0`! -/
theorem concrete_face_loophole_all_three_states (s₁ s₂ : ℝ)
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    let η : ℝ := 48829 / 51529
    let vTiles : Vec3 := ![1, -1, 0]
    let e0 : Vec3 := ![1, 0, 0]
    ((Lchi UPBFamily.rhoTilesC η (realRank2Face s₁)).PosSemidef ∧
     (rhoB UPBFamily.rhoTilesC - Lchi UPBFamily.rhoTilesC η (realRank2Face s₁)).PosSemidef ∧
     (Lchi UPBFamily.rhoTilesC η (realRank2Face s₁)).mulVec vTiles = 0 ∧
     Lchi UPBFamily.rhoTilesC η (faceProj s₁ s₂) = Lchi UPBFamily.rhoTilesC η (realRank2Face s₁)) ∧
    ((Lchi (UPBFamily.rhoUPB_C (14 / 11 : ℝ)) η (realRank2Face s₁)).PosSemidef ∧
     (rhoB (UPBFamily.rhoUPB_C (14 / 11 : ℝ)) - Lchi (UPBFamily.rhoUPB_C (14 / 11 : ℝ)) η (realRank2Face s₁)).PosSemidef ∧
     (Lchi (UPBFamily.rhoUPB_C (14 / 11 : ℝ)) η (realRank2Face s₁)).mulVec e0 = 0 ∧
     Lchi (UPBFamily.rhoUPB_C (14 / 11 : ℝ)) η (faceProj s₁ s₂) = Lchi (UPBFamily.rhoUPB_C (14 / 11 : ℝ)) η (realRank2Face s₁)) ∧
    ((Lchi rhoIcoC η (realRank2Face s₁)).PosSemidef ∧
     (rhoB rhoIcoC - Lchi rhoIcoC η (realRank2Face s₁)).PosSemidef ∧
     (Lchi rhoIcoC η (realRank2Face s₁)).mulVec e0 = 0 ∧
     Lchi rhoIcoC η (faceProj s₁ s₂) = Lchi rhoIcoC η (realRank2Face s₁)) := by
  dsimp only
  have hrho14_eq : UPBFamily.rhoUPB_C (14 / 11 : ℝ) = Matrix.of fun p q => ((rhoUPB14Q p q : ℚ) : ℂ) := by
    ext p q; simp [UPBFamily.rhoUPB_C, ← rhoUPB14Q_eq_rhoUPB]
  have hrhoB_eq : ∀ (ρQ : Idx9 → Idx9 → ℚ) (i j : Fin 3),
      rhoB (Matrix.of fun p q => ((ρQ p q : ℚ) : ℂ)) i j = ((rhoBQ ρQ i j : ℚ) : ℂ) := by
    intro ρQ i j
    simp only [rhoB, Lmap, rhoBQ, Matrix.of_apply, Matrix.one_apply, Rat.cast_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro a2 _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ a) h
  rcases tiles_face_sos_q with ⟨htk1, htk2, htwt, htsos⟩
  rcases upb14_face_sos_q with ⟨huk1, huk2, huwt, husos⟩
  rcases ico_face_sos_q with ⟨hik1, hik2, hiwt, hisos⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rcases hs₁ with rfl | rfl
    · exact mat3_psd_of_sos3Q (fun m => (htwt m).1) fun i j => by
        simpa [UPBFamily.rhoTilesC, (htsos i j).1] using Lchi_realFace_eq_q UPBFamily.rhoTilesEntry 1 (Or.inl rfl) i j
    · exact mat3_psd_of_sos3Q (fun m => (htwt m).2.2.1) fun i j => by
        simpa [UPBFamily.rhoTilesC, (htsos i j).2.2.1] using Lchi_realFace_eq_q UPBFamily.rhoTilesEntry (-1) (Or.inr rfl) i j
  · rcases hs₁ with rfl | rfl
    · exact mat3_psd_of_sos3Q (fun m => (htwt m).2.1) fun i j => by
        have h1 := Lchi_realFace_eq_q UPBFamily.rhoTilesEntry 1 (Or.inl rfl) i j
        have h2 := hrhoB_eq UPBFamily.rhoTilesEntry i j
        simp only [UPBFamily.rhoTilesC, Matrix.sub_apply, Rat.cast_one] at h1 h2 ⊢
        rw [h2, h1, ← Rat.cast_sub]; simpa using congr_arg (fun x : ℚ => (x : ℂ)) (htsos i j).2.1
    · exact mat3_psd_of_sos3Q (fun m => (htwt m).2.2.2) fun i j => by
        have h1 := Lchi_realFace_eq_q UPBFamily.rhoTilesEntry (-1) (Or.inr rfl) i j
        have h2 := hrhoB_eq UPBFamily.rhoTilesEntry i j
        simp only [UPBFamily.rhoTilesC, Matrix.sub_apply, Rat.cast_neg, Rat.cast_one] at h1 h2 ⊢
        rw [h2, h1, ← Rat.cast_sub]; simpa using congr_arg (fun x : ℚ => (x : ℂ)) (htsos i j).2.2.2
  · ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rcases hs₁ with rfl | rfl
    · have h1 : ∀ j, Lchi UPBFamily.rhoTilesC (48829 / 51529) (realRank2Face 1) i j =
          ((LchiFaceQ UPBFamily.rhoTilesEntry 1 i j : ℚ) : ℂ) := fun j => by
        simpa [UPBFamily.rhoTilesC] using Lchi_realFace_eq_q UPBFamily.rhoTilesEntry 1 (Or.inl rfl) i j
      simp_rw [h1]
      have hv : ∀ j : Fin 3, (![(1 : ℂ), -1, 0] j) = ((tilesV0 j : ℚ) : ℂ) := by
        intro j; fin_cases j <;> simp [tilesV0]
      simp_rw [hv]
      have hz := congr_arg (fun x : ℚ => (x : ℂ)) (htk1 i)
      simpa [Rat.cast_sum, Rat.cast_mul] using hz
    · have h1 : ∀ j, Lchi UPBFamily.rhoTilesC (48829 / 51529) (realRank2Face (-1)) i j =
          ((LchiFaceQ UPBFamily.rhoTilesEntry (-1) i j : ℚ) : ℂ) := fun j => by
        simpa [UPBFamily.rhoTilesC] using Lchi_realFace_eq_q UPBFamily.rhoTilesEntry (-1) (Or.inr rfl) i j
      simp_rw [h1]
      have hv : ∀ j : Fin 3, (![(1 : ℂ), -1, 0] j) = ((tilesV0 j : ℚ) : ℂ) := by
        intro j; fin_cases j <;> simp [tilesV0]
      simp_rw [hv]
      have hz := congr_arg (fun x : ℚ => (x : ℂ)) (htk2 i)
      simpa [Rat.cast_sum, Rat.cast_mul] using hz
  · have hptA : ∀ a1 b1 a2 b2, (UPBFamily.rhoTilesEntry (a2, b1) (a1, b2) : ℝ) = (UPBFamily.rhoTilesEntry (a1, b1) (a2, b2) : ℝ) :=
      fun a1 b1 a2 b2 => by exact_mod_cast rhoTilesQ_ptA a1 b1 a2 b2
    simpa [UPBFamily.rhoTilesC] using Lchi_faceProj_eq_realRank2Face
      (Matrix.of fun p q => (UPBFamily.rhoTilesEntry p q : ℝ)) hptA (48829 / 51529) s₁ s₂ hs₂
  · rw [hrho14_eq]
    rcases hs₁ with rfl | rfl
    · exact mat3_psd_of_sos3Q (fun m => (huwt m).1) fun i j => by
        simpa [(husos i j).1] using Lchi_realFace_eq_q rhoUPB14Q 1 (Or.inl rfl) i j
    · exact mat3_psd_of_sos3Q (fun m => (huwt m).2.2.1) fun i j => by
        simpa [(husos i j).2.2.1] using Lchi_realFace_eq_q rhoUPB14Q (-1) (Or.inr rfl) i j
  · rw [hrho14_eq]
    rcases hs₁ with rfl | rfl
    · exact mat3_psd_of_sos3Q (fun m => (huwt m).2.1) fun i j => by
        have h1 := Lchi_realFace_eq_q rhoUPB14Q 1 (Or.inl rfl) i j
        have h2 := hrhoB_eq rhoUPB14Q i j
        simp only [Matrix.sub_apply, Rat.cast_one] at h1 ⊢
        rw [h2, h1, ← Rat.cast_sub]; simpa using congr_arg (fun x : ℚ => (x : ℂ)) (husos i j).2.1
    · exact mat3_psd_of_sos3Q (fun m => (huwt m).2.2.2) fun i j => by
        have h1 := Lchi_realFace_eq_q rhoUPB14Q (-1) (Or.inr rfl) i j
        have h2 := hrhoB_eq rhoUPB14Q i j
        simp only [Matrix.sub_apply, Rat.cast_neg, Rat.cast_one] at h1 ⊢
        rw [h2, h1, ← Rat.cast_sub]; simpa using congr_arg (fun x : ℚ => (x : ℂ)) (husos i j).2.2.2
  · rw [hrho14_eq]
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, mul_one, mul_zero, add_zero, Pi.zero_apply]
    rcases hs₁ with rfl | rfl
    · rw [show (1 : ℝ) = ((1 : ℚ) : ℝ) by norm_num, Lchi_realFace_eq_q rhoUPB14Q 1 (Or.inl rfl) i 0]
      simpa using congr_arg (fun x : ℚ => (x : ℂ)) (huk1 i)
    · rw [show (-1 : ℝ) = ((-1 : ℚ) : ℝ) by norm_num, Lchi_realFace_eq_q rhoUPB14Q (-1) (Or.inr rfl) i 0]
      simpa using congr_arg (fun x : ℚ => (x : ℂ)) (huk2 i)
  · rw [hrho14_eq]
    have hptA : ∀ a1 b1 a2 b2, (rhoUPB14Q (a2, b1) (a1, b2) : ℝ) = (rhoUPB14Q (a1, b1) (a2, b2) : ℝ) :=
      fun a1 b1 a2 b2 => by exact_mod_cast rhoUPB14Q_ptA a1 b1 a2 b2
    simpa using Lchi_faceProj_eq_realRank2Face
      (Matrix.of fun p q => (rhoUPB14Q p q : ℝ)) hptA (48829 / 51529) s₁ s₂ hs₂
  · rcases hs₁ with rfl | rfl
    · exact mat3_psd_of_sos3Q (fun m => (hiwt m).1) fun i j => by
        simpa [rhoIcoC, (hisos i j).1] using Lchi_realFace_eq_q rhoIcoQ 1 (Or.inl rfl) i j
    · exact mat3_psd_of_sos3Q (fun m => (hiwt m).2.2.1) fun i j => by
        simpa [rhoIcoC, (hisos i j).2.2.1] using Lchi_realFace_eq_q rhoIcoQ (-1) (Or.inr rfl) i j
  · rcases hs₁ with rfl | rfl
    · exact mat3_psd_of_sos3Q (fun m => (hiwt m).2.1) fun i j => by
        have h1 := Lchi_realFace_eq_q rhoIcoQ 1 (Or.inl rfl) i j
        have h2 := hrhoB_eq rhoIcoQ i j
        simp only [rhoIcoC, Matrix.sub_apply, Rat.cast_one] at h1 h2 ⊢
        rw [h2, h1, ← Rat.cast_sub]; simpa using congr_arg (fun x : ℚ => (x : ℂ)) (hisos i j).2.1
    · exact mat3_psd_of_sos3Q (fun m => (hiwt m).2.2.2) fun i j => by
        have h1 := Lchi_realFace_eq_q rhoIcoQ (-1) (Or.inr rfl) i j
        have h2 := hrhoB_eq rhoIcoQ i j
        simp only [rhoIcoC, Matrix.sub_apply, Rat.cast_neg, Rat.cast_one] at h1 h2 ⊢
        rw [h2, h1, ← Rat.cast_sub]; simpa using congr_arg (fun x : ℚ => (x : ℂ)) (hisos i j).2.2.2
  · ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, mul_one, mul_zero, add_zero, Pi.zero_apply]
    rcases hs₁ with rfl | rfl
    · rw [show rhoIcoC = Matrix.of fun p q => ((rhoIcoQ p q : ℚ) : ℂ) from rfl,
        show (1 : ℝ) = ((1 : ℚ) : ℝ) by norm_num, Lchi_realFace_eq_q rhoIcoQ 1 (Or.inl rfl) i 0]
      simpa using congr_arg (fun x : ℚ => (x : ℂ)) (hik1 i)
    · rw [show rhoIcoC = Matrix.of fun p q => ((rhoIcoQ p q : ℚ) : ℂ) from rfl,
        show (-1 : ℝ) = ((-1 : ℚ) : ℝ) by norm_num, Lchi_realFace_eq_q rhoIcoQ (-1) (Or.inr rfl) i 0]
      simpa using congr_arg (fun x : ℚ => (x : ℂ)) (hik2 i)
  · have hptA : ∀ a1 b1 a2 b2, (rhoIcoQ (a2, b1) (a1, b2) : ℝ) = (rhoIcoQ (a1, b1) (a2, b2) : ℝ) :=
      fun a1 b1 a2 b2 => by exact_mod_cast rhoIcoQ_ptA a1 b1 a2 b2
    simpa [rhoIcoC] using Lchi_faceProj_eq_realRank2Face
      (Matrix.of fun p q => (rhoIcoQ p q : ℝ)) hptA (48829 / 51529) s₁ s₂ hs₂

/-! #### Theorem 3 Unconditional Bidirectional 1-Copy Steering of `S_ico` -/

private def maskOfBools (b0 b1 b2 b3 b4 b5 : Bool) : Fin 64 :=
  ⟨b0.toNat + 2 * (b1.toNat + 2 * (b2.toNat + 2 * (b3.toNat + 2 * (b4.toNat + 2 * b5.toNat)))), by
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide⟩

private lemma maskHas_maskOfBools : ∀ (b0 b1 b2 b3 b4 b5 : Bool) (j : Fin 6),
    maskHas (maskOfBools b0 b1 b2 b3 b4 b5) j =
      match j with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 := by
  decide

private lemma finset_to_mask (S : Finset (Fin 6)) :
    ∃ mask : Fin 64, (∀ j : Fin 6, j ∈ S ↔ maskHas mask j = true) ∧ S.card = maskCard mask := by
  let m : Fin 64 := maskOfBools (decide ((0 : Fin 6) ∈ S)) (decide ((1 : Fin 6) ∈ S))
    (decide ((2 : Fin 6) ∈ S)) (decide ((3 : Fin 6) ∈ S))
    (decide ((4 : Fin 6) ∈ S)) (decide ((5 : Fin 6) ∈ S))
  have hmem : ∀ j : Fin 6, j ∈ S ↔ maskHas m j = true := by
    intro j
    rw [show m = maskOfBools _ _ _ _ _ _ from rfl, maskHas_maskOfBools]
    fin_cases j <;> simp
  refine ⟨m, hmem, ?_⟩
  simp only [maskCard]
  have hcard1 : S.card = (Finset.univ.filter (fun j : Fin 6 => maskHas m j = true)).card := by
    congr 1; ext j; simp [hmem]
  rw [hcard1, List.countP_eq_length_filter]
  have hnodup : (List.finRange 6).Nodup := List.nodup_finRange 6
  rw [← List.toFinset_card_of_nodup (hnodup.filter _)]
  congr 1
  ext j
  simp

private lemma foldl_mul_init (a : ℤ) (g : Fin 6 → ℤ) (l : List (Fin 6)) :
    l.foldl (fun p k => p * g k) a = a * l.foldl (fun p k => p * g k) 1 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, one_mul]
    rw [ih (a * g x), ih (g x), mul_assoc]

private lemma foldl_prod_excl_eq (g : Fin 6 → ℤ) (pred : Fin 6 → Bool) (j : Fin 6)
    (l : List (Fin 6)) (hnd : l.Nodup) (hmem : j ∈ l) (hp : pred j = true) :
    l.foldl (fun p k => if pred k && k != j then p * g k else p) 1 * g j =
    l.foldl (fun p k => if pred k then p * g k else p) 1 := by
  have hrew : ∀ (q : Fin 6 → Bool) (xs : List (Fin 6)) (a : ℤ),
      xs.foldl (fun p k => if q k then p * g k else p) a =
      xs.foldl (fun p k => p * (if q k then g k else 1)) a := by
    intro q xs a
    induction xs generalizing a with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons]
      by_cases hq : q x = true <;> simp [hq, ih]
  rw [hrew, hrew]
  induction l with
  | nil => simp at hmem
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons, one_mul]
    by_cases hxj : x = j
    · subst hxj
      simp only [hp, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [foldl_mul_init (g x)]
      have hsame : xs.foldl (fun p k => p * if (pred k && (k != x)) = true then g k else 1) 1 =
          xs.foldl (fun p k => p * if pred k = true then g k else 1) 1 := by
        have hgo : ∀ (a : ℤ) (ys : List (Fin 6)), x ∉ ys →
            ys.foldl (fun p k => p * if (pred k && (k != x)) = true then g k else 1) a =
            ys.foldl (fun p k => p * if pred k = true then g k else 1) a := by
          intro a ys hny
          induction ys generalizing a with
          | nil => rfl
          | cons y ys' ihy =>
            simp only [List.mem_cons, not_or] at hny
            have hne : (y != x) = true := bne_iff_ne.mpr (Ne.symm hny.1)
            simp only [List.foldl_cons, hne, Bool.and_true]
            exact ihy _ hny.2
        exact hgo 1 xs hnd.1
      rw [hsame, mul_comm]
    · have hj_xs : j ∈ xs := (List.mem_cons.mp hmem).resolve_left (Ne.symm hxj)
      have hne : (x != j) = true := bne_iff_ne.mpr hxj
      simp only [hne, Bool.and_true]
      rw [foldl_mul_init (if pred x = true then g x else 1),
          foldl_mul_init (if pred x = true then g x else 1), mul_assoc, ih hnd.2 hj_xs]

private lemma maskProd_factor (raysZ : Fin 6 → Fin 3 → ℤ) (mask : Fin 64) (j : Fin 6)
    (hj : maskHas mask j = true) :
    maskProdExclZ raysZ mask j * zNormSq3 (raysZ j) = maskProdNormZ raysZ mask :=
  foldl_prod_excl_eq (fun k => zNormSq3 (raysZ k)) (maskHas mask) j (List.finRange 6)
    (List.nodup_finRange 6) (List.mem_finRange j) hj

private lemma schur_subset_from_z (raysQ : Fin 6 → Fin 3 → ℚ) (raysZ : Fin 6 → Fin 3 → ℤ)
    (scQ : Fin 6 → ℚ)
    (hrel : ∀ j i, raysQ j i = scQ j * (raysZ j i : ℚ))
    (hsc : ∀ j, scQ j ≠ 0)
    (hnz : ∀ j : Fin 6, 0 < zNormSq3 (raysZ j))
    (hall : ∀ mask : Fin 64, schurCheckMaskZ raysZ mask = true)
    (S : Finset (Fin 6)) (M : LHSBounds.Mat3) (hM : M.PosSemidef) :
    ((S.card : ℝ) - 2) * (qform M psiIcoC / vecNormSq psiIcoC) ≤
      (lamMinIcoQ : ℝ) * ∑ j ∈ S, (qform M (fun i => (raysQ j i : ℂ)) / vecNormSq (fun i => (raysQ j i : ℂ))) := by
  by_cases hk : S.card < 3
  · have hle0 : ((S.card : ℝ) - 2) ≤ 0 := by
      have : S.card ≤ 2 := by omega
      exact_mod_cast (show (S.card : ℤ) - 2 ≤ 0 by omega)
    have hq_nonneg : 0 ≤ qform M psiIcoC / vecNormSq psiIcoC :=
      div_nonneg (psd_qform_nonneg hM _) (vecNormSq_nonneg _)
    have hlhs : ((S.card : ℝ) - 2) * (qform M psiIcoC / vecNormSq psiIcoC) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle0 hq_nonneg
    have hlam : (0 : ℝ) ≤ (lamMinIcoQ : ℝ) := by dsimp [lamMinIcoQ]; norm_num
    have hrhs : 0 ≤ (lamMinIcoQ : ℝ) * ∑ j ∈ S, (qform M (fun i => (raysQ j i : ℂ)) / vecNormSq (fun i => (raysQ j i : ℂ))) :=
      mul_nonneg hlam (Finset.sum_nonneg fun j _ => div_nonneg (psd_qform_nonneg hM _) (vecNormSq_nonneg _))
    linarith
  · push Not at hk
    obtain ⟨mask, hmem, hcard⟩ := finset_to_mask S
    have hchk := hall mask
    simp only [schurCheckMaskZ, ← hcard, Nat.not_lt.mpr hk, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, List.mem_finRange, true_implies] at hchk
    rcases hchk with ⟨⟨⟨⟨hDS_pos, hd_pos⟩, hmul⟩, hsym⟩, hbound⟩
    set DS : ℤ := maskProdNormZ raysZ mask
    set VZ : Fin 3 → Fin 3 → ℤ := matVSZ raysZ mask
    set dZ : ℤ := det3Z (VZ 0) (VZ 1) (VZ 2)
    set AZ : Fin 3 → Fin 3 → ℤ := adj3Z VZ
    set VC : LHSBounds.Mat3 := ∑ j ∈ S, projVec (fun i => (raysQ j i : ℂ))
    set ViC : LHSBounds.Mat3 := Matrix.of fun r c => ((DS : ℂ) * (AZ r c : ℂ)) / (dZ : ℂ)
    have hDS_ne : (DS : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hDS_pos
    have hd_ne : (dZ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hd_pos
    have hVC_eq : ∀ r c : Fin 3, VC r c = (VZ r c : ℂ) / (DS : ℂ) := by
      intro r c
      simp only [VC, VZ, matVSZ, Matrix.sum_apply, projVec, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, smul_eq_mul, Complex.star_def, map_ratCast, Int.cast_sum]
      rw [Finset.sum_div]
      simp_rw [Int.cast_ite, Int.cast_zero, ite_div, zero_div]
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun j => maskHas mask j = true) = S := by
        ext j; simp [hmem]
      rw [hfilt]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hmj : maskHas mask j = true := (hmem j).mp hj
      have hfac := maskProd_factor raysZ mask j hmj
      have hfacC : (maskProdExclZ raysZ mask j : ℂ) * (zNormSq3 (raysZ j) : ℂ) = (DS : ℂ) := by
        exact_mod_cast hfac
      have hnsC : (vecNormSq (fun i => (raysQ j i : ℂ)) : ℂ) =
          ((scQ j : ℂ) ^ 2) * (zNormSq3 (raysZ j) : ℂ) := by
        have hnsR : vecNormSq (fun i => (raysQ j i : ℂ)) = ((scQ j : ℝ) ^ 2) * (zNormSq3 (raysZ j) : ℝ) := by
          simp only [vecNormSq, Fin.sum_univ_three, hrel, zNormSq3, Complex.normSq_apply,
            Complex.ratCast_re, Complex.ratCast_im, mul_zero, add_zero]
          push_cast; ring
        rw [hnsR]; push_cast; ring
      have hscC : (scQ j : ℂ) ≠ 0 := by exact_mod_cast hsc j
      have hnzC : (zNormSq3 (raysZ j) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (hnz j)
      have hexcl_ne : (maskProdExclZ raysZ mask j : ℂ) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hfacC; exact hDS_ne hfacC.symm
      rw [hnsC, hrel j r, hrel j c]
      push_cast
      rw [← hfacC]
      field_simp [hscC, hnzC, hexcl_ne]
    have hV_psd : VC.PosSemidef := by
      refine Matrix.posSemidef_sum S fun j _ => ?_
      unfold projVec
      rw [← Complex.ofReal_inv]
      exact (Matrix.posSemidef_vecMulVec_self_star _).smul
        (Complex.zero_le_real.mpr (inv_nonneg.mpr (vecNormSq_nonneg _)))
    have hVi_H : ViC.IsHermitian := by
      ext r c
      simp only [ViC, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def,
        map_div₀, map_mul, map_intCast, hsym c r]
    have hVV : VC * ViC = 1 := by
      ext r c
      simp only [Matrix.mul_apply, hVC_eq, ViC, Matrix.of_apply, Matrix.one_apply]
      have hsum : (∑ t : Fin 3, ((VZ r t : ℂ) / (DS : ℂ)) * (((DS : ℂ) * (AZ t c : ℂ)) / (dZ : ℂ))) =
          ((∑ t : Fin 3, (VZ r t : ℂ) * (AZ t c : ℂ)) / (dZ : ℂ)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun t _ => ?_
        field_simp [hDS_ne, hd_ne]
      rw [hsum]
      have hmC : (∑ t : Fin 3, (VZ r t : ℂ) * (AZ t c : ℂ)) = if r = c then (dZ : ℂ) else 0 := by
        have h := congr_arg (fun x : ℤ => (x : ℂ)) (hmul r c)
        by_cases hrc : r = c <;> (simp only [hrc, ↓reduceIte, Int.cast_sum, Int.cast_mul, Int.cast_zero] at h ⊢; exact h)
      rw [hmC]
      by_cases hrc : r = c
      · simp [hrc, div_self hd_ne]
      · simp [hrc]
    have hψ_ne : psiIcoC ≠ 0 := by
      intro h0
      have := congr_fun h0 1
      simp [psiIcoC, psiIcoQ] at this
    have hq_eq : qform ViC psiIcoC / vecNormSq psiIcoC =
        ((DS : ℝ) * ((∑ r : Fin 3, ∑ c : Fin 3, psiIcoZ r * AZ r c * psiIcoZ c : ℤ) : ℝ)) / ((dZ : ℝ) * 2) := by
      have hns : vecNormSq psiIcoC = 2 := by
        simp [vecNormSq, Fin.sum_univ_three, psiIcoC, psiIcoQ, Complex.normSq_apply]; norm_num
      rw [hns, qform_eq_sum]
      simp only [ViC, psiIcoC, Matrix.of_apply, Complex.star_def, map_ratCast]
      have hre : ∀ r c : Fin 3,
          ((psiIcoQ r : ℂ) * (((DS : ℂ) * (AZ r c : ℂ)) / (dZ : ℂ)) * (psiIcoQ c : ℂ)).re =
          ((DS : ℝ) * ((psiIcoZ r * AZ r c * psiIcoZ c : ℤ) : ℝ)) / (dZ : ℝ) := by
        intro r c
        have hp : ∀ k : Fin 3, (psiIcoQ k : ℂ) = (psiIcoZ k : ℂ) := by
          intro k; fin_cases k <;> simp [psiIcoQ, psiIcoZ]
        rw [hp r, hp c]
        have : ((psiIcoZ r : ℂ) * (((DS : ℂ) * (AZ r c : ℂ)) / (dZ : ℂ)) * (psiIcoZ c : ℂ)) =
            ((((DS : ℝ) * ((psiIcoZ r * AZ r c * psiIcoZ c : ℤ) : ℝ)) / (dZ : ℝ) : ℝ) : ℂ) := by
          push_cast; ring
        rw [this, Complex.ofReal_re]
      simp_rw [hre, ← Finset.sum_div, ← Finset.mul_sum, Int.cast_sum]
      ring
    have hΛ_bound : ((S.card : ℝ) - 2) * (qform ViC psiIcoC / vecNormSq psiIcoC) ≤ (lamMinIcoQ : ℝ) := by
      rw [hq_eq]
      dsimp [lamMinIcoQ]
      push_cast
      have hdR : (0 : ℝ) < (dZ : ℝ) := by exact_mod_cast hd_pos
      have hbR : (((S.card : ℝ) - 2) * (DS : ℝ) * ((∑ r : Fin 3, ∑ c : Fin 3, psiIcoZ r * AZ r c * psiIcoZ c : ℤ) : ℝ) * 357357637) ≤
          3198151598 * (dZ : ℝ) * 2 := by
        exact_mod_cast hbound
      have hden : (0 : ℝ) < (dZ : ℝ) * 2 := by positivity
      rw [mul_div_assoc', div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 357357637)]
      push_cast at hbR
      linarith
    exact psd_lift_from_vec_bound (fun j i => (raysQ j i : ℂ)) psiIcoC (lamMinIcoQ : ℝ) S
      (fun x => schur_subset_criterion hV_psd hVi_H hVV psiIcoC hψ_ne hk hΛ_bound x) hM

/-- **Theorem 3 (A → B) Certified Subset Condition:** All 64 deterministic subsets satisfy the
exact Schur-complement bound for `S_ico` in direction `A → B` at `Λ_min = 3198151598/357357637`. -/
theorem sico_schur_all_subsets_AB (S : Finset (Fin 6)) (M : LHSBounds.Mat3) (hM : M.PosSemidef) :
    ((S.card : ℝ) - 2) * (qform M psiIcoC / vecNormSq psiIcoC) ≤
      (lamMinIcoQ : ℝ) * ∑ j ∈ S, (qform M (vIcoC j) / vecNormSq (vIcoC j)) :=
  schur_subset_from_z vIcoQ vIcoZ vIcoScQ vIcoQ_eq_sc vIcoScQ_ne (by decide) sico_schur_all_masks_AB S M hM

/-- **Theorem 3 (B → A) Certified Subset Condition:** All 64 deterministic subsets satisfy the
exact Schur-complement bound for `S_ico` in direction `B → A` at `Λ_min = 3198151598/357357637`. -/
theorem sico_schur_all_subsets_BA (S : Finset (Fin 6)) (M : LHSBounds.Mat3) (hM : M.PosSemidef) :
    ((S.card : ℝ) - 2) * (qform M psiIcoC / vecNormSq psiIcoC) ≤
      (lamMinIcoQ : ℝ) * ∑ j ∈ S, (qform M (uIcoC j) / vecNormSq (uIcoC j)) :=
  schur_subset_from_z uIcoQ uIcoZ uIcoScQ uIcoQ_eq_sc uIcoScQ_ne (by decide) sico_schur_all_masks_BA S M hM

end
end ConcreteSteeringAndFaces
