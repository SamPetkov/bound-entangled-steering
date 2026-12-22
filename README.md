# Exact 1-Copy Steering, Bilateral 2-Extendibility, and Linear-Shrinking Geometry of Bound-Entangled Two-Qutrit States

Samuil Petkov · Department of Physics, École normale supérieure, Université PSL · 21 December 2026

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Combined Lean module](lean/BoundEntangledSteering.lean) · [Axiom audit](lean/Audit.lean) · [Kernel replay](lean/procida_lean_replay.log)

The paper is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

Related paper · [Perfect Play with 68 Copies of a Bound-Entangled Two-Qutrit State](https://hexagonmath.org/2612.05293v1)

## Reading the result

The six-setting steering test and the two-setting extensions apply to the same noisy states. They do not decide Bell locality for arbitrary measurements.

## Overview and Scope

Positive-partial-transpose (PPT) entangled states have zero distillable entanglement ($E_D = 0$), yet can still exhibit Einstein–Podolsky–Rosen (EPR) steering and Bell nonlocality. A central open problem in quantum foundations asks whether there exists a finite-dimensional bound-entangled state $\rho$ ($E_D(\rho) = 0$) that admits a $1$-copy local-hidden-variable (LHV) model for all general local measurements (arbitrary finite POVMs), while some tensor power $\rho^{\otimes k}$ ($k \ge 2$) violates a two-party Bell inequality without communication, local filtering, or postselection.

**That full existential activation question remains open.** This repository establishes exact single-copy steering, symmetric $2$-extendibility, and linear-shrinking results on rank-$4$ two-qutrit PPT states built from $5$-cycle unextendible product bases (UPBs) and their locally filtered descendants:

- **Universal finite-ray LHS operator bound and linear steering witness (Theorems 1–2):** For any two-qutrit state with $K$ product kernel rays whose Bob rays lie in general position, every measure-theoretic $1$-copy local-hidden-state (LHS) model satisfies $\sum_j \Sigma_j \preceq 2\rho_B$ (which analytically implies all weighted generalizations), and a finite-penalty deterministic-subset inequality $W_{\mathrm{6ray}} \le 0$ obeys an exact white-noise interpolation law.
- **Bidirectional $1$-copy steering and non-$2$-extendibility of filtered states (Theorems 3–4):** On the locally filtered $68$-copy pseudo-telepathy state $S_{\mathrm{ico}}$ and a skew-filtered companion $S_{\mathrm{ico,skew}}$, $W_{\mathrm{6ray}} > 0$ certifies strict $1$-copy steering in both directions ($A \to B$ and $B \to A$), with exact optimal penalty $\Lambda_{\min} = \frac{3198151598}{357357637} \approx 8.949442$ (integer ceiling $9$) on $S_{\mathrm{ico}}$. Exact rational support-intersection rank contradictions ($6$ vs.\ $7$ and $9$ vs.\ $10$, modulo-$1009$ determinants $786$ and $602$) and separating witnesses further prove that $S_{\mathrm{ico}}$ is not $2$-extendible on either side, remaining non-$2$-extendible up to white noise $\epsilon = 7 \times 10^{-10}$.
- **Full-rank strictly PPT, bilaterally $2$-extendible, bidirectionally steerable window (Theorem 5):** Mixing $S_{\mathrm{ico}}$ with white noise restores strict positive-definite bilateral $2$-extendibility by $\epsilon_0 = 10^{-5}$. For every $\epsilon \in [10^{-5}, 8.8231883 \times 10^{-5})$ (with $\Lambda_{\min}$, or $[10^{-5}, 8.7736283 \times 10^{-5})$ with $\Lambda = 9$), $\rho_\epsilon = (1-\epsilon)S_{\mathrm{ico}} + \epsilon I_9/9$ is simultaneously full-rank strictly interior PPT, strictly interior bilaterally $2$-extendible (hence unsteerable for any two untrusted settings on either side and Bell-local whenever either party has at most two settings), bidirectionally $1$-copy steerable with six settings, and bound-entangled.
- **Linear-shrinking obstruction and simultaneous complex rank-1 / real rank-2 face loophole (Theorems 6–7):** On real PPT states with a product kernel ray and symmetric cross-blocks $F_b = F_b^{\mathsf{T}}$, no finite convex combination of real rank-$1$ effects can decompose $\Phi_\eta(P_{u_0})$ inside the positive domain of $L_{\chi(\eta)}$ for any $\eta \in (0,1)$. Two explicit counterexamples show that neither rank-$1$ nor $F_b = F_b^{\mathsf{T}}$ can be dropped. At exact rational $\eta^* = 48829/51529$ ($223^2 + 2 \cdot 30^2 = 227^2$), the face loophole is realized simultaneously by four complex rank-$1$ projectors and two real rank-$2$ effects $F_\pm = \operatorname{Re}(ww^\dagger)$ across $\mathrm{Tiles\_UPB}$, $\mathrm{UPB}_{14/11}$, and $S_{\mathrm{ico}}$.
- **Symbolic bilateral $2$-extendibility of unfiltered UPBs (Theorem 8):** For every $t > 0$, the continuous one-parameter $5$-cycle UPB family $\rho_{\mathrm{UPB}}(t)$ (covering both Pyramid and $\mathrm{UPB}_{14/11}$) and standard Bennett et al.\ $\mathrm{Tiles\_UPB}$ admit explicit $3$-term sum-of-squares bilateral $2$-extensions and satisfy $\det G(t) > 0$.

## Reproduce

### 1. Lean 4.31.0 formal verification

The Lean project includes the product-vector inequality, the filtered-state calculations and the construction of symmetric extensions. The archived replay covers 136 named declarations. The skew-filtered example uses the Python verifier.

To reproduce from `lean/`:

```text
cd lean
lake exe cache get
./run_on_procida.sh
```

To run the build, audits, and kernel checker step by step:

```text
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean Closure.lean
lake env leanchecker --verbose LHSBounds
lake env leanchecker --verbose Extendibility
lake env leanchecker --verbose LinearShrinking
lake env leanchecker --verbose UPBFamily
lake env leanchecker --verbose ConcreteSteeringAndFaces
lake env leanchecker --verbose ConcreteExtendibility
lake env leanchecker --verbose NoisyIcoBridge
lake env leanchecker --verbose BoundEntangledSteering
```

The verbatim clean-room replay log (including Lean version, pinned Mathlib revision, line counts, complete `#print axioms` output, constant-closure audit, `leanchecker` replay, and per-file SHA-256 digests of every Lean source, configuration, audit, and replay script) is archived in [lean/procida_lean_replay.log](lean/procida_lean_replay.log).

### 2. Independent zero-float exact rational verifier and negative controls

The Python standard-library verifier (`verification/verify_all_theorems.py`) uses zero `float` conversions and zero `assert` statements (raising `VerificationError` unconditionally under both normal and `-O` execution) and cross-checks all eight theorems (including the companion state $S_{\mathrm{ico,skew}}$ and the full certificates in `verification/orsi9_certificates.json`). The adversarial suite (`verification/test_negative_controls.py`) tests 17 corrupted/malformed inputs.

```text
python -B verification/verify_all_theorems.py
python -B -O verification/verify_all_theorems.py
python -B verification/test_negative_controls.py
python -B -O verification/test_negative_controls.py
```

Clean replay logs are stored in `verification/verify_normal.log`, `verification/verify_O.log`, `verification/controls_normal.log`, and `verification/controls_O.log`.

### 3. Figures, manuscript, and integrity manifest

To regenerate the vector figures and rebuild the manuscript (three passes of `pdflatex`):

```text
python -B paper/figures/make_figures.py
cd paper
pdflatex main.tex
pdflatex main.tex
pdflatex main.tex
```

To verify file integrity across the entire repository:

```text
sha256sum -c SHA256SUMS.txt
```

## Formal coverage

Start with [lean/BoundEntangledSteering.lean](lean/BoundEntangledSteering.lean) (top-level import aggregator), [lean/Audit.lean](lean/Audit.lean) (automated `#print axioms` audit), and [lean/Closure.lean](lean/Closure.lean) (transitive kernel constant closure).

| Paper result | Lean declarations | Module |
| --- | --- | --- |
| Theorem 1 (finite-ray LHS operator bound & weighted corollary) | `pointwise_lhs_two_bound`, `lhs_unweighted_operator_bound`, `lhs_weighted_from_unweighted` | [LHSBounds.lean](lean/LHSBounds.lean) |
| Theorem 2 (6-ray linear inequality, Schur lift, white-noise law, separability) | `stochastic_convex_hull_bound`, `linear_6ray_lhs_nonpos`, `schur_subset_criterion`, `psd_lift_from_vec_bound`, `maxMix9_witness_value`, `white_noise_steering_pos_iff`, `separable_lhs_nonpos` | [LHSBounds.lean](lean/LHSBounds.lean) |
| Theorem 3 (bidirectional 1-copy steering of $S_{\mathrm{ico}}$) | `rhoIcoC_state_props`, `sico_kernel_rays_q`, `sico_general_position_q`, `sico_witness_enclosures_q`, `sico_schur_all_subsets_AB`, `sico_schur_all_subsets_BA` | [ConcreteSteeringAndFaces.lean](lean/ConcreteSteeringAndFaces.lean) |
| Theorem 4 (non-2-extendibility of $S_{\mathrm{ico}}$ at $\epsilon = 0$ & $7\times 10^{-10}$, mod-1009 dets) | `support_intersection_obstruction`, `separating_witness_sound`, `not_2ext_of_witness`, `sico_det7_mod1009_B`, `sico_det7_mod1009_A`, `sico_and_7e10_not_2ext` | [Extendibility.lean](lean/Extendibility.lean) · [ConcreteExtendibility.lean](lean/ConcreteExtendibility.lean) |
| Theorem 5 (full-rank PPT, bilateral 2-ext., bidirectional steering window) | `strict_interior_ppt`, `bilateral_strict_2ext_convex_persistence`, `two_ext_B_implies_two_setting_BA_lhs`, `sico_eps0_bilateral_strictPD_2ext`, `boundary_8823_separation`, `sico_noisy_window_unconditional` | [Extendibility.lean](lean/Extendibility.lean) · [ConcreteExtendibility.lean](lean/ConcreteExtendibility.lean) · [NoisyIcoBridge.lean](lean/NoisyIcoBridge.lean) |
| Theorem 6 (rank-1 real obstruction, both counterexamples, exact determinants) | `rank1_real_shrinking_obstruction`, `rank3_real_povm_counterexample`, `rank3_spectral_refinement_negative`, `real_ppt_antisymmetric_Fb_counterexample`, `tiles_rank1_real_obstruction_data`, `upb14_11_rank1_real_obstruction_data`, `sico_rank1_real_obstruction_data` | [LinearShrinking.lean](lean/LinearShrinking.lean) · [ConcreteSteeringAndFaces.lean](lean/ConcreteSteeringAndFaces.lean) |
| Theorem 7 (complex rank-1 & real rank-2 face loophole at $\eta^* = 48829/51529$) | `complex_traceless_sym2x2_unique_zeros`, `pythagorean_face_identity`, `four_complex_face_average`, `Lchi_faceProj_eq_realRank2Face`, `real_rank2_face_effect_bounds`, `concrete_face_loophole_all_three_states` | [LinearShrinking.lean](lean/LinearShrinking.lean) · [ConcreteSteeringAndFaces.lean](lean/ConcreteSteeringAndFaces.lean) |
| Theorem 8 (continuous UPB family $t > 0$, Pyramid, $\mathrm{UPB}_{14/11}$, standard Tiles) | `rhoUPB_C_state_props`, `rhoTilesC_state_props`, `upb_family_bilateral_2ext`, `upb_family_minors_pos`, `upb_family_detG_pos`, `pyramid_upb_bilateral_2ext_and_detG`, `tiles_bilateral_2ext` | [UPBFamily.lean](lean/UPBFamily.lean) |

The companion skew-filtered state $S_{\mathrm{ico,skew}}$ (Theorems 3–4) and the full high-precision projection witnesses / exact $27\times 27$ $LDL^{\mathsf{T}}$ extensions in `verification/orsi9_certificates.json` are independently verified in [verification/verify_all_theorems.py](verification/verify_all_theorems.py).

## Package layout

- `paper/main.tex`, `paper/main.pdf`: manuscript source and compiled PDF.
- `paper/figures/`: vector PDF figures (`fig1_noisy_ico_window.pdf`, `fig2_upb_family_and_faces.pdf`) and generator script (`make_figures.py`).
- `paper/hexagon-source.zip`: self-contained submission archive containing the manuscript, figures, Lean formalization, replay log, and manifest.
- `lean/`: complete Lean 4.31.0 project (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `NOTICE.md`, 8 `.lean` library modules, `Audit.lean`, `Closure.lean`, `run_on_procida.sh`, `procida_lean_replay.log`).
- `verification/`: zero-float exact rational verifier (`verify_all_theorems.py`), certificates (`orsi9_certificates.json`), 17-check adversarial negative-control suite (`test_negative_controls.py`), and normal / `-O` replay logs.
- `CITATION.cff`, `LICENSE`, `SHA256SUMS.txt`: citation metadata, MIT license, and SHA-256 integrity manifest.

## Citation and rights

Please cite Samuil Petkov, *Exact 1-Copy Steering, Bilateral 2-Extendibility, and Linear-Shrinking Geometry of Bound-Entangled Two-Qutrit States* (2026); see [CITATION.cff](CITATION.cff).

The author used GPT-6.3 Astra and Gemini Neon 4 (xhigh) during research and preparation of the manuscript. Writing and review combined human and AI contributions.

Released under the [MIT License](LICENSE). External dependencies (including Mathlib v4.31.0 under Apache-2.0) retain their own licenses.
