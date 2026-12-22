import LHSBounds
import Extendibility
import LinearShrinking
import UPBFamily
import ConcreteSteeringAndFaces
import ConcreteExtendibility
import NoisyIcoBridge
import BoundEntangledSteering

/-!
# 100% Public Theorem and Lemma Verification Audit (BoundEntangledSteering)

Author: Samuil Petkov.
Every public theorem and non-private lemma across all library modules is printed below
and must depend only on Lean standard foundations [propext, Classical.choice, Quot.sound].
-/

-- Module LHSBounds (23 declarations)
#print axioms LHSBounds.vecNormSq_nonneg
#print axioms LHSBounds.vecNormSq_eq_zero_iff
#print axioms LHSBounds.vecNormSq_pos
#print axioms LHSBounds.star_dot_self_eq_vecNormSq
#print axioms LHSBounds.star_mul_self_eq_normSq
#print axioms LHSBounds.star_dot_comm
#print axioms LHSBounds.qform_eq_sum
#print axioms LHSBounds.herm_dot_conj
#print axioms LHSBounds.psd_qform_nonneg
#print axioms LHSBounds.psd_dot_im_zero
#print axioms LHSBounds.psd_quad_zero_imp_mulVec_zero
#print axioms LHSBounds.three_indep_annihilate_zero
#print axioms LHSBounds.pointwise_lhs_two_bound
#print axioms LHSBounds.lhs_unweighted_operator_bound
#print axioms LHSBounds.lhs_weighted_from_unweighted
#print axioms LHSBounds.stochastic_convex_hull_bound
#print axioms LHSBounds.linear_6ray_lhs_nonpos
#print axioms LHSBounds.schur_subset_criterion
#print axioms LHSBounds.qform_projVec
#print axioms LHSBounds.psd_lift_from_vec_bound
#print axioms LHSBounds.maxMix9_witness_value
#print axioms LHSBounds.white_noise_steering_pos_iff
#print axioms LHSBounds.separable_lhs_nonpos

-- Module Extendibility (26 declarations)
#print axioms Extendibility.strictPD_imp_psd
#print axioms Extendibility.strictPD2Ext_imp_2Ext
#print axioms Extendibility.swapBB'_add
#print axioms Extendibility.swapBB'_smul
#print axioms Extendibility.swapBB'_one
#print axioms Extendibility.trB'_add
#print axioms Extendibility.trB'_smul
#print axioms Extendibility.trB'_one
#print axioms Extendibility.trB'_maxMix27
#print axioms Extendibility.swapBB'_maxMix27
#print axioms Extendibility.swapAB_whiteNoise9
#print axioms Extendibility.strict_2ext_convex_persistence
#print axioms Extendibility.bilateral_strict_2ext_convex_persistence
#print axioms Extendibility.strict_interior_ppt
#print axioms Extendibility.support_intersection_obstruction
#print axioms Extendibility.trace_mul_psd_nonneg
#print axioms Extendibility.separating_witness_sound
#print axioms Extendibility.not_2ext_of_witness
#print axioms Extendibility.two_ext_B_implies_two_setting_BA_lhs
#print axioms Extendibility.ger_psd_of_row_l1
#print axioms Extendibility.realMat_psd_of_gram_add_ger
#print axioms Extendibility.liftSym27_symm
#print axioms Extendibility.liftSym27_swapBB'
#print axioms Extendibility.liftSym27_trB'
#print axioms Extendibility.liftSym27_row_l1_le
#print axioms Extendibility.strictPD2Ext_of_symGram_residual

-- Module LinearShrinking (13 declarations)
#print axioms LinearShrinking.real_traceless_sym2x2_no_common_zero
#print axioms LinearShrinking.complex_traceless_sym2x2_unique_zeros
#print axioms LinearShrinking.rank1_real_shrinking_obstruction
#print axioms LinearShrinking.rank3_real_povm_counterexample
#print axioms LinearShrinking.rank3_spectral_refinement_negative
#print axioms LinearShrinking.real_ppt_antisymmetric_Fb_counterexample
#print axioms LinearShrinking.pythagorean_face_identity
#print axioms LinearShrinking.four_complex_face_average
#print axioms LinearShrinking.Lmap_eq_Lmap_re_of_ptA_real
#print axioms LinearShrinking.Lchi_faceProj_eq_realRank2Face
#print axioms LinearShrinking.real_rank2_face_average
#print axioms LinearShrinking.real_rank2_face_effect_bounds
#print axioms LinearShrinking.sosMat3_psd

-- Module UPBFamily (28 declarations)
#print axioms UPBFamily.rhoTilesEntry_eq_72
#print axioms UPBFamily.tiles_B_marginal_z
#print axioms UPBFamily.tiles_A_marginal_z
#print axioms UPBFamily.tiles_B_marginal_q
#print axioms UPBFamily.tiles_A_marginal_q
#print axioms UPBFamily.tiles_colBZ_swap
#print axioms UPBFamily.tiles_colAZ_swap
#print axioms UPBFamily.tiles_colB_swap
#print axioms UPBFamily.tiles_colA_swap
#print axioms UPBFamily.deltaR_eq_ite
#print axioms UPBFamily.rhoUPB_eq_num_div
#print axioms UPBFamily.rhoTilesC_state_props
#print axioms UPBFamily.rhoUPB_C_state_props
#print axioms UPBFamily.sosMat27_psd
#print axioms UPBFamily.sosMat27_swapBB'
#print axioms UPBFamily.sosMat27_trB'_entry
#print axioms UPBFamily.wtB_nonneg
#print axioms UPBFamily.wtA_nonneg
#print axioms UPBFamily.colB_swap
#print axioms UPBFamily.colA_swap
#print axioms UPBFamily.upb_B_marginal_real
#print axioms UPBFamily.upb_A_marginal_real
#print axioms UPBFamily.upb_family_bilateral_2ext
#print axioms UPBFamily.upb_family_minors_pos
#print axioms UPBFamily.upb_family_detG_pos
#print axioms UPBFamily.pyramid_upb_bilateral_2ext_and_detG
#print axioms UPBFamily.upb14_11_bilateral_2ext
#print axioms UPBFamily.tiles_bilateral_2ext

-- Module ConcreteSteeringAndFaces (23 declarations)
#print axioms ConcreteSteeringAndFaces.G120_inv_R120
#print axioms ConcreteSteeringAndFaces.rhoIcoQ_eq_filtered
#print axioms ConcreteSteeringAndFaces.rhoIcoQ_trace
#print axioms ConcreteSteeringAndFaces.rhoIcoQ_symm
#print axioms ConcreteSteeringAndFaces.rhoIcoQ_ptB
#print axioms ConcreteSteeringAndFaces.rhoIcoQ_ptA
#print axioms ConcreteSteeringAndFaces.rhoUPB14Q_ptA
#print axioms ConcreteSteeringAndFaces.rhoTilesQ_ptA
#print axioms ConcreteSteeringAndFaces.tiles_rank1_real_obstruction_data
#print axioms ConcreteSteeringAndFaces.upb14_11_rank1_real_obstruction_data
#print axioms ConcreteSteeringAndFaces.sico_rank1_real_obstruction_data
#print axioms ConcreteSteeringAndFaces.tiles_face_sos_q
#print axioms ConcreteSteeringAndFaces.upb14_face_sos_q
#print axioms ConcreteSteeringAndFaces.ico_face_sos_q
#print axioms ConcreteSteeringAndFaces.sico_kernel_rays_q
#print axioms ConcreteSteeringAndFaces.sico_general_position_q
#print axioms ConcreteSteeringAndFaces.sico_witness_enclosures_q
#print axioms ConcreteSteeringAndFaces.sico_schur_all_masks_AB
#print axioms ConcreteSteeringAndFaces.sico_schur_all_masks_BA
#print axioms ConcreteSteeringAndFaces.rhoIcoC_state_props
#print axioms ConcreteSteeringAndFaces.concrete_face_loophole_all_three_states
#print axioms ConcreteSteeringAndFaces.sico_schur_all_subsets_AB
#print axioms ConcreteSteeringAndFaces.sico_schur_all_subsets_BA

-- Module ConcreteExtendibility (16 declarations)
#print axioms ConcreteExtendibility.sico_det7_mod1009_B
#print axioms ConcreteExtendibility.sico_det7_mod1009_A
#print axioms ConcreteExtendibility.WB_symm_z
#print axioms ConcreteExtendibility.WA_symm_z
#print axioms ConcreteExtendibility.RWB_upper_z
#print axioms ConcreteExtendibility.RWA_upper_z
#print axioms ConcreteExtendibility.WB_ger_rows_ok
#print axioms ConcreteExtendibility.WA_ger_rows_ok
#print axioms ConcreteExtendibility.WB_traces_neg_z
#print axioms ConcreteExtendibility.WA_traces_neg_z
#print axioms ConcreteExtendibility.RXB_upper_z
#print axioms ConcreteExtendibility.RXA_upper_z
#print axioms ConcreteExtendibility.RXB_res_rows_ok
#print axioms ConcreteExtendibility.RXA_res_rows_ok
#print axioms ConcreteExtendibility.sico_and_7e10_not_2ext
#print axioms ConcreteExtendibility.sico_eps0_bilateral_strictPD_2ext

-- Module NoisyIcoBridge (7 declarations)
#print axioms NoisyIcoBridge.lamMinIco_bounds
#print axioms NoisyIcoBridge.lamMinIco_decimal_bounds
#print axioms NoisyIcoBridge.mod1009_witnesses_nonzero
#print axioms NoisyIcoBridge.boundary_8823_separation
#print axioms NoisyIcoBridge.window_interval_bounds
#print axioms NoisyIcoBridge.noisy_ico_window_theorem
#print axioms NoisyIcoBridge.sico_noisy_window_unconditional
