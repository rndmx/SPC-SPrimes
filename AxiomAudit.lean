import SPrimes
import SEANAT
open SPrimes
#print axioms evPeriodic
#print axioms infinite_composite_of_not_rigid
#print axioms conjecture_iff_rigid
#print axioms fermatFn_isRigid
#print axioms fermat_of_rigid
#print axioms Expr.transfer
#print axioms recurring_prime_divisors
#print axioms recurring_prime_divisors_composite
#print axioms not_rigid_iff_certificate
#print axioms IsRigid.prime_factor_gt
#print axioms example_3_4_f93
#print axioms example_3_4_f332
#print axioms example_3_4_f223
#print axioms example_3_4_f952
#print axioms f93_prime
#print axioms depth_le_one
#print axioms depth_le_one_dvd
#print axioms prop_3_6
#print axioms prop_3_6_composite
#print axioms thm_4_1
#print axioms prime_dvd_Phi
#print axioms r_dvd_Phi_iff
#print axioms phiFn_isRigid
#print axioms thm_5_2
#print axioms fermat_dvd_example
#print axioms prop_5_3
#print axioms m_isRigid
#print axioms m_composite_of_pow
#print axioms prop_5_5
#print axioms thm_5_6
#print axioms thm_5_6_not_both
#print axioms lemma_5_7
#print axioms lemma_5_7_prime
#print axioms lemma_5_7_two_mul
#print axioms thm_5_8
#print axioms thm_5_8_not_both_prime
#print axioms lemma_6_1_powers
#print axioms lemma_6_1_index
#print axioms lemma_6_1_dvd
#print axioms thm_6_2_1a
#print axioms thm_6_2_1b
#print axioms thm_6_2_2a
#print axioms thm_6_2_2b
#print axioms thm_6_2_3
#print axioms thm_6_2_3_three
#print axioms thm_6_2_4
#print axioms thm_6_2_4_six
#print axioms cor_6_3_a
#print axioms cor_6_3_a'
#print axioms cor_6_3_b
#print axioms cor_6_3_c
#print axioms cor_6_3_d
#print axioms cor_6_3_d_fermat
#print axioms table1_phi5_1145
#print axioms table2_u
#print axioms table2_v
#print axioms table2_w
#print axioms table2_h
#print axioms table2_gf6
#print axioms table2_s23
#print axioms table2_p32
#print axioms table2_p33
#print axioms table2_p52
#print axioms prop_8_1
#print axioms prop_8_1_two_pow
#print axioms prop_8_1_two_pow_two_pow
#print axioms question_i
#print axioms phi5_aurifeuille
-- GapsDepth
#print axioms SPrimes.hasDepthLE_iff
#print axioms SPrimes.hasDepthLE_elevCount
#print axioms SPrimes.hasDepthLE_natLength
#print axioms SPrimes.poly_hasDepthLE_zero
#print axioms SPrimes.prop_2_2_i_of_depth
#print axioms SPrimes.exp_hasDepthLE_one
#print axioms SPrimes.prop_2_2_ii_of_depth
-- GapsConverse
#print axioms SPrimes.thm_5_1_maps_i
#print axioms SPrimes.thm_5_1_maps_ii
#print axioms SPrimes.thm_5_1_maps_iii
#print axioms SPrimes.six_pow_maps
#print axioms SPrimes.prop_5_9
#print axioms SPrimes.prop_5_9_iff
#print axioms SPrimes.two_pow_odd_mul_isRigid
#print axioms SPrimes.two_pow_two_pow_not_depth_one
#print axioms SPrimes.two_pow_two_pow_depth_two
-- GapsSec6
#print axioms SPrimes.lemma_6_1_converse
#print axioms SPrimes.lemma_6_1_criterion
#print axioms SPrimes.lemma_6_1_criterion_two
#print axioms SPrimes.pow_root_iff
#print axioms SPrimes.lemma_6_1_index_formula
#print axioms SPrimes.seven_dvd_of_mod_three_eq_one
#print axioms SPrimes.eq_seven_of_mod_three_eq_one
#print axioms SPrimes.six_cube_of_mod_three_eq_one
#print axioms SPrimes.thm_6_2_1_as_4_twelve
#print axioms SPrimes.thm_6_2_1_as_4_eighteen
#print axioms SPrimes.thm_6_2_1_as_4_twentyfour
#print axioms SPrimes.three_dvd_four_pow_add_one
#print axioms SPrimes.five_dvd_four_pow_add_one
#print axioms SPrimes.thm_6_2_2b_existence
#print axioms SPrimes.thm_6_2_2b_examples
#print axioms SPrimes.fixed_divisor_four_pow_add_one
-- GapsTables
#print axioms SPrimes.prime_of_factors_modEq
#print axioms SPrimes.prime_of_dvd_two_tower
#print axioms SPrimes.prime_of_dvd_phi
#print axioms SPrimes.table2_u_prime
#print axioms SPrimes.table2_v_prime
#print axioms SPrimes.table2_w_prime
#print axioms SPrimes.table2_h_prime
#print axioms SPrimes.table2_gf6_prime
#print axioms SPrimes.table2_s23_prime
#print axioms SPrimes.table2_p32_prime
#print axioms SPrimes.table2_p33_prime
#print axioms SPrimes.table2_p52_prime
#print axioms SPrimes.table1_u_prime
#print axioms SPrimes.table1_v_prime
#print axioms SPrimes.table1_w_prime
#print axioms SPrimes.table1_h_304606_prime
#print axioms SPrimes.table1_h_55181_prime
#print axioms SPrimes.table1_gf6_382443_prime
#print axioms SPrimes.table1_gf6_304604_prime
#print axioms SPrimes.table1_gf6_67941_prime
#print axioms SPrimes.table1_s23_382446_prime
#print axioms SPrimes.table1_s23_362762_prime
#print axioms SPrimes.table1_p32_prime
#print axioms SPrimes.table1_p33_prime
#print axioms SPrimes.table1_phi5_1145_prime
#print axioms SPrimes.below_u
#print axioms SPrimes.below_v
#print axioms SPrimes.below_w
#print axioms SPrimes.below_h
#print axioms SPrimes.below_gf6
#print axioms SPrimes.below_s23
#print axioms SPrimes.below_p32
#print axioms SPrimes.below_p33
#print axioms SPrimes.below_p52
-- GapsAurifeuille
#print axioms SPrimes.aurifeuille_gauss
#print axioms SPrimes.aurifeuille_general
#print axioms SPrimes.rem_6_4
#print axioms SPrimes.rem_6_4_not_prime
-- AroundProblemBasic
#print axioms SPrimes.infinite_composite_of_not_rigidMap
#print axioms SPrimes.isRigid_iff_isRigidMap
#print axioms SPrimes.exists_isOmega
#print axioms SPrimes.eq_omega_of_pow_eq_self
#print axioms SPrimes.omega_pow_sub_one
#print axioms SPrimes.eval_sub_omega_dvd
-- AroundProblemR
#print axioms SPrimes.prop_R
#print axioms SPrimes.prop_R_core
#print axioms SPrimes.tendsto_eval_pow
#print axioms SPrimes.prop_R_two_even
#print axioms SPrimes.prop_R_two_odd
#print axioms SPrimes.eq_X_pow_of_eval_one
#print axioms SPrimes.odd_base_not_rigidMap
#print axioms SPrimes.odd_base_not_rigid
#print axioms SPrimes.statementA_not_rigidMap
#print axioms SPrimes.statementA_of_infinite
#print axioms SPrimes.statementA_of_not_rigidMap
-- AroundProblemRcyc
#print axioms SPrimes.prop_Rcyc_a
#print axioms SPrimes.prop_Rcyc_b_one
#print axioms SPrimes.prop_Rcyc_b_dvd
#print axioms SPrimes.prop_Rcyc_c
#print axioms SPrimes.prop_Rcyc_c_dvd
#print axioms SPrimes.cyclotomic_prime_pow_eval
#print axioms SPrimes.phi6_three_isRigidMap
#print axioms SPrimes.rigid_iff_cyclotomic_of_A
-- AroundProblemBox
#print axioms SPrimes.checkCert_sound
#print axioms SPrimes.checkRow_sound
#print axioms SPrimes.survivor_rigid
#print axioms SPrimes.nonrigid_cyclotomic_dvd
#print axioms SPrimes.cycMap_three
-- AroundProblemBoxData
#print axioms SPrimes.box_main
#print axioms SPrimes.boxPolys_facts
#print axioms SPrimes.box_counts
-- AroundProblemFifteen
#print axioms SPrimes.fifteen_1
#print axioms SPrimes.fifteen_2
#print axioms SPrimes.fifteen_3
#print axioms SPrimes.fifteen_4
#print axioms SPrimes.fifteen_5
#print axioms SPrimes.fifteen_6
#print axioms SPrimes.fifteen_7
#print axioms SPrimes.fifteen_8
#print axioms SPrimes.fifteen_9
#print axioms SPrimes.fifteen_10
#print axioms SPrimes.fifteen_11
#print axioms SPrimes.fifteen_12
#print axioms SPrimes.fifteen_13
#print axioms SPrimes.fifteen_14
#print axioms SPrimes.fifteen_15
#print axioms SPrimes.fifteen_prime_factor_gt
-- AroundProblemKnuth
#print axioms SPrimes.knuthTower_eventually_const
#print axioms SPrimes.knuthTower_add_not_natural
#print axioms SPrimes.knuthTower_add_one_rigid
#print axioms SPrimes.knuth_nonrigid
#print axioms SPrimes.knuth_1619
#print axioms SPrimes.knuth_5501
-- DivisorsThick
#print axioms SPrimes.prop_thick
#print axioms SPrimes.thm_thick_a
#print axioms SPrimes.thm_thick_a_converse
#print axioms SPrimes.thm_thick_b
#print axioms SPrimes.thm_thick_b_divisors
#print axioms SPrimes.thm_thick_c
#print axioms SPrimes.thm_thick_c_aux
-- DivisorsCheckData
-- Divisors
#print axioms SPrimes.prop_div
#print axioms SPrimes.cor_div_a
#print axioms SPrimes.cor_div_b
#print axioms SPrimes.cor_div_c
#print axioms SPrimes.prop_euler
#print axioms SPrimes.ex_641
#print axioms SPrimes.prop_2adic
#print axioms SPrimes.cor_2adic
#print axioms SPrimes.two_three_not_dvd_fermat
-- DivisorsCheck
#print axioms SPrimes.ThickCheck.eOK_all
#print axioms SPrimes.thm_thick_d
-- DivisorsCor
#print axioms SPrimes.cor_thick_a
#print axioms SPrimes.cor_thick_b
#print axioms SPrimes.cor_thick_c
#print axioms SPrimes.rem_thick
#print axioms SPrimes.rem_thick_t_pos
#print axioms SPrimes.rem_thick_exception
#print axioms SPrimes.prop_tele
#print axioms SPrimes.prop_tele_b_not_value
#print axioms SPrimes.prop_tele_example
-- OrderZeta
#print axioms SPrimes.prop_zeta
-- OrderLiouville
#print axioms SPrimes.prop_liouville
#print axioms SPrimes.prop_liouville_examples
-- OrderDomination
#print axioms SPrimes.prop_order
-- InfinityIndex
#print axioms SPrimes.lem_index_a
#print axioms SPrimes.lem_index_b
#print axioms SPrimes.lem_index_c
#print axioms SPrimes.lem_index_d
#print axioms SPrimes.thm_index
#print axioms SPrimes.thm_index_period
#print axioms SPrimes.f_one_modEq_1806
#print axioms SPrimes.period_eq_lamL
#print axioms SPrimes.prop_optimal
#print axioms SPrimes.cor_gap
-- InfinityQuot
#print axioms SPrimes.prop_quot
#print axioms SPrimes.prop_quot_converse
#print axioms SPrimes.pair_index_period
#print axioms SPrimes.IsCongr.apply_natural
#print axioms SPrimes.thm_index_via_quot
#print axioms SPrimes.pairRel_refines_iff
#print axioms SPrimes.pairRel_inf
#print axioms SPrimes.cor_sharp
#print axioms SPrimes.cor_sharp_threshold
-- InfinityBoundary
#print axioms SPrimes.exists_unique_fhat
#print axioms SPrimes.fhat_continuous
#print axioms SPrimes.fhat_tendsto
#print axioms SPrimes.fhat_const
#print axioms SPrimes.zhat_isUnit_iff
#print axioms SPrimes.prop_bdry_a
#print axioms SPrimes.prop_bdry_a_padic
#print axioms SPrimes.prop_bdry_b
#print axioms SPrimes.prop_bdry_b_rigid
#print axioms SPrimes.prop_bdry_c
#print axioms SPrimes.prop_Kbdry_a
#print axioms SPrimes.prop_Kbdry_b_unit
#print axioms SPrimes.prop_Kbdry_b_r
#print axioms SPrimes.prop_Kbdry_rigid
-- InfinityBurnside
#print axioms SPrimes.prop_burnside
#print axioms SPrimes.prop_burnside_fn
#print axioms SPrimes.burnside_example
-- InfinityExamples
#print axioms SPrimes.iota_five
#print axioms SPrimes.iota_eleven
#print axioms SPrimes.carmichael_ten
#print axioms SPrimes.ex_eleven_v5
#print axioms SPrimes.ex_eleven_not_dvd
#print axioms SPrimes.ex_eleven_rigid
#print axioms SPrimes.ex_eleven_eleven_dvd
#print axioms SPrimes.ex_eleven_order
#print axioms SPrimes.ex_eleven_gap_sharp
#print axioms SPrimes.ex_eleven_mod_25
#print axioms SPrimes.IsRigid.lt_iota_of_dvd
#print axioms SPrimes.ex_six
-- InfinityFermat
#print axioms SPrimes.fermat_at_infinity
#print axioms SPrimes.npow_at_infinity
-- InfinityLimit
#print axioms SPrimes.compat_dichotomy
#print axioms SPrimes.famOf_bijective
#print axioms SPrimes.projLimitEquiv
#print axioms SPrimes.qpair_cofinal
-- LeftoverInfinityTop
#print axioms SPrimes.I_open_discrete_Zhat_closed
-- LeftoverBoxSet
#print axioms SPrimes.boxSetB_eq
#print axioms SPrimes.boxSetB_ncard
#print axioms SPrimes.box_main_B

-- Padic (Section 10, p-adic expansions)
#print axioms SPrimes.Padic.evHom
#print axioms SPrimes.Padic.continuous_ev
#print axioms SPrimes.Padic.eq_zero_of_ev_eq_zero
#print axioms SPrimes.Padic.tower_step
#print axioms SPrimes.Padic.thm_padic_exists
#print axioms SPrimes.Padic.thm_padic_unique
#print axioms SPrimes.Padic.thm_padic
#print axioms SPrimes.Padic.cor_padic_a_zero
#print axioms SPrimes.Padic.cor_padic_a_zero'
#print axioms SPrimes.Padic.cor_padic_a
#print axioms SPrimes.Padic.cor_padic_a_val
#print axioms SPrimes.Padic.exists_quot
#print axioms SPrimes.Padic.cor_padic_b

-- Extra (Knuth arrows of every order; Burnside via Z/p-sets)
#print axioms SPrimes.knuthArrow_eventually_const
#print axioms SPrimes.knuthArrow_at_one
#print axioms SPrimes.ZpSets.card_equivariant
#print axioms SPrimes.ZpSets.phi_maps
#print axioms SPrimes.ZpSets.zpEval_tau_phi
#print axioms SPrimes.ZpSets.zpEval_tau
#print axioms SPrimes.prop_burnside_Zp

-- Factorization (Section 9, on top of Natfunbasis)
#print axioms SPrimes.Factorization.lem_var
#print axioms SPrimes.Factorization.prop_nonunique
#print axioms SPrimes.Factorization.nf_fermatComp_irreducible
#print axioms SPrimes.Factorization.thm_Fprime
#print axioms SPrimes.Factorization.nf_two_pow
#print axioms SPrimes.Factorization.rem_fact_a
#print axioms SPrimes.Factorization.rem_fact_b
#print axioms SPrimes.Factorization.fermat_dvd_fB
#print axioms SPrimes.Factorization.nf_fermat
#print axioms SPrimes.Factorization.rem_fact_c
#print axioms SPrimes.Factorization.rem_fact_d
#print axioms SPrimes.Factorization.rem_fact_d_values

-- SEANAT (Section 14, spectrum)
#print axioms SEANAT.spectrum_injective
