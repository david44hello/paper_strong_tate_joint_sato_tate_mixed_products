# Kernel axiom audit

Lean reported dependencies for 67 distinct declarations in 67 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `MixedSatoTate.abel_partial_summation_prime_bound` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.arrow_path_block_eq_stmt` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.arrow_path_block_pow_eq_stmt` | 59 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.ball_volume_domination_contradiction` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.center_fixed_by_embedding` | 42 | None |
| `MixedSatoTate.central_scalar_invariance` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.cocycle_kill_gives_hom` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.compact_odd_weight_fixed_zero_stmt` | 57 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.compact_subrep_extends_to_global_stmt` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.conditional_haar_continuous_limit` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.conditional_haar_limit` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.crossing_identity` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.crossing_identity_pow_stmt` | 60 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.cycle_tensor_trace` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.det_twist_hom` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.dirichlet_log_locally_uniform_of_prime_bound` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.domination_from_prime_averages_stmt` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.euler_log_partial_holomorphic` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.even_weight_compact_fixed_eq_global_stmt` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.finite_group_conj_indicator_char_expansion_stmt` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.galois_averaging_descent` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.goursat_product_simple_surjective_stmt` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.hodge_group_product_splitting` | 27 | `propext` |
| `MixedSatoTate.holomorphic_nonvanishing_exp_of_locally_uniform` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.ind_compl_fixed_free` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.ind_compl_unitary_continuous` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.isotypic_hom_equivariant_stmt` | 64 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.kunneth_product_invariants` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.lem_2_1` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.lem_2_1_simple_and_center` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.lem_5_1` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.lem_6_1` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.multiplicity_residual_char_hom_and_finite_image_stmt` | 63 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.non_vacuity_joint_consistency` | 67 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.non_vacuity_mixed_models` | 68 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.normal_subgroup_simple_product_coord_kernel_stmt` | 65 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.odd_weight_fixed_zero` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.orbit_induced_sum_reindex` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.orbit_sum_trace_compl_stmt` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.perfect_central_cover_product_surjective_stmt` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.pole_order_of_holomorphic_unit_mul_zeta_pow` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.prop_4_1` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.prop_4_2` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.prop_4_2_specialization_comparison` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.prop_5_2` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.quadratic_embedding_rank_le_4` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.rosati_no_quaternion_factor` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.scalar_nontriv_fixed_zero_stmt` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.schur_eval_and_induced_equiv_stmt` | 66 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.schur_multiplicity_twist_unique_stmt` | 58 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.semisimple_finite_index_descent_stmt` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.so3_diagonal_graph_self_normalizing` | 31 | `Quot.sound`, `propext` |
| `MixedSatoTate.subdirect_simple_diagonal_blocks_stmt` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.swap_tensor_trace_even` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.swap_tensor_trace_odd` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.symmetric_pairing_of_alternating` | 43 | `propext` |
| `MixedSatoTate.tensor_fixed_zero_of_left_fixed_free_stmt` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.thm_1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.thm_1_2` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.thm_1_3` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.thm_3_1` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.thm_3_1_marked_family_conditions` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.trace_ind_compl` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.unique_block_support` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.weighted_power_sum_decomp` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.witness_same_plane_one_ideal` | 62 | `Classical.choice`, `Quot.sound`, `propext` |
| `MixedSatoTate.witness_zero_slots_implies_abelian_cohom` | 61 | `Classical.choice`, `Quot.sound`, `propext` |
