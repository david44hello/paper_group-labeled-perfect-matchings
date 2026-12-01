# Audit

Written by `scripts/audit.py` from Lean's answers to `#print axioms`.

| Claim | Place in the paper | Status | Lean theorems |
| --- | --- | --- | --- |
| each even cycle is a two-way switch | Section 1 | PROVED | `GroupMatching.sec_1_cycle_matchings` |
| C_p as semidirect products | Section 1.1 | PROVED | `GroupMatching.sec_1_cp_semidirect` |
| abelian groups lie in C_p | Section 1.1 | PROVED | `GroupMatching.sec_1_abelian_mem_cp` |
| p-groups lie in C_p | Section 1.1 | PROVED | `GroupMatching.sec_1_pgroup_mem_cp` |
| S_3 in C_3 | Section 1.1, Table 1 | PROVED | `GroupMatching.ex_s3` |
| A_4 in C_2 | Section 1.1, Table 1 | PROVED | `GroupMatching.ex_a4` |
| SL(2,3) in C_2 | Section 1.1, Table 1 | PROVED | `GroupMatching.ex_sl23` |
| D_{2p^a} in C_p | Section 1.1 | PROVED | `GroupMatching.ex_dihedral_odd` |
| D_8 and Q_8 in Q_4 | Section 1.1, Table 1 | PROVED | `GroupMatching.ex_d8_q8` |
| H_3(F_p) in C_p, not in Q_4 | Section 1.1, Table 1 | PROVED | `GroupMatching.ex_heisenberg`, `GroupMatching.ex_heisenberg_not_q4` |
| one prime for a non-abelian group | Section 1.1 | PROVED | `GroupMatching.sec_1_unique_prime` |
| derived group of exponent 2 in Q_4 | Section 1.1 | PROVED | `GroupMatching.sec_1_q4_commutators` |
| extraspecial and central products in Q_4 | Section 1.1 | PROVED | `GroupMatching.ex_extraspecial`, `GroupMatching.ex_extraspecial_witness`, `GroupMatching.ex_central_products` |
| exactly one of three classes | Theorem 1.1 | PROVED | `GroupMatching.thm_1_1_three_classes` |
| NC^2 and P bounds | Theorem 1.1(I) | not formalized: no computational complexity in Lean's library | none |
| NC^2 and P bounds | Theorem 1.1(II)(a) | not formalized: no computational complexity in Lean's library | none |
| Mod_l P hardness, query counts | Theorem 1.1(II)(b) | not formalized: no computational complexity in Lean's library | none |
| hardness for every modulus | Theorem 1.1(III) | not formalized: no computational complexity in Lean's library | none |
| the conditional if-and-only-if | Theorem 1.1 | not formalized: no computational complexity in Lean's library | none |
| S_4, S_3xA_4, Q_8xS_3 in Class III | Section 1, Table 1 | PROVED | `GroupMatching.ex_class_III` |
| non-solvable groups in Class III | Table 1 | PROVED | `GroupMatching.ex_nonsolvable` |
| the two order-72 groups; Q_8, D_8 in GL(2,3); smallest faithful | Theorem 1.2, Table 1 | PROVED | `GroupMatching.ex_q8_d8_gl23`, `GroupMatching.ex_order_72`, `GroupMatching.ex_order_72_smallest`, `GroupMatching.ex_order_72_faithful_iff` |
| D_24, Dic_6, Q_8xS_3 nilpotent-by-abelian | Table 1 | PROVED | `GroupMatching.ex_nilpotent_by_abelian` |
| Fitting length 3 of S_4 | Table 1 | PROVED | `GroupMatching.ex_fitting_s4` |
| PSL(2,r) with r >= 4 and PSL(3,3) are not solvable, Class III | Table 1, Figure 4 | PROVED | `GroupMatching.ex_psl2`, `GroupMatching.ex_psl33` |
| the Suzuki groups are not solvable | Table 1, Figure 4 | not formalized: Lean's library has no Suzuki groups | none |
| nested classes, each inclusion strict | Figure 4 | PROVED | `GroupMatching.fig_4_q4_mem_c2`, `GroupMatching.fig_4_cp_nilpotent_by_abelian`, `GroupMatching.fig_4_strict` |
| abelian products ignore the order | Section 2.1 | PROVED | `GroupMatching.sec_2_1_abelian_product` |
| character formula | Section 2.1 | PROVED | `GroupMatching.sec_2_1_characters` |
| Pfaffian equals the signed matching sum | Sections 2.1, 2.2 | PROVED GIVEN a Pfaffian orientation | `GroupMatching.sec_2_pfaffian`, `GroupMatching.sec_2_pfaffian_witness` |
| Galois-ring expansion of the indicator | Lemma 2.1 | PROVED | `GroupMatching.lem_2_1` |
| augmentation ideal is nilpotent | Lemma 2.1 (proof) | PROVED | `GroupMatching.sec_2_augmentation_nilpotent`, `GroupMatching.sec_2_augmentation_index` |
| count as a sum of Hafnians | Section 2.2 | PROVED | `GroupMatching.thm_1_1_IIa_formula`, `GroupMatching.thm_1_1_IIa_hafnian` |
| Galluccio-Loebl identity on surfaces | Section 2.2 | not formalized: no planarity, genus or treewidth in Lean's library | none |
| recovering the value modulo 2^e | Section 2.2 | PROVED | `GroupMatching.sec_2_genus_lift` |
| parallel dynamic programme on bounded treewidth | Section 2 | not formalized: no planarity, genus or treewidth in Lean's library | none |
| circuits to positive 1-in-3 clauses | Lemma 3.1 | PROVED | `GroupMatching.lem_3_1_clauses_distinct`, `GroupMatching.lem_3_1_parsimonious` |
| independent sets modulo l | Lemma 3.1 | PROVED | `GroupMatching.lem_3_1_independent_sets` |
| fan-cycle matchings | Lemma 3.2(a) | PROVED | `GroupMatching.lem_3_2_a`, `GroupMatching.lem_3_2_a_bipartite` |
| theta graph matchings | Lemma 3.2(b) | PROVED | `GroupMatching.lem_3_2_b`, `GroupMatching.lem_3_2_b_bipartite` |
| word compilation | Lemma 3.2(c) | PROVED | `GroupMatching.lem_3_2_c`, `GroupMatching.lem_3_2_c_theta`, `GroupMatching.lem_3_2_c_bipartite` |
| the gadgets and the built graphs are planar, outerplanar, of treewidth at most 2 | Lemma 3.2(a)-(c), Theorem 1.3(c) | not formalized: no planarity, genus or treewidth in Lean's library | none |
| the nilpotent case reduces to the p-part | Section 3.2 | PROVED | `GroupMatching.sec_3_2_nilpotent_case` |
| elements and functional exist | Subcase II-A | PROVED | `GroupMatching.subcase_II_A_elements_two`, `GroupMatching.subcase_II_A_elements_odd` |
| conjugate word identity | Subcase II-A | PROVED | `GroupMatching.subcase_II_A_conjugates` |
| independent-set identity | Subcase II-A, p=2 | PROVED | `GroupMatching.subcase_II_A_two_independent` |
| commutator word identity | Subcase II-A, p odd | PROVED | `GroupMatching.subcase_II_A_commutators` |
| a central commutator of order p | Subcase II-B | PROVED | `GroupMatching.subcase_II_B_commutator` |
| gadget identities modulo l | Subcase II-B | PROVED | `GroupMatching.subcase_II_B_odd`, `GroupMatching.subcase_II_B_two`, `GroupMatching.subcase_II_B_odd_graph` |
| two active primes | Lemma 3.3 | PROVED | `GroupMatching.lem_3_3`, `GroupMatching.thm_1_1_III_not_pgroup` |
| an active prime other than l | Theorem 1.1(III) | PROVED | `GroupMatching.thm_1_1_III_active_prime` |
| when the semidirect product is in Class III | Theorem 1.2 | PROVED | `GroupMatching.thm_1_2_class_III` |
| Mod_p P hardness | Theorem 1.2(a) | not formalized: no computational complexity in Lean's library | none |
| squares are central | Section 4 | PROVED | `GroupMatching.sec_4_squares_central` |
| the formula modulo p | Theorem 1.2(b) | PROVED | `GroupMatching.thm_1_2_b_formula` |
| normal form of prefix products | Section 4, step 2 | PROVED | `GroupMatching.sec_4_normal_form` |
| quadratic Gauss sum over F_2 | Section 4, step 3 | PROVED | `GroupMatching.sec_4_dickson` |
| running time | Theorem 1.2(b) | not formalized: no computational complexity in Lean's library | none |
| subquotient closure | Lemma 5.1 | PROVED | `GroupMatching.lem_5_1` |
| degree 2 reduces to disjoint even cycles | Section 5.1 | PROVED | `GroupMatching.sec_5_1_degree_two` |
| three elimination identities | Lemma 5.2 | PROVED | `GroupMatching.lem_5_2_case_odd`, `GroupMatching.lem_5_2_case_edge`, `GroupMatching.lem_5_2_case_linear` |
| the sums are at most 2^k in absolute value | Lemma 5.2 (proof) | PROVED | `GroupMatching.lem_5_2_bound` |
| operation count | Lemma 5.2 | not formalized: no computational complexity in Lean's library | none |
| the formula for Q_4 | Theorem 1.3(a) | PROVED | `GroupMatching.thm_1_3_a_formula` |
| the count-vector program for abelian labels | Theorem 1.3(a) | PROVED | `GroupMatching.thm_1_3_a_abelian_program` |
| operation counts | Theorem 1.3(a) | not formalized: no computational complexity in Lean's library | none |
| NC^2, #P and Mod_l P clauses | Theorem 1.3 | not formalized: no computational complexity in Lean's library | none |
| non-nilpotent groups have a section | Proposition 5.3 (proof) | PROVED | `GroupMatching.prop_5_3_section` |
| u0 and the ten letters | Proposition 5.3 | PROVED | `GroupMatching.prop_5_3_u0`, `GroupMatching.prop_5_3_block`, `GroupMatching.prop_5_3_characters` |
| independent-set identity | Proposition 5.3, p=2 | PROVED | `GroupMatching.prop_5_3_two` |
| interpolation identity | Proposition 5.3, p odd | PROVED | `GroupMatching.prop_5_3_odd_exact`, `GroupMatching.prop_5_3_points` |
| parity identity | Proposition 5.3, p odd | PROVED | `GroupMatching.prop_5_3_parity` |
| odd section in a non-solvable group | Proposition 5.3(b) | PROVED | `GroupMatching.prop_5_3_odd_section` |
| section at 2 in a non-solvable group | Proposition 5.3(b) | PROVED GIVEN Feit-Thompson theorem | `GroupMatching.prop_5_3_even_section` |
| minimal simple subquotient and the five families | Proposition 5.3(b) | not proved yet | none |
| linear size, union of cycles | Theorem 1.3(b) | PROVED | `GroupMatching.lem_3_2_c_size`, `GroupMatching.lem_3_2_c_two_regular` |
| the three cases are exhaustive | Theorem 1.3(a) | PROVED | `GroupMatching.thm_1_3_walls_exhaustive` |
| Ising identity, distinct points | Theorem 1.3(a) Case 1 | PROVED | `GroupMatching.wall_one`, `GroupMatching.prop_5_3_points` |
| Ising identity, character, distinct points | Theorem 1.3(a) Case 2 | PROVED | `GroupMatching.wall_two`, `GroupMatching.wall_two_points`, `GroupMatching.wall_two_character` |
| independent-set identity | Theorem 1.3(a) Case 3 | PROVED | `GroupMatching.wall_three` |
| O_10 and its matchings | Theorem 1.3(c) | PROVED | `GroupMatching.thm_1_3_c_o10`, `GroupMatching.thm_1_3_c_o10_bipartite` |
| Ising identity, on the printed graph | Theorem 1.3(c) | PROVED | `GroupMatching.thm_1_3_c_ising`, `GroupMatching.thm_1_3_c_graph` |
| an extra copy of O_10 multiplies the count by 3 | Theorem 1.3(c) | PROVED | `GroupMatching.thm_1_3_c_append_o10` |
| five bits cover S_4 | Section 6 | PROVED | `GroupMatching.sec_6_s4_surjective` |
| F_p[G]/rad commutative exactly for C_p | Introduction | PROVED | `GroupMatching.sec_1_cp_radical` |
| D_24 and Dic_6: Class III and in the family | Theorem 1.2 | PROVED | `GroupMatching.ex_order_24_class_III`, `GroupMatching.ex_order_24_family` |
| D_24 is a semidirect product of Z_3 by D_8, Dic_6 of Z_3 by Q_8, the actions not faithful | Theorem 1.2 | PROVED | `GroupMatching.thm_1_2_order_24_complements` |
| in D_24 = Z_3 : D_8 the kernel of the action is Z_4 | Theorem 1.2 | PROVED | `GroupMatching.thm_1_2_order_24_kernel` |
| (Z_6 x Z_2) : Z_2 = Z_3 : D_8 with kernel Z_2^2: Class III, nilpotent-by-abelian, in the family, a third group | Theorem 1.2 | PROVED | `GroupMatching.thm_1_2_order_24_third` |
| forced path edges move into an even cycle by subdividing one edge | Section 5.1 | not proved yet | none |
| S_3 mod 2 is parity-P-hard, so S_3 mod 5 is the smallest case left open | Discussion | not formalized: no computational complexity in Lean's library | none |
| smallest Class III order is 24 | Theorem 1.1 | PROVED | `GroupMatching.ex_min_order_class_III` |
| S_4 and S_3 x A_4 have sections at 2 and at 3 | Section 6 | PROVED | `GroupMatching.sec_6_two_sections` |
| lower bound under the Exponential Time Hypothesis | Section 6 | not formalized: no computational complexity in Lean's library | none |
| Mod_l P completeness of the two source problems | Lemma 3.1 | not formalized: no computational complexity in Lean's library | none |
| compilation in polynomial time | Lemma 3.2(c) | not formalized: no computational complexity in Lean's library | none |
| a constant number of non-adaptive queries | Lemma 5.1 | not formalized: no computational complexity in Lean's library | none |
| #P hardness | Proposition 5.3(a) | not formalized: no computational complexity in Lean's library | none |
| Mod_l P hardness for non-solvable groups | Proposition 5.3(b) | not formalized: no computational complexity in Lean's library | none |
| with a polygonal embedding the genus bounds improve to NC | Discussion | not formalized: no computational complexity in Lean's library | none |
| on 2-regular outerplanar graphs the decision problem is program satisfiability | Introduction, Discussion | PROVED | `GroupMatching.sec_1_programs` |
| deterministic polynomial time in the abelian-quotient case | Discussion | not formalized: no computational complexity in Lean's library | none |
| list satisfiability compiles into theta graphs | Remark 1.7 (expanded version) | PROVED | `GroupMatching.rem_1_7_theta` |
| deterministic NC^3 decision in the abelian-quotient case | Remark 1.7 (expanded version) | not formalized: no computational complexity in Lean's library | none |
