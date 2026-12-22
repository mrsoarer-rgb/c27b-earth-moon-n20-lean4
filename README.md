# Earth-Moon Biplanar $\chi \ge 10$ ($n = 20$) Structural Obstruction Theorems (`C_27b`) — Lean 4.35.0 Formalization

Standalone, zero-Mathlib Lean `v4.35.0` formalization of **54 pure graph-theory structural obstruction, graph-level reduction, and coloring theorems** on `FinGraph n` for **Case $I_3^-(17, 0)$ Branch 3 Buckets 1 and 2** from the companion Zenodo preprint on 10-chromatic biplanar graphs on $n = 20$ vertices (`C_27b`).

- **Author:** Reid Ryo Kawane (ORCID: [0009-0001-5616-7112](https://orcid.org/0009-0001-5616-7112))
- **Companion Zenodo Preprint & Dual-Solver Verification Archive:** [doi:10.5281/zenodo.25247767](https://doi.org/10.5281/zenodo.25247767)
- **License:** Apache-2.0

## Formalized Pure Graph-Theory Theorems (54 Targets, Zero Mathlib, Zero `sorry` in `PalomarSolution.lean`, Zero `native_decide`)

1. **Unconditional Vertex-Critical Obstructions & Graph Edge Splits (on `FinGraph n`):**
   - `no_dominated_vertex`, `no_deg_n_minus_2`, `branch3_no_universal_in_H`, `degIn_triple_drop`.
   - `min_deg_ge_of_vertex_critical`, `graph_induce_deg_eq`, `graph_triple_edge_split`, `graph_triple_edge_split17`, `graph_H_min_deg_8`.
2. **Branch 3 Bucket 1 (`t_univ(G) = 0`, `co-C_5`-homomorphism & Blowup Classification on `FinGraph 20` / `FinGraph 17`):**
   - Arithmetic/shape/degree-drop layer: `theorem_F_deg9_nonedge_clique`, `corollary_F2_type1`, `corollary_F2_type2A`, `corollary_F3_type2B`, `lemma_G1_color_shapes`, `lemma_G1_g_minus_vc_shapes`, `lemma_G2_part_pos`, `blowups_26_valid_and_distinct`, `lemma_G2_exact_26_blowups`, `lemma_G2_exhaustive_4_w_regimes`, `edge_range_71_to_81`, `theorem_G_branch3_bucket1_bridge`.
   - Graph-level integration layer: `coC5Hom_parts_sum_17`, `coC5Hom_pair_le_8` (deriving `n_r + n_{r+2} <= 8` from `CliqueFree9 H`), `coC5Hom_canon_mem_26`, `coC5Hom_edge_ge_min`, `bucket1_e79_eliminates_two_blowups` (eliminating `(1,4,4,4,4)` and `(2,4,3,4,4)` at `e(H) <= 79`), `bucket1_deg8_forbids_adj_Ubc`, `bucket1_complete_blowup_adj_d8_forbids_Ubc`, `bucket1_U_inter_sum_ge_5`, and `bucket1_graph_candidate_reduction` (wiring `FinGraph 20`/`17` + `IsCoC5Hom` + `CANON_26` + 4 `w`-regimes + `U`-intersection + degree-8 non-edge barriers into Pillars 1–3).
3. **Branch 3 Bucket 2 (`t_univ(G) = 0, alpha(H) = 3`, Top Edge Layers `e(H) in {79, 80}`):**
   - Arithmetic/table layer: `cascading_triple_deg_sum_bound`, `cascading_triple_pair_forcing`, `cascading_M_H_clique`, `cascading_e80_deg10_clique`, `cascading_e79_deg11_clique`, `cascading_e79_deg10_deg9_no_common_nonnbr`, `cascading_clique_I2_at_least_two`, `bucket2_I2_deg_profiles_e80`, `bucket2_I2_deg_profiles_e79`, `gallai_k8_exact_table`, `lemma_H2_gallai_peel_survivors`, `lemma_H2_r14_unique_join_has_apex`, `lemma_H3_r14_impossible`, `lemma_H3_r10_e80_impossible`, `lemma_H3_r10_e79_bounds`, `lemma_H3_r10_e79_eR5_exact_forces`, `lemma_H3_r10_e79_eR5_eight_colorable`.
   - Graph-level end-to-end layer: `graph_cascading_triple_deg_sum_bound` (deriving the `<= 25` ceiling at `e0 = 80` and `<= 26` ceiling at `e0 = 79` directly from `e(G) <= 108` and `e0`), `extraEdgeLB14_sound` (proved directly on `FinGraph 14`), `graph_gallai_peel_survivors` (yielding `r in {8, 10, 14}` from `HasGallaiK8LB`), `bucket2_r14_graph_eliminated` (deriving the `k1 = 1, n1 = 1` apex from `HasGallaiJoin14` and eliminating `r = 14`), `bucket2_r10_e80_graph_eliminated`, `bucket2_r10_e79_eR5_graph_eight_colorable` (constructive `Colorable H 8`), and `bucket2_r10_e79_eR6_eI2C12_graph_eight_colorable` (constructive `Colorable H 8` for the `e(R) = 6, e(I2, C) = 12` subcase via `12 > 9` pigeonhole).

## Honest Scope Boundary

This repository formally proves 54 pure graph-theory structural obstruction, blowup-classification, graph-level reduction, and `FinGraph 17` elimination/8-coloring theorems for Branch 3 Buckets 1 and 2. The following external hypotheses are explicitly stated as theorem arguments rather than proved from first principles inside Lean:

- Biplanarity facts: `edgeCount G <= 108` and `CliqueFree9 (induce G emb)` (thickness 2 / thickness(`K_9`) = 3).
- Maximum-degree bound `deg H v <= 14` in `bucket2_r14_graph_eliminated`.
- Cited Gallai (1963) / Kostochka–Yancey (2014) theorems, encoded explicitly as `HasGallaiK8LB` and `HasGallaiJoin14` over `GALLAI_TBL_8_14` / `kyLB`.
- Companion finite SAT/C99 search branches: Bucket 1 Pillars 1–3, lower edge layers, and remaining $r = 8$ / $(r = 10, e(R) = 6, e(I_2, C) = 13)$ cases (certified externally in [doi:10.5281/zenodo.25247767](https://doi.org/10.5281/zenodo.25247767)).

## Local Verification

```bash
cd lean
lake build PalomarChallenge PalomarSolution
lake comparator --config=comparator.json --paranoid
```
