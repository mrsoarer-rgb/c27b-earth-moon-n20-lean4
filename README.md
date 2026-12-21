# Earth-Moon Biplanar $\chi \ge 10$ ($n = 20$) Structural Obstruction Theorems (`C_27b`) — Lean 4.35.0 Formalization

Standalone, zero-Mathlib Lean `v4.35.0` formalization of **33 pure graph-theory structural obstruction theorems** on `FinGraph n` for **Case $I_3^-(17, 0)$ Branch 3 Buckets 1 and 2** from the companion Zenodo preprint on 10-chromatic biplanar graphs on $n = 20$ vertices (`C_27b`).

- **Author:** Reid Ryo Kawane (ORCID: [0009-0001-5616-7112](https://orcid.org/0009-0001-5616-7112))
- **Companion Zenodo Preprint & Dual-Solver Verification Archive:** [doi:10.5281/zenodo.25247767](https://doi.org/10.5281/zenodo.25247767)
- **License:** Apache-2.0

## Formalized Pure Graph-Theory Theorems (33 Targets, Zero Mathlib, Zero `sorry` in `PalomarSolution.lean`, Zero `native_decide`)

1. **Unconditional Vertex-Critical Obstructions (on `FinGraph n`):**
   - `no_dominated_vertex`, `no_deg_n_minus_2`, `branch3_no_universal_in_H`, `degIn_triple_drop`.
2. **Branch 3 Bucket 1 (`t_univ(G) = 0, alpha(H) = 2`):**
   - `theorem_F_deg9_nonedge_clique`, `corollary_F2_type1`, `corollary_F2_type2A`, `corollary_F3_type2B` (Corollary E1 degree-drop clique & clause barriers on `FinGraph 20`).
   - `lemma_G1_color_shapes`, `lemma_G1_g_minus_vc_shapes` (exhaustive 9-colorability shape bounds).
   - `lemma_G2_part_pos`, `blowups_26_valid_and_distinct`, `lemma_G2_exact_26_blowups`, `lemma_G2_exhaustive_4_w_regimes`, `edge_range_71_to_81`, `theorem_G_branch3_bucket1_bridge` (exact dihedral 26-blowup completeness + 4 `w`-regimes + master reduction bridge).
3. **Branch 3 Bucket 2 (`t_univ(G) = 0, alpha(H) = 3`, Top Edge Layers `e(H) in {79, 80}`):**
   - `cascading_triple_deg_sum_bound`, `cascading_triple_pair_forcing`, `cascading_M_H_clique`, `cascading_e80_deg10_clique`, `cascading_e79_deg11_clique`, `cascading_e79_deg10_deg9_no_common_nonnbr`, `cascading_clique_I2_at_least_two`, `bucket2_I2_deg_profiles_e80`, `bucket2_I2_deg_profiles_e79`.
   - `gallai_k8_exact_table`, `lemma_H2_gallai_peel_survivors`, `lemma_H2_r14_unique_join_has_apex` (encodes the recursive Gallai 1963 join recurrence + Kostochka-Yancey 2014 `kyLB` lower-bound formula as computational definitions; the cited external theorems themselves are not proved from first principles in Lean).
   - `lemma_H3_r14_impossible` (kills $r = 14$ on `FinGraph 17` under degree-sum ceiling `<= 26`, covering both $e = 79$ and $e = 80$), `lemma_H3_r10_e80_impossible`, `lemma_H3_r10_e79_bounds`, `lemma_H3_r10_e79_eR5_exact_forces`, and `lemma_H3_r10_e79_eR5_eight_colorable` (explicit constructive `Colorable H 8` witness on `FinGraph 17` under the forced structural hypotheses at $r = 10, e(R) = 5$).

## Honest Scope Boundary

This repository formally proves 33 pure graph-theory structural obstruction, blowup-classification, reduction-bridge, and `FinGraph 17` elimination/8-coloring theorems for Branch 3 Buckets 1 and 2. Biplanarity (thickness 2), `C_27b` itself, and the cited Gallai (1963) / Kostochka–Yancey (2014) lower-bound theorems (encoded via `kyLB` and `GALLAI_TBL_8_14`) are not formalized in Lean. The companion finite SAT/C99 search branches (Pillars 1–3 of Bucket 1, lower edge layers, and remaining $r = 8$ / $(r = 10, e(R) = 6)$ cases) are certified externally via dual-solver verification in the companion Zenodo archive ([doi:10.5281/zenodo.25247767](https://doi.org/10.5281/zenodo.25247767)).

## Local Verification

```bash
cd lean
lake build PalomarChallenge PalomarSolution
lake comparator --config=comparator.json --paranoid
```
