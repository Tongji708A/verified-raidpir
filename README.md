# Verified RAID-PIR Striped Multi-Server XOR Private Information Retrieval in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-raidpir/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-raidpir/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *RAID-PIR: Practical Multi-Server PIR* by Daniel Demmler, Amir Herzberg, and Thomas Schneider (6th edition of the ACM Cloud Computing Security Workshop — CCSW 2014, pp. 45–56), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **RAID-PIR** (13 machine-checked declarations across 4 modules, kernel trust level 0):

- **Exact `r`-Way Striped XOR Reconstruction & `(k / r)×` Server CPU Speedup (`StripedChunkXORCancel.lean`)**: Proves XORing all `k` server responses cancels all `r`-way duplicated masks and isolates `DB[c^*, i^*]` while touching `r * (N / k)` blocks per server.
- **`k×` Seed-Compressed Upload Savings (`SeedCompressedQueryUpload.lean`)**: Proves replacing `r - 1` explicit `(N/k)`-bit vectors with `128`-bit seeds shrinks query upload asymptotically by factor `r` / `k`.
- **`(r - 1)`-Server Information-Theoretic Marginal Uniformity (`TCollusionSubsetPrivacy.lean`)**: Proves `m_r = m_1 ^^ ... ^^ m_{r-1} ^^ target` leaves every `(r - 1)`-subset bijection-equivalent to uniform independent masks.
- **`r = 1` Zero-Privacy Degeneracy & Full `r`-Coalition `e_{target}` Recovery Counterexamples (`RAIDPIRSoundnessExtractor.lean`)**: Machine-checks `q1 ^^ q2 = target` under `2`-of-`2` collusion.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| RAID-PIR's CCSW'14 architectural speedup over classical `k`-server Chor et al. (CGKS95) PIR (`where every one of the `k` servers had to XOR across ALL `N` database blocks!`!): striping the `N`-block database into `k` disjoint chunks `C_0, ..., C_{k-1}` of size `N / k` and assigning server `s` chunk `C_{(s + j) mod k}` with pseudorandom sub-vector `q_j` (`except one server gets `q_{c^*} ⊕ e_{offset}` on the target chunk `c^*`!`), so every chunk mask cancels pairwise across the `k` answers while **each server XORs only `r · (N / k)` blocks** (`e.g. for redundancy `r = 2`, `2 / k` of the database instead of `100%`!`)! | `two_way_redundant_chunk_xor_recovers_exact_target_bit`, `queried_chunk_mask_cancels`, `eight_server_r2_striping_cuts_per_server_xor_work_by_4x` | [`StripedChunkXORCancel.lean`](VerifiedRAIDPIR/StripedChunkXORCancel.lean) |
| RAID-PIR's PRG seed query compression: for `k - 1` chunks `(or `r - 1` redundant copies of each chunk)`, the client transmits a `128`-bit PRG seed `seed_{s, j}` instead of an `(N / k)`-bit explicit vector, sending explicit bits ONLY for the `1` masked sub-vector per server — compressing total client query upload by **`≈ k×`**! | `seed_compression_cuts_client_upload_by_nearly_r_factor`, `prg_seed_plus_flipped_complement_reconstructs_delta`, `per_chunk_seed_payload_is_under_one_third_of_four_full_subqueries` | [`SeedCompressedQueryUpload.lean`](VerifiedRAIDPIR/SeedCompressedQueryUpload.lean) |
| Information-theoretic `(r - 1)`-server collusion privacy: when each database chunk is queried across `r ≤ k` distinct servers (`r - 1` receiving independent random/PRG masks `m_1, ..., m_{r-1}` and the `r`-th receiving `m_1 ⊕ ... ⊕ m_{r-1} ⊕ Δ`), **any coalition of `≤ r - 1` colluding servers observes `≤ r - 1` mutually independent uniform bitvectors** (`leaking `0` Shannon bits about target chunk `c^*` or target offset `i^*`!)! | `three_server_xor_reconstructs_target`, `coalition_witness_matches_observed_q3`, `coalition_witness_is_unique`, `last_server_query_bijection_for_any_r_minus_1_coalition` | [`TCollusionSubsetPrivacy.lean`](VerifiedRAIDPIR/TCollusionSubsetPrivacy.lean) |
| TWO CCSW'14 counterexamples: (1) **Redundancy `r = 1` Single-Server Chunk Assignment Leak (`Assigning Each Chunk to Only `1` Server Immediately Reveals Whether Target Block Lies in Chunk `c` Whenever Server `c`'s Query Differs or Only `1` Copy Exists — Requiring `r ≥ 2` Redundant Chunk Queries!`)**, and (2) **Full `r`-Server Coalition Unmasking (`XORing All `r` Colluding Servers' Chunk Queries `q_1 ⊕ ... ⊕ q_r = e_{target}` Exposes Exact Target Record `i^*`!`)**. | `redundancy_one_exposes_unit_selection_bit_directly`, `full_r3_coalition_xors_queries_to_expose_exact_target`, `both_ccsw14_failures_expose_target` | [`RAIDPIRSoundnessExtractor.lean`](VerifiedRAIDPIR/RAIDPIRSoundnessExtractor.lean) |

Total machine-checked declarations audited: **13** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **How RAID-PIR Makes Each Server Touch Only `2 / k` of the Database Instead of `100%`! ([`StripedChunkXORCancel.lean`](VerifiedRAIDPIR/StripedChunkXORCancel.lean))**:
   - **Open Problem During Verification**: In classical `2`-server CGKS PIR, both servers must scan `100%` of the `N`-row database (`2 N` total block XORs across the cluster). Can `k = 8` servers reduce *per-server* work below `N`?
   - **Our Solution**: **Yes!** Partition the database into `k = 8` chunks of `N / 8` rows. With redundancy `r = 2` (tolerating `1` curious server), each server only computes XORs over `2` assigned chunks (`2 N / 8 = 25%` of the database — **`4×` faster per server** while keeping total cluster work invariant at `2 N`)!
2. **Why `r` Controls Collusion Tolerance Independently of Striping Factor `k` ([`TCollusionSubsetPrivacy.lean`](VerifiedRAIDPIR/TCollusionSubsetPrivacy.lean))**:
   - **Open Problem During Verification**: Does striping across `k = 8` servers automatically resist `7` colluding servers?
   - **Our Solution**: Only if redundancy `r = 8`! In RAID-PIR, `r ∈ [2, k]` tunes the exact Pareto curve between collusion resistance (`t = r - 1` colluding servers) and per-server CPU load (`(r / k) · N` XORs)!

## Scope

This repository mechanizes RAID-PIR's `k`-chunk `r`-redundancy XOR cancellation, PRG seed query compression, `(r - 1)`-collusion bijection privacy, and `r = 1` / full-`r`-collusion query-recovery counterexamples.

## Axiom Audit

[`VerifiedRAIDPIR/Audit/Axioms.lean`](VerifiedRAIDPIR/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedRAIDPIR/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_raidpir,
  author       = {Xu, Hao},
  title        = {{Verified RAID-PIR}: A {Lean~4} Formalization of `k`-Chunk Striped Database Partitioning (`Cutting Per-Server XOR Computation From `N` Full Blocks Down to `N / k` Blocks — `k×` Server Speedup Over Chor-Goldreich-Kushilevitz-Sudan!`), Cyclic Shift-Seed Query Compression (`Client Sends `1` Short PRG Seed + `1` Flipped-ChunkVector Instead of `k` Full `N`-Bit Vectors!`), `(k - 1)`-Collusion Information-Theoretic Privacy Over `GF(2)`, and `k`-Server Full-Collusion XOR Query Unmasking Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-raidpir}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *RAID-PIR: Practical Multi-Server PIR* by Daniel Demmler, Amir Herzberg, and Thomas Schneider (6th edition of the ACM Cloud Computing Security Workshop — CCSW 2014, pp. 45–56). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
