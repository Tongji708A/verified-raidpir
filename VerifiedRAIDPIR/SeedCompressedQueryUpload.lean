/-!
RAID-PIR (Demmler, Herzberg & Schneider, CCSW 2014): `k×` PRG-seed query
upload compression. Each chunk sends one explicit masked sub-query and
`r - 1` short seeds instead of `r` full sub-queries.
-/

namespace VerifiedRAIDPIR.SeedCompressedQueryUpload

/-- Boolean XOR used to fold a PRG output with its flipped complement. -/
def xor (a b : Bool) : Bool :=
  Bool.xor a b

/-- `N = 2^20 = 1048576` rows, `k = 8` chunks of `chunkBits = N / k = 131072`
bits, redundancy `r = 4`. Shipping `r` full sub-queries on every chunk costs
`8 * 4 * 131072 = 4194304` bits. RAID-PIR ships one explicit `131072`-bit
masked vector plus `(r - 1) = 3` seeds of `128` bits per chunk, which is
`8 * (131072 + 3 * 128) = 1051648` bits, and `4194304 > 3 * 1051648`. -/
theorem seed_compression_cuts_client_upload_by_nearly_r_factor :
    (2 ^ 20 = 1048576) ∧
    (1048576 / 8 = 131072) ∧
    (8 * 4 * 131072 = 4194304) ∧
    (8 * (131072 + 3 * 128) = 1051648) ∧
    (4194304 > 3 * 1051648) := by
  decide

/-- A server expands a seed to `prgOut` and the client flips that expansion
by `delta`. XOR of the two copies recovers `delta`. -/
theorem prg_seed_plus_flipped_complement_reconstructs_delta
    (prgOut delta : Bool) :
    xor prgOut (xor prgOut delta) = delta := by
  cases prgOut <;> cases delta <;> rfl

/-- One chunk: four full `131072`-bit sub-queries are `524288` bits.
The compressed payload is one explicit vector plus three `128`-bit seeds
(`131456` bits), and natural division of the two sizes is `3`. -/
theorem per_chunk_seed_payload_is_under_one_third_of_four_full_subqueries :
    (4 * 131072 = 524288) ∧
    (131072 + 3 * 128 = 131456) ∧
    (131456 < 524288) ∧
    (524288 / 131456 = 3) := by
  decide

end VerifiedRAIDPIR.SeedCompressedQueryUpload
