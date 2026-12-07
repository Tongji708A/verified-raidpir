/-!
RAID-PIR (Demmler, Herzberg & Schneider, CCSW 2014): striped multi-server XOR
mask cancellation, and the `(k / r)×` drop in per-server XOR work.
-/

namespace VerifiedRAIDPIR.StripedChunkXORCancel

/-- Boolean XOR used by the two-server chunk parity answers. -/
def xor (a b : Bool) : Bool :=
  Bool.xor a b

/-- Two servers hold chunk `c*`. Their answers are `xor mask targetBit` and
`mask`. A different chunk contributes the same mask on both servers. Folding
the four answers with XOR cancels both masks and returns `targetBit`. -/
theorem two_way_redundant_chunk_xor_recovers_exact_target_bit
    (mask targetBit maskOther : Bool) :
    xor (xor (xor mask targetBit) maskOther) (xor mask maskOther) = targetBit := by
  cases mask <;> cases targetBit <;> cases maskOther <;> rfl

/-- The mask on the queried chunk cancels by itself: XOR of
`(mask XOR targetBit)` with `mask` is `targetBit`. -/
theorem queried_chunk_mask_cancels (mask targetBit : Bool) :
    xor (xor mask targetBit) mask = targetBit := by
  cases mask <;> cases targetBit <;> rfl

/-- `N = 1000000` records, `k = 8` servers, redundancy `r = 2`.
Classical 8-server CGKS PIR XORs `N` blocks on every server (`8 * N` cluster-wide).
RAID-PIR stripes the database so each server XORs only `r * (N / k) = 250000`
blocks, which is `1000000 / 250000 = 4` times less work per server. -/
theorem eight_server_r2_striping_cuts_per_server_xor_work_by_4x :
    (8 * 1000000 = 8000000) ∧
    (2 * (1000000 / 8) = 250000) ∧
    (1000000 / (2 * (1000000 / 8)) = 4) := by
  decide

end VerifiedRAIDPIR.StripedChunkXORCancel
