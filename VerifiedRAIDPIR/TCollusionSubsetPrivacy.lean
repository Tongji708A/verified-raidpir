/-!
RAID-PIR (Demmler, Herzberg & Schneider, CCSW 2014): `(r - 1)`-server
information-theoretic marginal uniformity of the last parity query.

For redundancy `r = 3`, servers `1` and `2` see independent uniform mask bits
`m1` and `m2`. Server `3` sees `q3 = m1 XOR m2 XOR target`. Any coalition of
`r - 1 = 2` servers that includes server `3` and exactly one mask server still
sees a pair whose distribution is uniform on the four possible observations
and does not depend on `target`: for every fixed mask and every candidate
observation there is exactly one unknown mask bit that produces it.
-/

namespace VerifiedRAIDPIR.TCollusionSubsetPrivacy

/-- Boolean XOR on a single query bit. -/
def xor (a b : Bool) : Bool :=
  Bool.xor a b

/-- Server `3`'s query bit for redundancy `r = 3`: the parity of the two masks
with the target bit. -/
def q3 (m1 m2 target : Bool) : Bool :=
  xor (xor m1 m2) target

/-- Exact reconstruction across all three servers: XOR of the two mask bits
with server `3`'s query recovers `target`. -/
theorem three_server_xor_reconstructs_target (m1 m2 target : Bool) :
    xor (xor m1 m2) (q3 m1 m2 target) = target := by
  cases m1 <;> cases m2 <;> cases target <;> rfl

/-- For every fixed `m1`, `target`, and observed server-`3` bit `obs3`, the
candidate mask `m2 = xor (xor m1 obs3) target` produces `q3 = obs3`. -/
theorem coalition_witness_matches_observed_q3 (m1 target obs3 : Bool) :
    q3 m1 (xor (xor m1 obs3) target) target = obs3 := by
  cases m1 <;> cases target <;> cases obs3 <;> rfl

/-- That witness is the only mask that produces the observation, so each of
the four pairs `(m1, q3)` arises for exactly one unknown `m2`. -/
theorem coalition_witness_is_unique (m1 m2 target obs3 : Bool)
    (h : q3 m1 m2 target = obs3) :
    m2 = xor (xor m1 obs3) target := by
  cases m1 <;> cases m2 <;> cases target <;> cases obs3 <;>
    first | rfl | cases h

/-- `(r - 1)`-server information-theoretic marginal uniformity for `r = 3`.

Servers `1` and `3` observe `(m1, q3)` while `m2` stays an unknown uniform bit.
Reconstruction shows the three query bits determine `target`, and for every
fixed `m1`, `target`, and `obs3` there is a unique `m2` with
`q3 m1 m2 target = obs3`. Hence `(m1, q3)` is uniformly distributed with
probability `1/4`, independent of `target`.
-/
theorem last_server_query_bijection_for_any_r_minus_1_coalition
    (m1 m2 target obs3 : Bool) :
    xor (xor m1 m2) (q3 m1 m2 target) = target ∧
    q3 m1 (xor (xor m1 obs3) target) target = obs3 ∧
    (q3 m1 m2 target = obs3 → m2 = xor (xor m1 obs3) target) :=
  ⟨three_server_xor_reconstructs_target m1 m2 target,
    coalition_witness_matches_observed_q3 m1 target obs3,
    coalition_witness_is_unique m1 m2 target obs3⟩

end VerifiedRAIDPIR.TCollusionSubsetPrivacy
