/-!
RAID-PIR (Demmler, Herzberg & Schneider, CCSW 2014): two counterexamples.
With redundancy `r = 1` the query bit is the selection bit itself.
When all `r = 3` servers that store chunk `c*` collude, XOR of their queries
recovers the target bit exactly.
-/

namespace VerifiedRAIDPIR.RAIDPIRSoundnessExtractor

/-- Boolean XOR on query and mask bits. -/
def xor (a b : Bool) : Bool :=
  Bool.xor a b

/-- Redundancy `r = 1` stores one copy of a chunk and leaves `0` masking
partners. The single server query bit is then `xor false target`, which equals
`target` for every selection bit. That is a complete privacy failure. -/
theorem redundancy_one_exposes_unit_selection_bit_directly (target : Bool) :
    xor false target = target := by
  cases target <;> rfl

/-- All `r = 3` servers that hold chunk `c*` collude. Their queries are
`q1 = m1`, `q2 = m2`, and `q3 = xor (xor m1 m2) target`. Folding the three
query bits with XOR cancels both masks and returns `target`. -/
theorem full_r3_coalition_xors_queries_to_expose_exact_target
    (m1 m2 target : Bool) :
    let q1 := m1
    let q2 := m2
    let q3 := xor (xor m1 m2) target
    xor (xor q1 q2) q3 = target := by
  cases m1 <;> cases m2 <;> cases target <;> rfl

/-- Both CCSW'14 failures at once: one copy leaves the query equal to `target`,
and the full `r = 3` coalition XOR of `q1`, `q2`, and `q3` recovers `target`. -/
theorem both_ccsw14_failures_expose_target (m1 m2 target : Bool) :
    xor false target = target ∧
      xor (xor m1 m2) (xor (xor m1 m2) target) = target :=
  ⟨redundancy_one_exposes_unit_selection_bit_directly target,
    full_r3_coalition_xors_queries_to_expose_exact_target m1 m2 target⟩

end VerifiedRAIDPIR.RAIDPIRSoundnessExtractor
