import Long
namespace Pang
lemma test19 : scan (5^19) (2^(19-2)) ∧ scan (5^19*2^(19-2)) 1 := by
  decide +kernel
end Pang
