import Long
namespace Pang
lemma test11 : scan (5^11) (2^(11-2)) ∧ scan (5^11*2^(11-2)) 1 := by
  decide +kernel
end Pang
