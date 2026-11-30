import Mathlib
namespace ArithmeticProbe
private def factorsOK : ℕ → List ℕ → Bool
  | _, [] => true
  | k, d::ds => decide (1 < d ∧ d < k ∧ k % d = 0) && factorsOK (k+1) ds

private def gapOK (p q : ℕ) (ds : List ℕ) : Bool :=
  decide (3*p-1 ≤ q+ds.length) && factorsOK (q+1) ds

private def valid : ℕ → List (ℕ × List ℕ) → Bool
  | _, [] => true
  | p, (q,ds)::xs => gapOK p q ds && valid q xs

private def table3 : List (ℕ × List ℕ) := [
  (47, [2,7,2]),
  (139, [2]),
  (409, [2,3,2,7,2,5,2]),
  (1223, [2,5,2]),
  (3659, [2,7,2,3,2,5,2,19,2]),
  (10973, [2,5,2]),
  (32917, [2]),
  (98737, [2,3,2,293,2,19,2,3,2,11,2,7,2]),
  (296201, [2,271,2,3,2,67,2,139,2]),
  (888557, [2,7,2,3,2,13,2,5,2,3,2,11,2,449,2,3,2,5,2,523,2,3,2,103,2,683,2,3,2,7,2,13,2,3,2,41,2,5,2,3,2,59,2,7,2]),
  (2665669, [2]),
  (7996997, [2,1109,2,3,2,7,2,5,2]),
  (23990969, [2,71,2,3,2,5,2,19,2,3,2,7,2,139,2,3,2,373,2,11,2]),
  (71972891, [2,19,2,3,2,421,2,4751,2,3,2,101,2,5,2])
]

private theorem tableOK3 : valid 17 table3 = true := by decide +kernel

end ArithmeticProbe
