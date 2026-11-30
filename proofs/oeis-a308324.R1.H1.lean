import OMAReductions.R_oeis_a308324_R1
import Mathlib

/-! The value bound forces a prime base below 48 and an exponent below 8.
The 24 admissible pairs are checked for completeness and then compared in Lean. -/

namespace PrimePowerCollisionCertificate

private def pairs : List (ℕ × ℕ) :=
  [(3,2),(3,3),(3,4),(3,5),(3,6),(3,7),
   (5,2),(5,3),(5,4),(7,2),(7,3),(11,2),(11,3),(13,2),(13,3),
   (17,2),(19,2),(23,2),(29,2),(31,2),(37,2),(41,2),(43,2),(47,2)]

private theorem bounded {p k : ℕ} (hp : 3 ≤ p) (hk : 1 < k)
    (h : p^k-p ≤ 2184) : p < 48 ∧ k < 8 := by
  have hlo : p ≤ p^k := Nat.le_self_pow (by omega) p
  have hs := Nat.pow_le_pow_right (show 0 < p by omega) hk
  rw [pow_two] at hs
  have hp48 : p < 48 := by
    by_contra! hlarge
    have mul := Nat.mul_le_mul_right p hlarge
    omega
  refine ⟨hp48,?_⟩
  by_contra! hk8
  have hlarge : 3^8 ≤ p^k := (Nat.pow_le_pow_left hp 8).trans
    (Nat.pow_le_pow_right (by omega) hk8)
  norm_num at hlarge
  omega

private theorem complete : ∀ p : Fin 48, ∀ k : Fin 8,
    p.val.Prime → p.val % 2 = 1 → 1 < k.val → p.val^k.val-p.val ≤ 2184 →
      (p.val,k.val) ∈ pairs := by decide +kernel

private theorem classify : ∀ a ∈ pairs, ∀ b ∈ pairs,
    b.1 < a.1 → a.1^a.2-a.1 = b.1^b.2-b.1 →
    a.1 = 13 ∧ b.1 = 3 ∧ a.2 = 3 ∧ b.2 = 7 := by decide +kernel

private theorem listed {p k : ℕ} (hp : p.Prime) (ho : Odd p) (hk : 1 < k)
    (hb : p^k-p ≤ 2184) : (p,k) ∈ pairs := by
  have hr := Nat.odd_iff.mp ho
  have hp2 := hp.two_le
  obtain ⟨bp,bk⟩ := bounded (by omega : 3 ≤ p) hk hb
  exact complete ⟨p,bp⟩ ⟨k,bk⟩ hp hr hk hb

theorem finite_classification : OMA.R_oeis_a308324_R1.H1 := by
  intro p q k l hp hq op oq hpq hk hl he hb
  exact classify (p,k) (listed hp op hk hb) (q,l) (listed hq oq hl (he ▸ hb)) hpq he

end PrimePowerCollisionCertificate

theorem OMA.solution : OMA.R_oeis_a308324_R1.H1 :=
  PrimePowerCollisionCertificate.finite_classification
