import OMAReductions.R_OeisA160324_conjecture1_R1
import Mathlib

/-! Two coprime natural-index dilations for a square, a pentagonal and a
hexagonal number propagate positivity along two arithmetic progressions.
The cutoffs ensure each descent stays within the parent's open tail. The
elementary `twice_poly` identity follows the proof already used in the
registry's `proofs/OeisA160324.conjecture5.lean`. -/
namespace OMA.R_OeisA160324_conjecture1_R1_H2_R1

open OeisA160324

def H1 : Prop := ∀ x y z : ℕ,
  (∃ X Y Z : ℕ, X^2+OeisA160324.pentagonal Y+hexagonal Z = 25*(x^2+OeisA160324.pentagonal y+hexagonal z)+4) ∧
  (∃ X Y Z : ℕ, X^2+OeisA160324.pentagonal Y+hexagonal Z = 1369*(x^2+OeisA160324.pentagonal y+hexagonal z)+228)

def H2 : Prop := ∀ n : ℕ, 1000000 < n →
  (n/25 ≤ 1000000 ∨ n%25 ≠ 4) →
  (n/1369 ≤ 1000000 ∨ n%1369 ≠ 228) → 0 < a n

lemma twice_poly (k x : ℕ) (hk : 2 ≤ k) :
    2 * (polygonalNumber k x : ℤ) = ((k : ℤ) - 2) * x * (x - 1) + 2 * x := by
  cases x with
  | zero => simp [polygonalNumber]
  | succ x =>
    have hf : (2 * ((x + 1) * x / 2) : ℤ) = (x + 1 : ℤ) * x := by
      exact_mod_cast Nat.mul_div_cancel' (x + 1).even_mul_pred_self.two_dvd
    unfold polygonalNumber
    push_cast [Nat.cast_sub hk]
    linear_combination ((k : ℤ) - 2) * hf

lemma square_bound (k t : ℕ) (hk : 4 ≤ k) : t^2 ≤ polygonalNumber k t := by
  have h := twice_poly k t (by omega)
  have ht : 0 ≤ (t:ℤ)*((t:ℤ)-1) := by
    rcases t with _ | t
    · norm_num
    · push_cast; nlinarith [sq_nonneg (t:ℤ)]
  have hc : (2:ℤ) ≤ (k:ℤ)-2 := by omega
  have bound := mul_le_mul_of_nonneg_right hc ht
  exact_mod_cast (show (t:ℤ)^2 ≤ (polygonalNumber k t:ℤ) by nlinarith only [h,bound])

lemma count_iff {n : ℕ} : 0 < a n ↔ ∃ x y z : ℕ, x^2+OeisA160324.pentagonal y+hexagonal z = n := by
  constructor
  · intro pos
    by_contra! no
    unfold a at pos
    simp [no] at pos
  · rintro ⟨x,y,z,eqn⟩
    have hx : x ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
    have ys : y^2 ≤ OeisA160324.pentagonal y := square_bound 5 y (by decide)
    have zs : z^2 ≤ hexagonal z := square_bound 6 z (by decide)
    have hy : y ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
    have hz : z ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
    unfold a
    dsimp only
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨x, Finset.mem_range.mpr (by omega), ?_⟩
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨y, Finset.mem_range.mpr (by omega), ?_⟩
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨z, Finset.mem_range.mpr (by omega), ?_⟩
    simp [eqn]

theorem main : H1 → H2 → OMA.R_OeisA160324_conjecture1_R1.H2 := by
  intro lift residue n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have descend (D B : ℕ) (d : 1<D) (prev : 1000000<n/D) (rem : n%D=B)
        (moves : ∀ x y z : ℕ, ∃ X Y Z : ℕ, X^2+OeisA160324.pentagonal Y+hexagonal Z=
          D*(x^2+OeisA160324.pentagonal y+hexagonal z)+B) : 0<a n := by
      have step : D*(n/D)+B=n := by rw [add_comm,← rem,Nat.mod_add_div]
      obtain ⟨x,y,z,e⟩ := count_iff.mp (ih (n/D) (Nat.div_lt_self (by omega) d) prev)
      obtain ⟨X,Y,Z,E⟩ := moves x y z
      exact count_iff.mpr ⟨X,Y,Z,by simpa only [e,step] using E⟩
    by_cases f : n/25 ≤ 1000000 ∨ n%25 ≠ 4
    · by_cases s : n/1369 ≤ 1000000 ∨ n%1369 ≠ 228
      · exact residue n hn f s
      · exact descend 1369 228 (by decide) (by omega) (by omega) (fun x y z => (lift x y z).2)
    · exact descend 25 4 (by decide) (by omega) (by omega) (fun x y z => (lift x y z).1)

end OMA.R_OeisA160324_conjecture1_R1_H2_R1
