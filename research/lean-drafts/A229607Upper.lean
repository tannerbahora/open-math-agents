import Mathlib

/-!
# OEIS A229607: prime array where each prime p is followed by the greatest prime < 2p

Source: https://oeis.org/A229607
Credit: Sudharsan Rajendiran

A229607 is the square array in which each row starts with the least prime not in a previous row,
and each prime `p` in a row is followed by the greatest prime `< 2p`. Clark Kimberling conjectured
that for each row `r(k)` the limit of `r(k)/2^k` exists, and that for rows 1 to 4 the limits are
`0.303976...`, `4.249137...`, `6.857407...`, `12.235210...`. We state the existence of the limit
for every row, and for rows 1 to 4 that the limit lies in the interval given by the truncated
decimals (e.g. `0.303976 ≤ c < 0.303977`). The entry also conjectures that row 1 is A006992 (true by
definition) and that column 1 is A104272 (false, as noted in the entry by Pontus von Brömssen:
column 1 is A164368); these are not included.

Conventions: rows and positions are indexed from `0` here: `T r k` is the `(k+1)`-th term of row
`r+1`, so the OEIS quantity `r(k)/2^k` (with `k ≥ 1`) is `T r (k-1) / 2^k`, i.e. we take the limit
of `T r k / 2^(k+1)`. The starts of the rows are built by structural recursion as a list.
-/

namespace OMA.S_oeis_a229607

/-- The greatest prime `< 2p` (the greatest prime `≤ 2p - 1`). -/
def step (p : ℕ) : ℕ :=
  Nat.findGreatest Nat.Prime (2 * p - 1)

/-- The list of the starts of the first `r` rows: each start is the least prime not occurring in
any previous row (a previous row with start `s` is `s, step s, step (step s), ...`). -/
noncomputable def starts : ℕ → List ℕ
  | 0 => []
  | r + 1 =>
    starts r ++ [sInf {p : ℕ | p.Prime ∧ ∀ s ∈ starts r, ∀ k : ℕ, p ≠ step^[k] s}]

/-- The start of row `r` (0-indexed). -/
noncomputable def start (r : ℕ) : ℕ :=
  (starts (r + 1)).getD r 0

/-- The array entry: term `k` (0-indexed) of row `r` (0-indexed). -/
noncomputable def T (r k : ℕ) : ℕ :=
  step^[k] (start r)

/-- `c` is the limit of `r(k)/2^k` for the row with 0-based index `r`. -/
def RowLimit (r : ℕ) (c : ℝ) : Prop :=
  Filter.Tendsto (fun k : ℕ => (T r k : ℝ) / 2 ^ (k + 1)) Filter.atTop (nhds c)

theorem main :
    (∀ r : ℕ, ∃ c : ℝ, RowLimit r c) ∧
    (∃ c : ℝ, RowLimit 0 c ∧ (0.303976 : ℝ) ≤ c ∧ c < 0.303977) ∧
    (∃ c : ℝ, RowLimit 1 c ∧ (4.249137 : ℝ) ≤ c ∧ c < 4.249138) ∧
    (∃ c : ℝ, RowLimit 2 c ∧ (6.857407 : ℝ) ≤ c ∧ c < 6.857408) ∧
    (∃ c : ℝ, RowLimit 3 c ∧ (12.235210 : ℝ) ≤ c ∧ c < 12.235211) := by
  sorry

end OMA.S_oeis_a229607

namespace OMA.R_oeis_a229607_R1
open OMA.S_oeis_a229607
def H2 : Prop := ∀ i : Fin 4, (T i.val 36 : ℝ) / 2^37 <
  (![0.303977, 4.249138, 6.857408, 12.235211] : Fin 4 → ℝ) i
end OMA.R_oeis_a229607_R1


/-! Integer factor witnesses for all composites between each numerical successor and twice its predecessor. -/
namespace DoublePrimeUpper
open OMA.S_oeis_a229607 OMA.R_oeis_a229607_R1

private theorem step_mono : Monotone step := by
  intro p q hpq
  exact Nat.findGreatest_mono_right Nat.Prime (by omega : 2*p-1 ≤ 2*q-1)

private theorem avoid {p q : ℕ} (j : ℕ) (h₀ : p ≤ step p)
    (h₁ : ∀ k : Fin j, step^[k.val] p ≠ q) (h₂ : q < step^[j] p) :
    ∀ k : ℕ, q ≠ step^[k] p := by
  have mono : Monotone (fun k : ℕ => step^[k] p) := by
    apply monotone_nat_of_le_succ
    intro k
    exact (step_mono.iterate k) h₀
  intro k
  by_cases h : k < j
  · exact (h₁ ⟨k,h⟩).symm
  · exact ne_of_lt (lt_of_lt_of_le h₂ (mono (Nat.le_of_not_lt h)))

private noncomputable def newStart (l : List ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ ∀ s ∈ l, ∀ k : ℕ, p ≠ step^[k] s}

private theorem newStart_eq {l : List ℕ} {a : ℕ} (ha : a.Prime)
    (fresh : ∀ s ∈ l, ∀ k : ℕ, a ≠ step^[k] s)
    (old : ∀ p : ℕ, p.Prime → p < a → ∃ s ∈ l, ∃ k : ℕ, p = step^[k] s) :
    newStart l = a := by
  have ha' : a ∈ {p : ℕ | p.Prime ∧ ∀ s ∈ l, ∀ k : ℕ, p ≠ step^[k] s} := ⟨ha, fresh⟩
  apply le_antisymm (csInf_le' ha')
  apply le_csInf ⟨a, ha'⟩
  intro p hp
  by_contra! h
  obtain ⟨s,hs,k,hk⟩ := old p hp.1 h
  exact hp.2 s hs k hk


private theorem first : newStart [] = 2 := by
  apply newStart_eq Nat.prime_two (by simp)
  intro p hp hl
  have := hp.two_le
  omega


private theorem second : newStart [2] = 11 := by
  apply newStart_eq (by decide : Nat.Prime 11)
  · intro s hs
    have he : s = 2 := by simpa using hs
    subst s
    exact avoid 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro p hp hl
    have choices : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by interval_cases p <;> norm_num at *
    rcases choices with rfl | rfl | rfl | rfl
    · exact ⟨2,by simp,0,rfl⟩
    · exact ⟨2,by simp,1,by decide +kernel⟩
    · exact ⟨2,by simp,2,by decide +kernel⟩
    · exact ⟨2,by simp,3,by decide +kernel⟩

private theorem third : newStart [2, 11] = 17 := by
  apply newStart_eq (by decide : Nat.Prime 17)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact avoid 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact avoid 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro p hp hl
    have choices : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 := by interval_cases p <;> norm_num at *
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨2,by simp,0,rfl⟩
    · exact ⟨2,by simp,1,by decide +kernel⟩
    · exact ⟨2,by simp,2,by decide +kernel⟩
    · exact ⟨2,by simp,3,by decide +kernel⟩
    · exact ⟨11,by simp,0,rfl⟩
    · exact ⟨2,by simp,4,by decide +kernel⟩

private theorem fourth : newStart [2, 11, 17] = 29 := by
  apply newStart_eq (by decide : Nat.Prime 29)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact avoid 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact avoid 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact avoid 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro p hp hl
    have choices : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 := by interval_cases p <;> norm_num at *
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨2,by simp,0,rfl⟩
    · exact ⟨2,by simp,1,by decide +kernel⟩
    · exact ⟨2,by simp,2,by decide +kernel⟩
    · exact ⟨2,by simp,3,by decide +kernel⟩
    · exact ⟨11,by simp,0,rfl⟩
    · exact ⟨2,by simp,4,by decide +kernel⟩
    · exact ⟨17,by simp,0,rfl⟩
    · exact ⟨11,by simp,1,by decide +kernel⟩
    · exact ⟨2,by simp,5,by decide +kernel⟩

private theorem starts_succ (r : ℕ) : starts (r+1) = starts r ++ [newStart (starts r)] := rfl

private theorem starts_one : starts 1 = [2] := by
  rw [starts_succ 0, show starts 0 = [] from rfl, first] <;> rfl
private theorem starts_two : starts 2 = [2,11] := by
  rw [starts_succ 1, starts_one, second] <;> rfl
private theorem starts_three : starts 3 = [2,11,17] := by
  rw [starts_succ 2, starts_two, third] <;> rfl
private theorem starts_four : starts 4 = [2,11,17,29] := by
  rw [starts_succ 3, starts_three, fourth] <;> rfl

private theorem start0 : start 0 = 2 := by unfold start; rw [starts_one] <;> rfl
private theorem start1 : start 1 = 11 := by unfold start; rw [starts_two] <;> rfl
private theorem start2 : start 2 = 17 := by unfold start; rw [starts_three] <;> rfl
private theorem start3 : start 3 = 29 := by unfold start; rw [starts_four] <;> rfl


private def factorsOK : ℕ → List ℕ → Bool
  | _, [] => true
  | k, d::ds => decide (1 < d ∧ d < k ∧ k % d = 0) && factorsOK (k+1) ds

private theorem split_composite {k i : ℕ} {ds : List ℕ}
    (ok : factorsOK k ds = true) (hi : i < ds.length) : ¬ (k+i).Prime := by
  induction ds generalizing k i with
  | nil => simp at hi
  | cons d ds ih =>
    obtain ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hd, hlt, hmod⟩ := of_decide_eq_true hhead
    cases i with
    | zero =>
      change ¬ k.Prime
      intro hp
      have hdiv : d ∣ k := Nat.dvd_of_mod_eq_zero hmod
      rcases (Nat.dvd_prime hp).mp hdiv with h | h <;> omega
    | succ i =>
      have hi' : i < ds.length := by simpa using hi
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        ih htail hi'

private def gapOK (p q : ℕ) (ds : List ℕ) : Bool :=
  decide (2*p-1 ≤ q+ds.length) && factorsOK (q+1) ds

private theorem step_le {p q : ℕ} {ds : List ℕ} (hc : gapOK p q ds = true) : step p ≤ q := by
  obtain ⟨hr, hf⟩ := Bool.and_eq_true_iff.mp hc
  have hr' : 2*p-1 ≤ q+ds.length := of_decide_eq_true hr
  by_contra! h
  have hmax : step p ≤ 2*p-1 := Nat.findGreatest_le _
  have hprime : (step p).Prime := Nat.findGreatest_of_ne_zero (P := Nat.Prime)
    (n := 2*p-1) rfl (by omega : step p ≠ 0)
  have hoff : step p-(q+1) < ds.length := by omega
  have heq : q+1+(step p-(q+1)) = step p := by omega
  exact (split_composite hf hoff) (by rwa [heq])

private def valid : ℕ → List (ℕ × List ℕ) → Bool
  | _, [] => true
  | p, (q,ds)::xs => gapOK p q ds && valid q xs

private def terminal : ℕ → List (ℕ × List ℕ) → ℕ
  | p, [] => p
  | _, (q,_)::xs => terminal q xs

private theorem bound_orbit {a p : ℕ} (hap : a ≤ p) (xs : List (ℕ × List ℕ)) (hv : valid p xs = true) :
    step^[xs.length] a ≤ terminal p xs := by
  induction xs generalizing a p with
  | nil => exact hap
  | cons x xs ih =>
    obtain ⟨q,ds⟩ := x
    obtain ⟨h, ht⟩ := Bool.and_eq_true_iff.mp hv
    exact ih ((step_mono hap).trans (step_le h)) ht


private def table0 : List (ℕ × List ℕ) := [
  (3, []),
  (5, []),
  (7, [2, 3]),
  (13, []),
  (23, [2, 5]),
  (43, [2, 3]),
  (83, [2, 5]),
  (163, [2, 3]),
  (317, [2, 11, 2, 3, 2, 17, 2, 5]),
  (631, [2, 3]),
  (1259, [2, 13]),
  (2503, [2, 3, 2, 23, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3]),
  (5003, [2, 5]),
  (9973, [2, 3, 2, 11, 2, 17, 2, 3, 2, 67, 2, 5, 2, 3, 2, 7, 2, 97, 2, 3, 2, 5, 2, 13, 2, 3, 2, 73, 2, 7, 2, 3]),
  (19937, [2, 127, 2, 3, 2, 7, 2, 5]),
  (39869, [2, 13, 2, 3]),
  (79699, [2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 79, 2, 3, 2, 5, 2, 11, 2, 3, 2, 29, 2, 7, 2, 3, 2, 61, 2, 13, 2, 3, 2, 71, 2, 5, 2, 3]),
  (159389, [2, 19, 2, 3, 2, 5, 2, 7]),
  (318751, [2, 3, 2, 5, 2, 23, 2, 3, 2, 151, 2, 19, 2, 3, 2, 17, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3]),
  (637499, [2, 769]),
  (1274989, [2, 3, 2, 43, 2, 5, 2, 3]),
  (2549951, [2, 7, 2, 3, 2, 1307, 2, 401, 2, 3, 2, 13, 2, 5, 2, 3, 2, 1093, 2, 19, 2, 3, 2, 5, 2, 359]),
  (5099893, [2, 3, 2, 11, 2, 7, 2, 3]),
  (10199767, [2, 3, 2, 2887, 2, 571, 2, 3, 2, 7, 2, 17, 2, 3, 2, 11, 2, 5]),
  (20399531, [2, 7]),
  (40799041, [2, 3, 2, 5, 2, 67, 2, 3, 2, 101, 2, 277, 2, 3, 2, 13, 2, 7, 2, 3]),
  (81598067, [2, 7, 2, 3, 2, 79, 2, 5, 2, 3, 2, 17, 2, 157]),
  (163196129, [2, 7, 2, 3]),
  (326392249, [2, 3, 2, 11, 2, 5, 2, 3]),
  (652784471, [2, 11, 2, 3, 2, 2141, 2, 17, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 157, 2, 3, 2, 5, 2, 283]),
  (1305568919, [2, 5477, 2, 3, 2, 5, 2, 13, 2, 3, 2, 79, 2, 59, 2, 3, 2, 31, 2, 37, 2, 3]),
  (2611137817, [2, 3, 2, 34141, 2, 7, 2, 3, 2, 1747, 2, 8839, 2, 3, 2, 19, 2, 5, 2, 3]),
  (5222275627, [2, 3, 2, 6491, 2, 3851]),
  (10444551233, [2, 5, 2, 3, 2, 17, 2, 113, 2, 3, 2, 5, 2, 13, 2, 3, 2, 42743, 2, 37]),
  (20889102457, [2, 3, 2, 17, 2, 90821, 2, 3]),
  (41778204911, [2, 149])]

private theorem tableOK0 : valid 2 table0 = true := by decide +kernel

private def table1 : List (ℕ × List ℕ) := [
  (19, [2, 3]),
  (37, []),
  (73, []),
  (139, [2, 3, 2, 11, 2, 5]),
  (277, []),
  (547, [2, 3, 2, 19, 2, 7]),
  (1093, []),
  (2179, [2, 3, 2, 37, 2, 5]),
  (4357, []),
  (8713, []),
  (17419, [2, 3, 2, 7, 2, 5]),
  (34819, [2, 3, 2, 97, 2, 5, 2, 3, 2, 29, 2, 61, 2, 3, 2, 5, 2, 11]),
  (69623, [2, 5, 2, 3, 2, 7, 2, 179, 2, 3, 2, 5, 2, 83]),
  (139241, [2, 13, 2, 3]),
  (278479, [2, 3]),
  (556957, []),
  (1113899, [2, 53, 2, 3, 2, 5, 2, 73, 2, 3, 2, 1021, 2, 19]),
  (2227789, [2, 3, 2, 769, 2, 5, 2, 3]),
  (4455569, [2, 499, 2, 3, 2, 5, 2, 7]),
  (8911103, [2, 5, 2, 3, 2, 569, 2, 11, 2, 3, 2, 5, 2, 37, 2, 3, 2, 79, 2, 13, 2, 3, 2, 367, 2, 83, 2, 3, 2, 7, 2, 5, 2, 3]),
  (17822183, [2, 5, 2, 3, 2, 7, 2, 241, 2, 3, 2, 5, 2, 37, 2, 3, 2, 67, 2, 7, 2, 3]),
  (35644363, [2, 3]),
  (71288717, [2, 179, 2, 3, 2, 11, 2, 5]),
  (142577423, [2, 5, 2, 3, 2, 7537, 2, 173, 2, 3]),
  (285154817, [2, 37, 2, 3, 2, 5987, 2, 5, 2, 3, 2, 1409, 2, 13, 2, 3, 2, 5, 2, 11, 2, 3, 2, 12109, 2, 89, 2, 3]),
  (570309617, [2, 11, 2, 3, 2, 13, 2, 5, 2, 3, 2, 127, 2, 41, 2, 3]),
  (1140619231, [2, 3]),
  (2281238461, []),
  (4562476909, [2, 3, 2, 4127, 2, 5, 2, 3, 2, 7, 2, 1229]),
  (9124953811, [2, 3, 2, 5, 2, 7]),
  (18249907619, [2, 11]),
  (36499815229, [2, 3, 2, 7, 2, 5, 2, 3]),
  (72999630437, [2, 71, 2, 3, 2, 157, 2, 5, 2, 3, 2, 67139, 2, 11, 2, 3, 2, 5, 2, 13]),
  (145999260863, [2, 5, 2, 3, 2, 7, 2, 1399, 2, 3]),
  (291998521691, [2, 17, 2, 3, 2, 67, 2, 2143, 2, 3, 2, 7, 2, 5, 2, 3, 2, 457, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11027, 2, 23, 2, 3]),
  (583997043373, [2, 3, 2, 11, 2, 23473, 2, 3])]

private theorem tableOK1 : valid 11 table1 = true := by decide +kernel

private def table2 : List (ℕ × List ℕ) := [
  (31, [2, 3]),
  (61, []),
  (113, [2, 5, 2, 3, 2, 7, 2, 11]),
  (223, [2, 3]),
  (443, [2, 5]),
  (883, [2, 3]),
  (1759, [2, 3, 2, 41, 2, 5]),
  (3517, []),
  (7027, [2, 3, 2, 79, 2, 13]),
  (14051, [2, 13]),
  (28099, [2, 3]),
  (56197, []),
  (112363, [2, 3, 2, 313, 2, 37, 2, 3, 2, 103, 2, 5, 2, 3, 2, 109, 2, 41, 2, 3, 2, 5, 2, 11, 2, 3, 2, 167, 2, 71]),
  (224717, [2, 11, 2, 3, 2, 17, 2, 5]),
  (449419, [2, 3, 2, 13, 2, 5, 2, 3, 2, 17, 2, 79, 2, 3]),
  (898823, [2, 5, 2, 3, 2, 43, 2, 251, 2, 3, 2, 5, 2, 907]),
  (1797641, [2, 173, 2, 3]),
  (3595271, [2, 11, 2, 3, 2, 7, 2, 17, 2, 3]),
  (7190537, [2, 41, 2, 3]),
  (14381041, [2, 3, 2, 5, 2, 223, 2, 3, 2, 1171, 2, 1627, 2, 3, 2, 1319, 2, 7, 2, 3, 2, 401, 2, 5, 2, 3, 2, 769, 2, 29, 2, 3]),
  (28762081, []),
  (57524111, [2, 229, 2, 3, 2, 7, 2, 113, 2, 3, 2, 67, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 17, 2, 4049, 2, 3, 2, 1933, 2, 263, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 103]),
  (115048217, [2, 11, 2, 3]),
  (230096423, [2, 5, 2, 3, 2, 1109, 2, 181, 2, 3]),
  (460192829, [2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 1039, 2, 11, 2, 3]),
  (920385623, [2, 5, 2, 3, 2, 31, 2, 11, 2, 3, 2, 5, 2, 127, 2, 3, 2, 7, 2, 191, 2, 3, 2, 271, 2, 103, 2, 3, 2, 11, 2, 5, 2, 3]),
  (1840771223, [2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2, 17, 2, 3, 2, 13217, 2, 19, 2, 3]),
  (3681542443, [2, 3]),
  (7363084867, [2, 3, 2, 8753, 2, 149, 2, 3, 2, 19, 2, 617, 2, 3, 2, 7, 2, 5]),
  (14726169707, [2, 17, 2, 3, 2, 139, 2, 5, 2, 3, 2, 37, 2, 337, 2, 3, 2, 5, 2, 23, 2, 3, 2, 7, 2, 11]),
  (29452339409, [2, 11, 2, 3]),
  (58904678813, [2, 5, 2, 3]),
  (117809357593, [2, 3, 2, 214021, 2, 127, 2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 17, 2, 281, 2, 3]),
  (235618715179, [2, 3, 2, 83, 2, 5]),
  (471237430351, [2, 3, 2, 5, 2, 27487]),
  (942474860693, [2, 5, 2, 3, 2, 115693, 2, 11])]

private theorem tableOK2 : valid 17 table2 = true := by decide +kernel

private def table3 : List (ℕ × List ℕ) := [
  (53, [2, 5, 2, 3]),
  (103, [2, 3]),
  (199, [2, 3, 2, 7, 2, 5]),
  (397, []),
  (787, [2, 3, 2, 7, 2, 13]),
  (1571, [2, 11]),
  (3137, [2, 43, 2, 3]),
  (6271, [2, 3]),
  (12541, []),
  (25073, [2, 5, 2, 3, 2, 31, 2, 7]),
  (50131, [2, 3, 2, 5, 2, 181, 2, 3, 2, 7, 2, 41, 2, 3]),
  (100237, [2, 3, 2, 59, 2, 11, 2, 3, 2, 7, 2, 17, 2, 3, 2, 29, 2, 5, 2, 3, 2, 107, 2, 7]),
  (200467, [2, 3, 2, 307, 2, 7]),
  (400931, [2, 13]),
  (801859, [2, 3]),
  (1603711, [2, 3, 2, 5, 2, 109]),
  (3207397, [2, 3, 2, 53, 2, 1061, 2, 3, 2, 7, 2, 19, 2, 3, 2, 11, 2, 5, 2, 3, 2, 23, 2, 7]),
  (6414787, [2, 3, 2, 1999, 2, 7]),
  (12829573, []),
  (25659107, [2, 7, 2, 3, 2, 29, 2, 5, 2, 3, 2, 97, 2, 79, 2, 3, 2, 5, 2, 13, 2, 3, 2, 191, 2, 47, 2, 3, 2, 7, 2, 11, 2, 3, 2, 1571, 2, 5]),
  (51318209, [2, 7, 2, 3]),
  (102636403, [2, 3, 2, 41, 2, 37, 2, 3, 2, 11, 2, 5, 2, 3]),
  (205272803, [2, 5]),
  (410545549, [2, 3, 2, 11, 2, 5, 2, 3, 2, 19, 2, 23, 2, 3, 2, 5, 2, 4273, 2, 3, 2, 137, 2, 13831, 2, 3, 2, 13, 2, 53, 2, 3, 2, 7, 2, 5, 2, 3, 2, 331, 2, 1489, 2, 3, 2, 5, 2, 7, 2, 3, 2, 1013, 2, 13, 2, 3]),
  (821091083, [2, 5, 2, 3, 2, 7, 2, 8779, 2, 3, 2, 5, 2, 67]),
  (1642182151, [2, 3, 2, 5, 2, 7, 2, 3, 2, 97, 2, 157, 2, 3]),
  (3284364271, [2, 3, 2, 5, 2, 47, 2, 3, 2, 11, 2, 17, 2, 3, 2, 15823, 2, 29, 2, 3, 2, 7, 2, 5, 2, 3, 2, 4871, 2, 19]),
  (6568728541, []),
  (13137457079, [2, 7]),
  (26274914143, [2, 3, 2, 383, 2, 11, 2, 3, 2, 25799, 2, 5, 2, 3]),
  (52549828271, [2, 17, 2, 3, 2, 1277, 2, 13, 2, 3, 2, 181, 2, 5]),
  (105099656539, [2, 3]),
  (210199313069, [2, 11, 2, 3, 2, 5, 2, 13]),
  (420398626129, [2, 3, 2, 17, 2, 5, 2, 3]),
  (840797252159, [2, 593, 2, 3, 2, 5, 2, 43, 2, 3, 2, 61, 2, 41, 2, 3, 2, 780323, 2, 2207, 2, 3, 2, 7, 2, 5, 2, 3, 2, 947, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 263, 2, 48541, 2, 3, 2, 11, 2, 160879, 2, 3, 2, 29, 2, 5, 2, 3, 2, 3457, 2, 19, 2, 3, 2, 5, 2, 157, 2, 3, 2, 109, 2, 23, 2, 3, 2, 621937, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 17, 2, 11, 2, 3, 2, 5, 2, 37]),
  (1681594504267, [2, 3, 2, 11, 2, 99149, 2, 3, 2, 17, 2, 31, 2, 3, 2, 1213, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 89, 2, 3, 2, 11621, 2, 7, 2, 3, 2, 1045507, 2, 19, 2, 3, 2, 52807, 2, 5, 2, 3])]

private theorem tableOK3 : valid 29 table3 = true := by decide +kernel

private theorem bound0 : (T 0 36 : ℝ)/2^37 < (0.303977:ℝ) := by
  have h : T 0 36 ≤ 41778204911 := by
    change step^[36] (start 0) ≤ 41778204911
    rw [start0]
    exact bound_orbit (le_refl 2) table0 tableOK0
  exact (div_lt_iff₀ (by positivity)).mpr
    ((show (T 0 36 : ℝ) ≤ 41778204911 by exact_mod_cast h).trans_lt (by norm_num))

private theorem bound1 : (T 1 36 : ℝ)/2^37 < (4.249138:ℝ) := by
  have h : T 1 36 ≤ 583997043373 := by
    change step^[36] (start 1) ≤ 583997043373
    rw [start1]
    exact bound_orbit (le_refl 11) table1 tableOK1
  exact (div_lt_iff₀ (by positivity)).mpr
    ((show (T 1 36 : ℝ) ≤ 583997043373 by exact_mod_cast h).trans_lt (by norm_num))

private theorem bound2 : (T 2 36 : ℝ)/2^37 < (6.857408:ℝ) := by
  have h : T 2 36 ≤ 942474860693 := by
    change step^[36] (start 2) ≤ 942474860693
    rw [start2]
    exact bound_orbit (le_refl 17) table2 tableOK2
  exact (div_lt_iff₀ (by positivity)).mpr
    ((show (T 2 36 : ℝ) ≤ 942474860693 by exact_mod_cast h).trans_lt (by norm_num))

private theorem bound3 : (T 3 36 : ℝ)/2^37 < (12.235211:ℝ) := by
  have h : T 3 36 ≤ 1681594504267 := by
    change step^[36] (start 3) ≤ 1681594504267
    rw [start3]
    exact bound_orbit (le_refl 29) table3 tableOK3
  exact (div_lt_iff₀ (by positivity)).mpr
    ((show (T 3 36 : ℝ) ≤ 1681594504267 by exact_mod_cast h).trans_lt (by norm_num))

theorem upper_bounds : H2 := by
  intro i
  fin_cases i
  · exact bound0
  · exact bound1
  · exact bound2
  · exact bound3

end DoublePrimeUpper

theorem OMA.solution : OMA.R_oeis_a229607_R1.H2 := DoublePrimeUpper.upper_bounds
#print axioms OMA.solution
