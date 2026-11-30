import OMAReductions.R_oeis_a229610_R1
import Mathlib

/-! Integer witnesses for every composite which could precede the proposed lower successor. -/
namespace UpwardFiniteLower
open OMA.S_oeis_a229610 OMA.R_oeis_a229610_R1

private theorem step_mono : Monotone step := by
  intro p q hpq
  exact step_upper (step_mem q).1 (by linarith [(step_mem q).2])

private theorem after (p : ℕ) : ∀ k : ℕ, p ≤ step^[k] p := by
  intro k
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (by have := (step_mem (step^[k] p)).2; omega)

private theorem avoid_one {p q : ℕ} (hn : q ≠ p) (hg : q < step p) :
    ∀ k : ℕ, q ≠ step^[k] p := by
  intro k
  cases k with
  | zero => exact hn
  | succ k =>
    rw [Function.iterate_succ_apply]
    exact ne_of_lt (hg.trans_le (after _ _))

private theorem step2 : step 2 = 7 := by
  have lo := (step_mem 2).2
  have hi := step_upper (p := 2) (by decide : Nat.Prime 7) (by decide)
  omega

private theorem step3 : step 3 = 11 := by
  have lo := (step_mem 3).2
  have hi := step_upper (p := 3) (by decide : Nat.Prime 11) (by decide)
  have hn : step 3 ≠ 10 := by
    intro h
    exact (by decide : ¬Nat.Prime 10) (h ▸ (step_mem 3).1)
  omega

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

private theorem second : newStart [2] = 3 := by
  apply newStart_eq Nat.prime_three
  · intro s hs
    have he : s = 2 := by simpa using hs
    subst s
    exact avoid_one (by decide) (by rw [step2]; decide)
  · intro p hp hl
    have h : p = 2 := by have := hp.two_le; omega
    exact ⟨2,by simp,0,h⟩

private theorem third : newStart [2,3] = 5 := by
  apply newStart_eq (by decide)
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact avoid_one (by decide) (by rw [step2]; decide)
    · exact avoid_one (by decide) (by rw [step3]; decide)
  · intro p hp hl
    have choices : p=2 ∨ p=3 := by interval_cases p <;> norm_num at *
    rcases choices with rfl | rfl
    · exact ⟨2,by simp,0,rfl⟩
    · exact ⟨3,by simp,0,rfl⟩

private theorem fourth : newStart [2,3,5] = 13 := by
  apply newStart_eq (by decide)
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · intro k
      cases k with
      | zero => decide
      | succ k =>
        rw [Function.iterate_succ_apply,step2]
        exact avoid_one (by decide) (by have := (step_mem 7).2; omega) k
    · intro k
      cases k with
      | zero => decide
      | succ k =>
        rw [Function.iterate_succ_apply,step3]
        exact avoid_one (by decide) (by have := (step_mem 11).2; omega) k
    · exact avoid_one (by decide) (by have := (step_mem 5).2; omega)
  · intro p hp hl
    have choices : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 := by interval_cases p <;> norm_num at *
    rcases choices with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2,by simp,0,rfl⟩
    · exact ⟨3,by simp,0,rfl⟩
    · exact ⟨5,by simp,0,rfl⟩
    · exact ⟨2,by simp,1,by simpa using step2.symm⟩
    · exact ⟨3,by simp,1,by simpa using step3.symm⟩

private theorem starts_succ (r : ℕ) : starts (r+1) = starts r ++ [newStart (starts r)] := rfl

private theorem starts_one : starts 1 = [2] := by
  rw [starts_succ 0, show starts 0 = [] from rfl, first]
  rfl
private theorem starts_two : starts 2 = [2,3] := by
  rw [starts_succ 1, starts_one, second]
  rfl
private theorem starts_three : starts 3 = [2,3,5] := by
  rw [starts_succ 2, starts_two, third]
  rfl
private theorem starts_four : starts 4 = [2,3,5,13] := by
  rw [starts_succ 3, starts_three, fourth]
  rfl

private theorem start0 : start 0 = 2 := by unfold start; rw [starts_one] <;> rfl
private theorem start1 : start 1 = 3 := by unfold start; rw [starts_two] <;> rfl
private theorem start2 : start 2 = 5 := by unfold start; rw [starts_three] <;> rfl
private theorem start3 : start 3 = 13 := by unfold start; rw [starts_four] <;> rfl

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
  decide (q ≤ 3*p+1+ds.length) && factorsOK (3*p+1) ds

private theorem le_step {p q : ℕ} {ds : List ℕ} (hc : gapOK p q ds = true) : q ≤ step p := by
  obtain ⟨hr,hf⟩ := Bool.and_eq_true_iff.mp hc
  have hr' : q ≤ 3*p+1+ds.length := of_decide_eq_true hr
  by_contra! h
  obtain ⟨hp,hp'⟩ := step_mem p
  have hoff : step p - (3*p+1) < ds.length := by omega
  have heq : 3*p+1+(step p-(3*p+1)) = step p := by omega
  exact (split_composite hf hoff) (by rwa [heq])

private def valid : ℕ → List (ℕ × List ℕ) → Bool
  | _, [] => true
  | p,(q,ds)::xs => gapOK p q ds && valid q xs

private def terminal : ℕ → List (ℕ × List ℕ) → ℕ
  | p,[] => p
  | _,(q,_)::xs => terminal q xs

private theorem lower_orbit {a p : ℕ} (hpa : p ≤ a) (xs : List (ℕ × List ℕ))
    (hv : valid p xs = true) : terminal p xs ≤ step^[xs.length] a := by
  induction xs generalizing a p with
  | nil => exact hpa
  | cons x xs ih =>
    obtain ⟨q,ds⟩ := x
    obtain ⟨h,ht⟩ := Bool.and_eq_true_iff.mp hv
    exact ih ((le_step h).trans (step_mono hpa)) ht

private def table0 : List (ℕ × List ℕ) := [
  (7, []),
  (23, [2]),
  (71, [2]),
  (223, [2, 5, 2, 7, 2, 3, 2, 13, 2]),
  (673, [2, 11, 2]),
  (2027, [2, 43, 2, 7, 2, 3, 2]),
  (6089, [2, 7, 2, 5, 2, 3, 2]),
  (18269, [2]),
  (54829, [2, 23, 2, 59, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 73, 2, 3, 2, 109, 2]),
  (164503, [2, 13, 2, 103, 2, 3, 2, 5, 2, 271, 2, 3, 2, 179, 2]),
  (493523, [2, 23, 2, 79, 2, 3, 2, 41, 2, 13, 2, 3, 2]),
  (1480571, [2]),
  (4441721, [2, 5, 2, 7, 2, 3, 2]),
  (13325171, [2, 5, 2, 79, 2, 3, 2]),
  (39975553, [2, 5, 2, 17, 2, 3, 2, 47, 2, 7, 2, 3, 2, 673, 2, 11, 2, 3, 2, 13, 2, 5, 2, 3, 2, 83, 2, 23, 2, 3, 2, 5, 2, 709, 2, 3, 2, 7, 2]),
  (119926691, [2, 79, 2, 73, 2, 3, 2, 7, 2, 23, 2, 3, 2, 149, 2, 5, 2, 3, 2, 4079, 2, 7, 2, 3, 2, 5, 2, 17, 2, 3, 2]),
  (359780077, [2, 5, 2]),
  (1079340313, [2, 29921, 2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2, 12281, 2, 3, 2, 11, 2, 173, 2, 3, 2, 8039, 2, 73, 2, 3, 2, 27803, 2, 5, 2, 3, 2, 7, 2, 21991, 2, 3, 2, 5, 2, 19, 2, 3, 2, 227, 2, 7, 2, 3, 2, 1187, 2, 47, 2, 3, 2, 41, 2, 5, 2, 3, 2, 29, 2, 13, 2, 3, 2, 5, 2, 3323, 2, 3, 2, 7, 2]),
  (3238020943, [2, 5639, 2]),
  (9714062893, [2, 11, 2, 587, 2, 3, 2, 17, 2, 13, 2, 3, 2, 37, 2, 5, 2, 3, 2, 24593, 2, 3217, 2, 3, 2, 5, 2, 23, 2, 3, 2, 1063, 2, 277, 2, 3, 2, 487, 2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 8353, 2, 233, 2, 3, 2, 5, 2, 109, 2, 3, 2, 13, 2]),
  (29142188683, [2, 17, 2]),
  (87426566057, [2, 11, 2, 1861, 2, 3, 2])]

private theorem ok0 : valid 2 table0 = true := by decide +kernel

private def table1 : List (ℕ × List ℕ) := [
  (11, [2]),
  (37, [2, 5, 2]),
  (113, [2]),
  (347, [2, 11, 2, 7, 2, 3, 2]),
  (1049, [2, 7, 2, 5, 2, 3, 2]),
  (3163, [2, 47, 2, 23, 2, 3, 2, 5, 2, 7, 2, 3, 2, 29, 2]),
  (9491, [2]),
  (28477, [2, 5, 2]),
  (85439, [2, 37, 2, 5, 2, 3, 2]),
  (256337, [2, 7, 2, 13, 2, 3, 2, 5, 2, 137, 2, 3, 2, 29, 2, 7, 2, 3, 2]),
  (769019, [2, 7, 2, 5, 2, 3, 2]),
  (2307059, [2]),
  (6921179, [2]),
  (20763541, [2, 43, 2]),
  (62290633, [2, 5, 2, 7, 2, 3, 2, 13, 2]),
  (186871907, [2, 6553, 2, 12641, 2, 3, 2]),
  (560615723, [2]),
  (1681847191, [2, 7451, 2, 37, 2, 3, 2, 83, 2, 17, 2, 3, 2, 41, 2, 5, 2, 3, 2, 11, 2]),
  (5045541577, [2, 5, 2]),
  (15136624739, [2, 29, 2, 5, 2, 3, 2]),
  (45409874221, [2, 647, 2]),
  (136229622677, [2, 5, 2, 31, 2, 3, 2, 157, 2, 8123, 2, 3, 2])]

private theorem ok1 : valid 3 table1 = true := by decide +kernel

private def table2 : List (ℕ × List ℕ) := [
  (17, [2]),
  (53, [2]),
  (163, [2, 7, 2]),
  (491, [2]),
  (1481, [2, 5, 2, 7, 2, 3, 2]),
  (4447, [2, 5, 2]),
  (13367, [2, 11, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 19, 2, 3, 2, 31, 2, 7, 2, 3, 2]),
  (40111, [2, 7, 2, 5, 2, 3, 2, 19, 2]),
  (120349, [2, 5, 2, 7, 2, 3, 2, 13, 2, 17, 2, 3, 2, 151, 2]),
  (361069, [2, 13, 2, 173, 2, 3, 2, 5, 2, 19, 2, 3, 2, 127, 2, 17, 2, 3, 2, 7, 2]),
  (1083211, [2, 19, 2]),
  (3249641, [2, 5, 2, 31, 2, 3, 2]),
  (9748927, [2, 5, 2]),
  (29246797, [2, 17, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2]),
  (87740407, [2, 13, 2, 5, 2, 3, 2, 29, 2, 7, 2, 3, 2, 5, 2]),
  (263221229, [2, 23, 2, 5, 2, 3, 2]),
  (789663709, [2, 109, 2, 179, 2, 3, 2, 5, 2, 79, 2, 3, 2, 28051, 2, 73, 2, 3, 2, 7, 2]),
  (2368991137, [2, 2417, 2, 13, 2, 3, 2, 5, 2]),
  (7106973469, [2, 19471, 2, 5, 2, 3, 2, 7, 2, 29, 2, 3, 2, 5, 2, 19, 2, 3, 2, 37, 2, 7, 2, 3, 2, 17, 2, 71713, 2, 3, 2, 59, 2, 5, 2, 3, 2, 12739, 2, 13711, 2, 3, 2, 5, 2, 16319, 2, 3, 2, 7, 2, 919, 2, 3, 2, 11, 2]),
  (21320920421, [2, 41, 2, 7, 2, 3, 2, 5, 2, 367, 2, 3, 2]),
  (63962761267, [2, 5, 2]),
  (191888283869, [2, 23, 2, 5, 2, 3, 2, 31, 2, 7, 2, 3, 2, 5, 2, 29, 2, 3, 2, 13, 2, 5471, 2, 3, 2, 5903, 2, 11, 2, 3, 2, 1987, 2, 5, 2, 3, 2, 7, 2, 103, 2, 3, 2, 5, 2, 13, 2, 3, 2, 11, 2, 7, 2, 3, 2, 7121, 2, 19, 2, 3, 2, 127, 2, 5, 2, 3, 2])]

private theorem ok2 : valid 5 table2 = true := by decide +kernel

private def table3 : List (ℕ × List ℕ) := [
  (41, [2]),
  (127, [2, 5, 2]),
  (383, [2]),
  (1151, [2]),
  (3457, [2, 5, 2]),
  (10391, [2, 11, 2, 5, 2, 3, 2, 97, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2]),
  (31177, [2, 5, 2]),
  (93553, [2, 11, 2, 5, 2, 3, 2, 89, 2, 7, 2, 3, 2, 5, 2, 139, 2, 3, 2, 17, 2]),
  (280673, [2, 43, 2, 59, 2, 3, 2, 467, 2, 23, 2, 3, 2]),
  (842021, [2]),
  (2526077, [2, 5, 2, 23, 2, 3, 2, 61, 2, 11, 2, 3, 2]),
  (7578239, [2, 13, 2, 5, 2, 3, 2]),
  (22734737, [2, 7, 2, 53, 2, 3, 2, 5, 2, 2281, 2, 3, 2, 227, 2, 7, 2, 3, 2]),
  (68204249, [2, 7, 2, 5, 2, 3, 2, 613, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 103, 2, 71, 2, 3, 2, 571, 2, 181, 2, 3, 2, 19, 2, 5, 2, 3, 2]),
  (204612757, [2, 11, 2, 7, 2, 3, 2, 5, 2]),
  (613838293, [2, 29, 2, 5, 2, 3, 2, 239, 2, 7, 2, 3, 2, 5, 2, 43, 2, 3, 2, 11, 2]),
  (1841514887, [2, 15671, 2, 13, 2, 3, 2]),
  (5524544681, [2, 11, 2, 5, 2, 3, 2, 7, 2, 19, 2, 3, 2, 5, 2, 5471, 2, 3, 2]),
  (16573634053, [2, 5, 2, 137, 2, 3, 2, 13, 2]),
  (49720902163, [2, 7, 2]),
  (149162706499, [2, 4999, 2, 43, 2, 3, 2, 7, 2]),
  (447488119501, [2, 31, 2])]

private theorem ok3 : valid 13 table3 = true := by decide +kernel

private theorem row0 : (0.928655:ℝ) ≤ (T 0 22 : ℝ)/3^23 := by
  have h : 87426566057 ≤ T 0 22 := by
    change 87426566057 ≤ step^[22] (start 0)
    rw [start0]
    exact lower_orbit (le_refl 2) table0 ok0
  exact (le_div_iff₀ (by positivity)).mpr
    ((by norm_num : (0.928655:ℝ)*3^23 ≤ 87426566057).trans (by exact_mod_cast h))

private theorem row1 : (1.447047:ℝ) ≤ (T 1 22 : ℝ)/3^23 := by
  have h : 136229622677 ≤ T 1 22 := by
    change 136229622677 ≤ step^[22] (start 1)
    rw [start1]
    exact lower_orbit (le_refl 3) table1 ok1
  exact (le_div_iff₀ (by positivity)).mpr
    ((by norm_num : (1.447047:ℝ)*3^23 ≤ 136229622677).trans (by exact_mod_cast h))

private theorem row2 : (2.038260:ℝ) ≤ (T 2 22 : ℝ)/3^23 := by
  have h : 191888283869 ≤ T 2 22 := by
    change 191888283869 ≤ step^[22] (start 2)
    rw [start2]
    exact lower_orbit (le_refl 5) table2 ok2
  exact (le_div_iff₀ (by positivity)).mpr
    ((by norm_num : (2.038260:ℝ)*3^23 ≤ 191888283869).trans (by exact_mod_cast h))

private theorem row3 : (4.753271:ℝ) ≤ (T 3 22 : ℝ)/3^23 := by
  have h : 447488119501 ≤ T 3 22 := by
    change 447488119501 ≤ step^[22] (start 3)
    rw [start3]
    exact lower_orbit (le_refl 13) table3 ok3
  exact (le_div_iff₀ (by positivity)).mpr
    ((by norm_num : (4.753271:ℝ)*3^23 ≤ 447488119501).trans (by exact_mod_cast h))

theorem finite_lower : H1 := by
  intro i
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3

end UpwardFiniteLower

theorem OMA.solution : OMA.R_oeis_a229610_R1.H1 := UpwardFiniteLower.finite_lower
