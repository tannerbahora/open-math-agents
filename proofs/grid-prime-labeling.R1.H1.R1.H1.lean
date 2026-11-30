import OMAReductions.R_grid_prime_labeling_R1_H1_R1
import Mathlib

/-! Each entry specifies how far back from the last column to start the
perimeter. The kernel verifies the arithmetic for every width 1 through 4096. -/

namespace LadderCutCertificate

private def Witness (n : ℕ) : Prop := ∃ t < n,
  (t = 0 ∨ (2*t+1).Prime) ∧ 2*n-(2*t+1) < (2*n+(2*t+1)).minFac

private def M : ℕ := 991677934870949689209571401541893801158183648651267795444376054838492222809091499987689476037000748982075094738965754305639874560000000000000000000000

private theorem M_value : Nat.factorial 96 = M := by decide +kernel

private def primeFlag (v : ℕ) : Bool :=
  if v ≤ 96 then decide v.Prime else v.gcd M == 1

private theorem prime_of_flag {v : ℕ} (h : primeFlag v = true) (hv : v ≤ 8192) :
    v.Prime := by
  unfold primeFlag at h
  split at h
  · simpa using h
  · rename_i hlo
    have hg : v.gcd M = 1 := by simpa using h
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by omega, ?_⟩
    intro a ha hle hd
    have hs : v.sqrt < 97 := Nat.sqrt_lt.mpr (by omega)
    have hf : a ∣ Nat.factorial 96 := Nat.dvd_factorial (by omega) (by omega)
    rw [M_value] at hf
    have hc := Nat.dvd_gcd hd hf
    rw [hg, Nat.dvd_one] at hc
    omega

private def valid (n offset : ℕ) : Bool :=
  let t := n-1-offset
  let s := 2*t+1
  decide (t < n ∧ s ≤ 8192) && ((t == 0) || primeFlag s) &&
    ((2*n+s).gcd ((2*n-s).factorial) == 1)

private theorem witness_of_valid {n d : ℕ} (h : valid n d = true) : Witness n := by
  let t := n-1-d
  let s := 2*t+1
  let q := 2*n+s
  change (decide (t < n ∧ s ≤ 8192) && ((t == 0) || primeFlag s) &&
    (q.gcd ((2*n-s).factorial) == 1)) = true at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨ht,hs⟩,hp⟩,hg⟩ := h
  refine ⟨t,ht,hp.imp_right (fun hv => prime_of_flag hv hs),?_⟩
  change 2*n-s < q.minFac
  by_contra! hm
  have hq : q ≠ 1 := by dsimp [q,s]; omega
  have hprime := Nat.minFac_prime hq
  have hfac := Nat.dvd_factorial hprime.pos hm
  have hc := Nat.dvd_gcd (Nat.minFac_dvd q) hfac
  rw [hg, Nat.dvd_one] at hc
  exact hprime.ne_one hc

private def Covers (lo hi : ℕ) : Prop := ∀ n, lo ≤ n → n < hi → Witness n

private def checkFrom (lo : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => valid lo d && checkFrom (lo+1) ds

private theorem block {lo : ℕ} (ds : List ℕ) (h : checkFrom lo ds = true) :
    Covers lo (lo + ds.length) := by
  induction ds generalizing lo with
  | nil => intro n hn he; simp at he; omega
  | cons d ds ih =>
    simp only [checkFrom, Bool.and_eq_true] at h
    simp only [List.length_cons]
    intro n hl hh
    by_cases he : n = lo
    · subst n
      exact witness_of_valid h.1
    · exact ih h.2 n (by omega) (by omega)

private theorem join {a b c : ℕ} (left : Covers a b) (right : Covers b c) : Covers a c := by
  intro n hl hh
  by_cases h : n < b
  · exact left n hl h
  · exact right n (by omega) hh

set_option maxRecDepth 8192 in
private theorem widths_1_64 : Covers 1 65 :=
  block (lo := 1) [
    0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 4, 0, 0, 1, 2, 0, 1, 0, 0, 1, 0, 1, 7, 0, 1, 7, 0,
    0, 1, 2, 0, 1, 0, 0, 1, 2, 0, 1, 0, 1, 4, 0, 1, 7, 6, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 4, 3,
    7, 7, 6, 0] rfl

set_option maxRecDepth 8192 in
private theorem widths_65_128 : Covers 65 129 :=
  block (lo := 65) [
    1, 0, 1, 4, 0, 0, 1, 2, 4, 19, 0, 0, 1, 2, 0, 1, 2, 0, 1, 0, 1, 16, 0, 1, 19, 0, 0, 1, 2,
    4, 13, 0, 0, 1, 0, 0, 1, 2, 4, 4, 5, 0, 1, 2, 13, 4, 5, 0, 1, 0, 0, 1, 0, 1, 4, 0, 0, 1,
    2, 4, 4, 0, 1, 16] rfl

set_option maxRecDepth 8192 in
private theorem widths_129_192 : Covers 129 193 :=
  block (lo := 129) [
    0, 1, 10, 0, 1, 13, 0, 0, 1, 2, 0, 1, 0, 0, 1, 2, 4, 7, 0, 1, 13, 3, 16, 10, 6, 0, 1, 0,
    0, 1, 0, 1, 7, 3, 4, 7, 6, 0, 1, 2, 0, 1, 2, 13, 4, 0, 0, 1, 0, 1, 37, 0, 1, 7, 6, 0, 1,
    2, 0, 1, 2, 0, 1, 0] rfl

set_option maxRecDepth 8192 in
private theorem widths_193_256 : Covers 193 257 :=
  block (lo := 193) [
    1, 4, 0, 1, 7, 6, 0, 1, 0, 1, 4, 3, 0, 1, 2, 7, 4, 0, 0, 1, 2, 13, 4, 0, 0, 1, 2, 0, 1, 0,
    1, 4, 0, 1, 7, 6, 0, 1, 0, 0, 1, 0, 1, 7, 3, 4, 7, 0, 1, 10, 9, 0, 1, 0, 1, 4, 3, 0, 1, 0,
    1, 4, 0, 1] rfl

set_option maxRecDepth 8192 in
private theorem widths_257_320 : Covers 257 321 :=
  block (lo := 257) [
    7, 6, 4, 10, 0, 0, 1, 2, 4, 16, 17, 16, 7, 8, 0, 1, 2, 0, 1, 2, 22, 4, 0, 1, 7, 0, 1, 13,
    0, 0, 1, 2, 0, 1, 2, 7, 4, 0, 1, 10, 0, 1, 49, 0, 0, 1, 2, 0, 1, 2, 0, 1, 0, 0, 1, 2, 4,
    4, 5, 0, 1, 2, 19, 4] rfl

set_option maxRecDepth 8192 in
private theorem widths_321_384 : Covers 321 385 :=
  block (lo := 321) [
    0, 0, 1, 0, 1, 10, 0, 1, 7, 0, 0, 1, 2, 4, 4, 5, 0, 1, 0, 1, 31, 0, 1, 7, 3, 0, 1, 2, 7,
    4, 0, 1, 22, 3, 0, 1, 2, 16, 4, 0, 1, 7, 12, 0, 1, 2, 0, 1, 2, 0, 1, 0, 1, 4, 3, 0, 1, 2,
    0, 1, 0, 1, 4, 3] rfl

set_option maxRecDepth 8192 in
private theorem widths_385_448 : Covers 385 449 :=
  block (lo := 385) [
    0, 1, 0, 1, 22, 3, 10, 7, 6, 0, 1, 2, 10, 4, 0, 1, 16, 3, 16, 28, 0, 0, 1, 2, 4, 16, 0, 0,
    1, 0, 0, 1, 2, 4, 4, 0, 1, 10, 11, 13, 10, 6, 0, 1, 0, 0, 1, 0, 1, 4, 3, 22, 7, 6, 0, 1,
    0, 0, 1, 0, 1, 7, 3, 4] rfl

set_option maxRecDepth 8192 in
private theorem widths_449_512 : Covers 449 513 :=
  block (lo := 449) [
    37, 6, 7, 10, 11, 0, 1, 0, 1, 4, 3, 0, 1, 2, 31, 4, 0, 1, 7, 12, 0, 1, 0, 1, 34, 0, 1, 7,
    0, 1, 19, 3, 7, 13, 6, 0, 1, 0, 1, 4, 0, 1, 7, 0, 1, 34, 3, 0, 1, 2, 0, 1, 2, 10, 4, 8, 0,
    1, 0, 1, 4, 0, 0, 1] rfl

set_option maxRecDepth 8192 in
private theorem widths_513_576 : Covers 513 577 :=
  block (lo := 513) [
    2, 4, 10, 0, 0, 1, 2, 0, 1, 2, 7, 4, 0, 0, 1, 2, 13, 4, 0, 0, 1, 2, 0, 1, 2, 7, 4, 8, 10,
    7, 17, 0, 1, 0, 0, 1, 0, 1, 25, 0, 1, 7, 0, 1, 10, 9, 0, 1, 2, 0, 1, 2, 0, 1, 2, 16, 4, 5,
    16, 7, 11, 22, 10, 0] rfl

set_option maxRecDepth 8192 in
private theorem widths_577_640 : Covers 577 641 :=
  block (lo := 577) [
    0, 1, 2, 4, 55, 0, 1, 19, 3, 0, 1, 2, 7, 4, 0, 1, 7, 0, 1, 37, 0, 1, 22, 3, 0, 1, 2, 13,
    4, 5, 0, 1, 0, 1, 10, 0, 1, 7, 0, 0, 1, 2, 0, 1, 2, 7, 4, 8, 0, 1, 2, 16, 4, 0, 1, 13, 14,
    22, 19, 6, 7, 37, 0, 0] rfl

set_option maxRecDepth 8192 in
private theorem widths_641_704 : Covers 641 705 :=
  block (lo := 641) [
    1, 0, 1, 4, 0, 0, 1, 2, 0, 1, 0, 0, 1, 0, 1, 7, 3, 4, 7, 0, 0, 1, 2, 0, 1, 2, 25, 4, 8,
    10, 7, 8, 22, 58, 11, 16, 25, 14, 19, 16, 0, 1, 19, 0, 1, 22, 0, 1, 28, 3, 0, 1, 2, 13, 4,
    5, 10, 7, 38, 0, 1, 2, 19, 13] rfl

set_option maxRecDepth 8192 in
private theorem widths_705_768 : Covers 705 769 :=
  block (lo := 705) [
    0, 1, 7, 17, 4, 10, 6, 0, 1, 0, 0, 1, 0, 1, 4, 0, 1, 10, 6, 0, 1, 0, 0, 1, 2, 0, 1, 2, 7,
    4, 5, 0, 1, 2, 13, 4, 0, 0, 1, 0, 0, 1, 0, 1, 4, 0, 1, 7, 6, 4, 10, 0, 1, 16, 3, 10, 16,
    0, 1, 22, 3, 0, 1, 2] rfl

set_option maxRecDepth 8192 in
private theorem widths_769_832 : Covers 769 833 :=
  block (lo := 769) [
    7, 4, 15, 0, 1, 2, 0, 1, 0, 1, 4, 0, 1, 52, 6, 0, 1, 0, 1, 16, 3, 0, 1, 0, 1, 4, 3, 10, 7,
    12, 0, 1, 0, 1, 4, 0, 0, 1, 0, 1, 34, 0, 0, 1, 2, 0, 1, 2, 7, 4, 0, 1, 16, 3, 16, 19, 6,
    16, 28, 9, 0, 1, 2, 0] rfl

set_option maxRecDepth 8192 in
private theorem widths_833_896 : Covers 833 897 :=
  block (lo := 833) [
    1, 0, 0, 1, 2, 4, 4, 5, 7, 10, 14, 34, 10, 11, 0, 1, 0, 0, 1, 2, 4, 4, 0, 1, 7, 9, 4, 13,
    0, 0, 1, 2, 58, 16, 0, 1, 7, 3, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 16, 4, 5, 37, 7, 11,
    0, 1, 2, 0, 1, 0, 0, 1] rfl

set_option maxRecDepth 8192 in
private theorem widths_897_960 : Covers 897 961 :=
  block (lo := 897) [
    2, 4, 4, 5, 0, 1, 2, 37, 4, 0, 1, 7, 3, 4, 10, 0, 1, 19, 3, 0, 1, 2, 13, 4, 5, 28, 7, 0,
    1, 10, 3, 34, 28, 14, 0, 1, 2, 0, 1, 0, 0, 1, 0, 0, 1, 2, 4, 4, 0, 1, 10, 11, 13, 10, 0,
    1, 16, 0, 1, 22, 0, 1, 19, 3] rfl

set_option maxRecDepth 8192 in
private theorem widths_961_1024 : Covers 961 1025 :=
  block (lo := 961) [
    10, 22, 9, 7, 28, 0, 0, 1, 2, 13, 31, 5, 7, 7, 0, 0, 1, 2, 4, 4, 6, 25, 7, 8, 10, 10, 0,
    1, 13, 0, 1, 25, 6, 0, 1, 2, 0, 1, 0, 0, 1, 0, 1, 4, 3, 0, 1, 2, 0, 1, 2, 10, 4, 0, 0, 1,
    2, 4, 13, 0, 1, 7, 9, 4] rfl

set_option maxRecDepth 8192 in
private theorem widths_1025_1088 : Covers 1025 1089 :=
  block (lo := 1025) [
    10, 6, 0, 1, 2, 10, 16, 0, 1, 28, 0, 1, 10, 6, 4, 13, 0, 0, 1, 0, 0, 1, 2, 4, 4, 0, 1, 10,
    11, 13, 40, 0, 0, 1, 2, 4, 16, 5, 7, 7, 0, 0, 1, 2, 0, 1, 0, 0, 1, 2, 19, 7, 0, 1, 13, 3,
    0, 1, 2, 7, 4, 30, 10, 7] rfl

set_option maxRecDepth 8192 in
private theorem widths_1089_1152 : Covers 1089 1153 :=
  block (lo := 1089) [
    8, 0, 1, 2, 16, 4, 5, 55, 7, 17, 28, 10, 20, 0, 1, 0, 1, 16, 0, 1, 7, 3, 0, 1, 2, 7, 4, 5,
    10, 7, 0, 0, 1, 0, 1, 13, 3, 0, 1, 2, 79, 4, 5, 10, 7, 0, 0, 1, 0, 1, 4, 3, 0, 1, 2, 0, 1,
    2, 0, 1, 0, 1, 10, 3] rfl

set_option maxRecDepth 8192 in
private theorem widths_1153_1216 : Covers 1153 1217 :=
  block (lo := 1153) [
    4, 7, 0, 0, 1, 2, 22, 4, 5, 7, 7, 8, 10, 10, 0, 1, 13, 0, 0, 1, 2, 0, 1, 0, 1, 4, 0, 1, 7,
    3, 4, 28, 6, 0, 1, 2, 0, 1, 0, 0, 1, 2, 0, 1, 0, 1, 4, 0, 1, 7, 6, 4, 10, 0, 1, 16, 0, 1,
    22, 0, 1, 19, 3, 10] rfl

set_option maxRecDepth 8192 in
private theorem widths_1217_1280 : Covers 1217 1281 :=
  block (lo := 1217) [
    25, 6, 0, 1, 0, 1, 4, 0, 1, 7, 3, 4, 58, 0, 1, 88, 14, 0, 1, 2, 0, 1, 0, 1, 22, 3, 19, 49,
    6, 7, 10, 9, 19, 13, 17, 0, 1, 2, 16, 67, 5, 19, 7, 8, 0, 1, 2, 34, 4, 0, 1, 16, 3, 0, 1,
    0, 1, 4, 0, 0, 1, 2, 0, 1] rfl

set_option maxRecDepth 8192 in
private theorem widths_1281_1344 : Covers 1281 1345 :=
  block (lo := 1281) [
    2, 7, 4, 8, 10, 7, 12, 16, 28, 0, 1, 13, 14, 4, 16, 0, 0, 1, 2, 4, 25, 5, 7, 34, 0, 1, 10,
    11, 0, 1, 0, 1, 34, 3, 4, 7, 0, 1, 22, 3, 16, 13, 6, 0, 1, 2, 37, 4, 0, 0, 1, 0, 1, 37, 3,
    0, 1, 2, 0, 1, 2, 0, 1, 0] rfl

set_option maxRecDepth 8192 in
private theorem widths_1345_1408 : Covers 1345 1409 :=
  block (lo := 1345) [
    0, 1, 0, 1, 4, 0, 1, 7, 6, 0, 1, 0, 0, 1, 2, 0, 1, 2, 7, 4, 0, 0, 1, 2, 13, 4, 0, 1, 7, 3,
    0, 1, 0, 1, 4, 3, 10, 7, 6, 0, 1, 2, 10, 4, 0, 1, 7, 3, 4, 28, 0, 0, 1, 2, 0, 1, 0, 0, 1,
    2, 4, 7, 5, 7] rfl

set_option maxRecDepth 8192 in
private theorem widths_1409_1472 : Covers 1409 1473 :=
  block (lo := 1409) [
    13, 0, 1, 28, 14, 4, 13, 6, 0, 1, 0, 1, 22, 0, 1, 22, 3, 0, 1, 2, 0, 1, 0, 1, 4, 3, 4, 7,
    15, 7, 22, 0, 1, 13, 14, 0, 1, 2, 7, 4, 0, 1, 55, 0, 1, 37, 0, 1, 13, 9, 0, 1, 2, 7, 4, 0,
    1, 7, 3, 4, 67, 0, 1, 13] rfl

set_option maxRecDepth 8192 in
private theorem widths_1473_1536 : Covers 1473 1537 :=
  block (lo := 1473) [
    21, 19, 16, 6, 0, 1, 0, 1, 22, 0, 1, 7, 0, 0, 1, 2, 4, 4, 5, 7, 16, 8, 10, 10, 12, 16, 13,
    0, 0, 1, 2, 4, 4, 0, 1, 22, 3, 0, 1, 0, 1, 4, 3, 10, 7, 6, 0, 1, 0, 1, 22, 3, 0, 1, 2, 16,
    4, 5, 0, 1, 2, 0, 1, 2] rfl

set_option maxRecDepth 8192 in
private theorem widths_1537_1600 : Covers 1537 1601 :=
  block (lo := 1537) [
    37, 4, 27, 0, 1, 0, 1, 43, 0, 1, 7, 6, 4, 10, 6, 10, 19, 9, 0, 1, 2, 16, 4, 0, 0, 1, 2, 4,
    31, 5, 25, 7, 0, 1, 10, 3, 4, 13, 6, 7, 22, 17, 19, 25, 12, 0, 1, 0, 0, 1, 2, 4, 4, 8, 0,
    1, 2, 0, 1, 0, 1, 4, 3, 16] rfl

set_option maxRecDepth 8192 in
private theorem widths_1601_1664 : Covers 1601 1665 :=
  block (lo := 1601) [
    7, 0, 1, 13, 0, 1, 13, 12, 0, 1, 0, 1, 4, 3, 0, 1, 2, 16, 4, 5, 10, 7, 12, 13, 70, 0, 0,
    1, 0, 0, 1, 2, 4, 4, 5, 0, 1, 2, 13, 4, 5, 13, 7, 14, 16, 10, 17, 19, 13, 0, 0, 1, 2, 0,
    1, 2, 0, 1, 2, 0, 1, 0, 1, 4] rfl

set_option maxRecDepth 8192 in
private theorem widths_1665_1728 : Covers 1665 1729 :=
  block (lo := 1665) [
    0, 0, 1, 2, 4, 10, 5, 0, 1, 0, 1, 10, 3, 4, 7, 0, 0, 1, 2, 22, 4, 0, 0, 1, 2, 4, 31, 5, 7,
    7, 0, 0, 1, 2, 4, 4, 5, 7, 16, 0, 1, 10, 0, 1, 22, 3, 7, 55, 9, 7, 28, 20, 0, 1, 2, 16,
    25, 5, 49, 52, 0, 1, 10, 11] rfl

set_option maxRecDepth 8192 in
private theorem widths_1729_1792 : Covers 1729 1793 :=
  block (lo := 1729) [
    0, 1, 0, 0, 1, 0, 0, 1, 2, 4, 4, 5, 7, 7, 11, 13, 10, 0, 1, 16, 3, 0, 1, 2, 7, 19, 5, 0,
    1, 2, 0, 1, 2, 28, 4, 0, 0, 1, 0, 1, 4, 0, 0, 1, 2, 0, 1, 2, 7, 4, 0, 0, 1, 2, 4, 4, 5, 0,
    1, 2, 43, 4, 0, 0] rfl

set_option maxRecDepth 8192 in
private theorem widths_1793_1856 : Covers 1793 1857 :=
  block (lo := 1793) [
    1, 2, 4, 16, 0, 1, 7, 3, 22, 10, 6, 0, 1, 2, 0, 1, 0, 1, 7, 0, 1, 22, 3, 0, 1, 2, 0, 1, 2,
    0, 1, 2, 28, 7, 5, 37, 13, 0, 1, 10, 11, 4, 13, 0, 0, 1, 0, 1, 25, 3, 4, 7, 6, 0, 1, 2, 0,
    1, 0, 1, 4, 3, 0, 1] rfl

set_option maxRecDepth 8192 in
private theorem widths_1857_1920 : Covers 1857 1921 :=
  block (lo := 1857) [
    2, 7, 13, 0, 1, 7, 17, 0, 1, 2, 0, 1, 2, 0, 1, 2, 37, 4, 5, 46, 7, 11, 19, 10, 0, 1, 16,
    0, 0, 1, 2, 4, 4, 0, 1, 22, 12, 13, 10, 6, 0, 1, 0, 1, 16, 0, 1, 19, 3, 16, 10, 6, 7, 25,
    0, 0, 1, 2, 31, 52, 0, 1, 7, 3] rfl

set_option maxRecDepth 8192 in
private theorem widths_1921_1984 : Covers 1921 1985 :=
  block (lo := 1921) [
    10, 52, 11, 0, 1, 0, 0, 1, 2, 4, 67, 0, 1, 22, 3, 10, 10, 6, 0, 1, 0, 1, 16, 3, 0, 1, 2,
    16, 4, 5, 10, 7, 14, 0, 1, 0, 1, 4, 0, 0, 1, 0, 1, 19, 0, 0, 1, 2, 4, 4, 5, 0, 1, 0, 1,
    10, 3, 16, 7, 6, 22, 10, 9, 0] rfl

set_option maxRecDepth 8192 in
private theorem widths_1985_2048 : Covers 1985 2049 :=
  block (lo := 1985) [
    1, 2, 13, 4, 17, 16, 7, 8, 19, 28, 0, 1, 25, 14, 34, 40, 0, 0, 1, 0, 1, 22, 0, 1, 43, 0,
    0, 1, 2, 0, 1, 2, 7, 4, 8, 10, 7, 18, 16, 13, 0, 0, 1, 2, 0, 1, 2, 22, 4, 8, 10, 10, 0, 1,
    37, 0, 1, 28, 6, 4, 16, 0, 0, 1] rfl

set_option maxRecDepth 8192 in
private theorem widths_2049_2112 : Covers 2049 2113 :=
  block (lo := 2049) [
    2, 0, 1, 2, 16, 4, 5, 0, 1, 2, 13, 4, 5, 97, 7, 0, 0, 1, 0, 1, 13, 0, 1, 7, 6, 4, 25, 6,
    0, 1, 0, 0, 1, 2, 16, 4, 5, 7, 37, 11, 0, 1, 2, 25, 4, 29, 25, 7, 17, 19, 19, 11, 0, 1, 2,
    64, 4, 0, 1, 7, 0, 0, 1, 2] rfl

set_option maxRecDepth 8192 in
private theorem widths_2113_2176 : Covers 2113 2177 :=
  block (lo := 2113) [
    4, 4, 0, 0, 1, 2, 4, 4, 0, 0, 1, 2, 10, 16, 0, 1, 7, 0, 0, 1, 2, 4, 4, 0, 0, 1, 2, 4, 10,
    0, 1, 13, 0, 1, 25, 6, 0, 1, 2, 10, 31, 9, 10, 7, 8, 16, 49, 15, 16, 13, 14, 0, 1, 2, 22,
    4, 0, 0, 1, 2, 4, 43, 0, 1] rfl

set_option maxRecDepth 8192 in
private theorem widths_2177_2240 : Covers 2177 2241 :=
  block (lo := 2177) [
    7, 9, 0, 1, 2, 0, 1, 2, 10, 22, 0, 1, 7, 3, 16, 10, 6, 7, 13, 0, 1, 19, 0, 1, 31, 3, 4,
    34, 0, 1, 25, 12, 22, 28, 0, 0, 1, 2, 4, 85, 5, 7, 7, 8, 0, 1, 2, 0, 1, 0, 1, 4, 0, 1, 7,
    0, 1, 13, 3, 7, 55, 9, 7, 16] rfl

set_option maxRecDepth 8192 in
private theorem widths_2241_2304 : Covers 2241 2305 :=
  block (lo := 2241) [
    0, 0, 1, 2, 4, 25, 0, 1, 67, 3, 40, 28, 6, 0, 1, 2, 0, 1, 0, 0, 1, 0, 1, 4, 3, 7, 10, 6,
    37, 10, 12, 10, 16, 0, 0, 1, 2, 4, 22, 5, 0, 1, 2, 0, 1, 2, 28, 4, 14, 16, 10, 0, 1, 19,
    3, 0, 1, 2, 0, 1, 2, 0, 1, 2] rfl

set_option maxRecDepth 8192 in
private theorem widths_2305_2368 : Covers 2305 2369 :=
  block (lo := 2305) [
    13, 7, 5, 16, 7, 8, 0, 1, 2, 22, 4, 5, 43, 7, 0, 0, 1, 0, 1, 4, 0, 0, 1, 2, 0, 1, 2, 0, 1,
    2, 10, 7, 0, 1, 7, 0, 1, 13, 11, 4, 13, 0, 1, 19, 3, 4, 31, 0, 1, 22, 3, 10, 25, 6, 7, 31,
    0, 0, 1, 2, 0, 1, 0, 1] rfl

set_option maxRecDepth 8192 in
private theorem widths_2369_2432 : Covers 2369 2433 :=
  block (lo := 2369) [
    4, 3, 10, 7, 6, 7, 10, 0, 1, 16, 3, 0, 1, 2, 7, 19, 5, 10, 7, 27, 22, 10, 15, 0, 1, 0, 0,
    1, 0, 1, 4, 0, 0, 1, 2, 4, 10, 5, 0, 1, 0, 1, 10, 3, 4, 7, 8, 0, 1, 2, 22, 4, 5, 13, 7, 8,
    25, 10, 32, 31, 13, 21, 0, 1] rfl

set_option maxRecDepth 8192 in
private theorem widths_2433_2496 : Covers 2433 2497 :=
  block (lo := 2433) [
    2, 37, 4, 0, 1, 31, 0, 1, 10, 3, 4, 13, 0, 1, 55, 9, 4, 19, 6, 0, 1, 2, 0, 1, 2, 22, 4, 0,
    1, 7, 11, 4, 10, 0, 0, 1, 0, 1, 16, 0, 1, 7, 3, 0, 1, 2, 0, 1, 2, 10, 4, 0, 0, 1, 0, 1,
    13, 3, 7, 7, 6, 0, 1, 2] rfl

set_option maxRecDepth 8192 in
private theorem widths_2497_2560 : Covers 2497 2561 :=
  block (lo := 2497) [
    0, 1, 2, 0, 1, 0, 1, 4, 0, 0, 1, 2, 4, 10, 0, 0, 1, 2, 4, 31, 5, 7, 7, 0, 1, 10, 11, 13,
    19, 0, 1, 16, 3, 0, 1, 2, 7, 4, 9, 10, 7, 26, 0, 1, 0, 1, 4, 0, 1, 7, 3, 4, 52, 0, 0, 1,
    2, 0, 1, 2, 0, 1, 2, 0] rfl

set_option maxRecDepth 8192 in
private theorem widths_2561_2624 : Covers 2561 2625 :=
  block (lo := 2561) [
    1, 2, 22, 4, 5, 61, 7, 11, 49, 10, 11, 22, 16, 0, 1, 16, 0, 1, 19, 3, 40, 28, 6, 0, 1, 0,
    1, 4, 3, 0, 1, 2, 7, 37, 0, 1, 37, 14, 0, 1, 2, 7, 4, 9, 0, 1, 2, 31, 4, 5, 37, 7, 36, 0,
    1, 0, 0, 1, 0, 1, 7, 3, 4, 7] rfl

set_option maxRecDepth 8192 in
private theorem widths_2625_2688 : Covers 2625 2689 :=
  block (lo := 2625) [
    6, 7, 10, 12, 43, 16, 0, 1, 16, 3, 4, 22, 0, 1, 34, 0, 0, 1, 2, 4, 4, 5, 7, 31, 0, 1, 37,
    0, 1, 13, 0, 1, 97, 9, 4, 19, 6, 0, 1, 2, 10, 25, 0, 1, 109, 3, 16, 10, 6, 0, 1, 0, 1, 16,
    3, 4, 7, 8, 34, 22, 9, 10, 13, 14] rfl

set_option maxRecDepth 8192 in
private theorem widths_2689_2752 : Covers 2689 2753 :=
  block (lo := 2689) [
    13, 73, 0, 1, 19, 0, 1, 22, 0, 1, 82, 0, 1, 88, 6, 0, 1, 2, 0, 1, 0, 0, 1, 2, 22, 4, 5, 0,
    1, 2, 0, 1, 0, 0, 1, 2, 0, 1, 2, 7, 4, 5, 10, 22, 11, 13, 10, 0, 1, 16, 0, 0, 1, 0, 1, 4,
    3, 37, 7, 6, 7, 10, 0, 0] rfl

set_option maxRecDepth 8192 in
private theorem widths_2753_2816 : Covers 2753 2817 :=
  block (lo := 2753) [
    1, 0, 1, 31, 3, 4, 7, 0, 0, 1, 2, 0, 1, 0, 1, 4, 3, 4, 7, 8, 22, 13, 14, 10, 25, 12, 0, 1,
    2, 0, 1, 2, 0, 1, 0, 1, 4, 3, 0, 1, 2, 7, 4, 0, 1, 7, 3, 4, 10, 15, 7, 13, 9, 46, 22, 17,
    43, 25, 15, 0, 1, 2, 49, 25] rfl

set_option maxRecDepth 8192 in
private theorem widths_2817_2880 : Covers 2817 2881 :=
  block (lo := 2817) [
    5, 22, 7, 0, 0, 1, 2, 0, 1, 0, 0, 1, 0, 0, 1, 2, 4, 4, 0, 1, 10, 11, 13, 16, 6, 0, 1, 2,
    0, 1, 0, 1, 4, 3, 0, 1, 2, 58, 4, 0, 1, 16, 0, 1, 10, 3, 4, 22, 6, 7, 22, 12, 0, 1, 0, 0,
    1, 2, 0, 1, 2, 7, 4, 5] rfl

set_option maxRecDepth 8192 in
private theorem widths_2881_2944 : Covers 2881 2945 :=
  block (lo := 2881) [
    10, 7, 12, 49, 10, 11, 28, 16, 14, 0, 1, 0, 1, 4, 3, 0, 1, 2, 7, 4, 0, 1, 7, 0, 1, 10, 0,
    1, 19, 3, 0, 1, 2, 0, 1, 2, 25, 4, 8, 0, 1, 0, 1, 4, 0, 0, 1, 2, 0, 1, 0, 1, 4, 0, 0, 1,
    2, 4, 4, 0, 0, 1, 2, 13] rfl

set_option maxRecDepth 8192 in
private theorem widths_2945_3008 : Covers 2945 3009 :=
  block (lo := 2945) [
    4, 5, 7, 7, 0, 1, 10, 0, 1, 13, 3, 22, 22, 6, 7, 19, 12, 0, 1, 0, 1, 25, 3, 4, 7, 0, 1,
    10, 9, 4, 13, 35, 0, 1, 2, 10, 46, 5, 34, 64, 8, 16, 10, 11, 37, 13, 0, 1, 16, 0, 1, 76,
    3, 4, 64, 6, 7, 40, 9, 0, 1, 0, 1, 4] rfl

set_option maxRecDepth 8192 in
private theorem widths_3009_3072 : Covers 3009 3073 :=
  block (lo := 3009) [
    3, 4, 7, 8, 7, 37, 0, 1, 13, 14, 0, 1, 2, 0, 1, 0, 1, 85, 0, 1, 7, 3, 7, 10, 6, 0, 1, 2,
    0, 1, 2, 0, 1, 2, 16, 4, 0, 0, 1, 2, 43, 4, 0, 1, 7, 3, 4, 10, 0, 1, 13, 3, 0, 1, 2, 7, 4,
    0, 0, 1, 2, 13, 10, 0] rfl

set_option maxRecDepth 8192 in
private theorem widths_3073_3136 : Covers 3073 3137 :=
  block (lo := 3073) [
    1, 7, 3, 0, 1, 2, 7, 4, 20, 0, 1, 2, 19, 10, 0, 1, 13, 3, 76, 10, 6, 7, 28, 20, 10, 22, 0,
    0, 1, 0, 1, 4, 3, 0, 1, 2, 0, 1, 0, 1, 4, 3, 0, 1, 2, 7, 13, 5, 55, 7, 17, 0, 1, 2, 25, 4,
    0, 1, 16, 0, 1, 19, 0, 0] rfl

set_option maxRecDepth 8192 in
private theorem widths_3137_3200 : Covers 3137 3201 :=
  block (lo := 3137) [
    1, 2, 0, 1, 2, 7, 4, 0, 1, 7, 3, 4, 13, 0, 0, 1, 2, 19, 4, 0, 1, 52, 0, 1, 37, 0, 1, 13,
    0, 1, 28, 6, 0, 1, 2, 0, 1, 2, 10, 7, 0, 1, 28, 0, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 16,
    4, 0, 1, 7, 11, 0, 1] rfl

set_option maxRecDepth 8192 in
private theorem widths_3201_3264 : Covers 3201 3265 :=
  block (lo := 3201) [
    2, 22, 19, 9, 10, 7, 8, 31, 19, 15, 0, 1, 2, 0, 1, 2, 22, 4, 24, 25, 7, 8, 46, 34, 0, 0,
    1, 2, 4, 4, 5, 7, 7, 8, 0, 1, 0, 1, 4, 3, 0, 1, 2, 67, 10, 0, 1, 7, 3, 4, 10, 17, 7, 13,
    9, 10, 22, 12, 13, 19, 0, 1, 22, 3] rfl

set_option maxRecDepth 8192 in
private theorem widths_3265_3328 : Covers 3265 3329 :=
  block (lo := 3265) [
    0, 1, 2, 31, 4, 9, 10, 7, 12, 0, 1, 0, 0, 1, 2, 19, 7, 0, 1, 7, 0, 0, 1, 2, 0, 1, 0, 1, 4,
    3, 4, 10, 8, 7, 22, 0, 1, 25, 12, 0, 1, 2, 7, 19, 9, 0, 1, 2, 22, 4, 5, 16, 7, 27, 0, 1,
    2, 97, 4, 14, 25, 7, 0, 1] rfl

set_option maxRecDepth 8192 in
private theorem widths_3329_3392 : Covers 3329 3393 :=
  block (lo := 3329) [
    43, 0, 0, 1, 2, 4, 4, 5, 0, 1, 2, 0, 1, 2, 16, 4, 0, 0, 1, 2, 4, 13, 0, 0, 1, 2, 0, 1, 2,
    7, 4, 0, 1, 10, 12, 19, 10, 6, 0, 1, 0, 1, 16, 3, 4, 19, 6, 31, 10, 9, 19, 13, 0, 0, 1, 2,
    100, 40, 5, 7, 22, 0, 0, 1] rfl

set_option maxRecDepth 8192 in
private theorem widths_3393_3456 : Covers 3393 3457 :=
  block (lo := 3393) [
    2, 4, 4, 0, 0, 1, 2, 4, 70, 0, 1, 13, 3, 10, 25, 6, 7, 13, 15, 0, 1, 0, 0, 1, 0, 1, 4, 3,
    0, 1, 2, 7, 4, 5, 10, 7, 0, 1, 10, 0, 1, 13, 0, 0, 1, 2, 4, 4, 5, 0, 1, 2, 10, 10, 5, 16,
    7, 0, 1, 55, 11, 0, 1, 0] rfl

set_option maxRecDepth 8192 in
private theorem widths_3457_3520 : Covers 3457 3521 :=
  block (lo := 3457) [
    1, 4, 0, 1, 7, 3, 4, 28, 6, 10, 13, 12, 19, 16, 12, 13, 31, 0, 0, 1, 2, 4, 4, 0, 0, 1, 2,
    0, 1, 0, 1, 4, 0, 1, 10, 0, 1, 58, 3, 0, 1, 2, 0, 1, 0, 1, 4, 3, 4, 7, 0, 1, 13, 0, 1, 37,
    6, 0, 1, 2, 25, 19, 9, 0] rfl

set_option maxRecDepth 8192 in
private theorem widths_3521_3584 : Covers 3521 3585 :=
  block (lo := 3521) [
    1, 0, 1, 4, 3, 16, 7, 6, 0, 1, 2, 10, 4, 12, 0, 1, 2, 31, 124, 0, 1, 7, 14, 4, 10, 6, 7,
    19, 9, 28, 16, 0, 1, 19, 0, 1, 37, 6, 4, 31, 0, 1, 49, 0, 0, 1, 2, 4, 4, 5, 7, 118, 21,
    19, 10, 0, 1, 79, 3, 0, 1, 2, 7, 4] rfl

set_option maxRecDepth 8192 in
private theorem widths_3585_3648 : Covers 3585 3649 :=
  block (lo := 3585) [
    9, 10, 22, 12, 0, 1, 2, 37, 4, 0, 1, 7, 0, 1, 34, 3, 7, 13, 9, 0, 1, 0, 0, 1, 2, 0, 1, 2,
    7, 4, 0, 1, 7, 11, 0, 1, 2, 0, 1, 0, 1, 7, 0, 1, 7, 3, 16, 10, 6, 28, 16, 12, 10, 16, 24,
    13, 22, 0, 1, 34, 3, 40, 25, 6] rfl

set_option maxRecDepth 8192 in
private theorem widths_3649_3712 : Covers 3649 3713 :=
  block (lo := 3649) [
    0, 1, 2, 10, 4, 0, 0, 1, 2, 34, 4, 5, 0, 1, 2, 49, 10, 0, 0, 1, 2, 4, 22, 5, 19, 7, 0, 0,
    1, 2, 13, 4, 5, 7, 7, 8, 0, 1, 2, 34, 4, 14, 16, 7, 17, 19, 10, 11, 0, 1, 2, 34, 16, 5,
    37, 7, 8, 0, 1, 2, 0, 1, 2, 58] rfl

set_option maxRecDepth 8192 in
private theorem widths_3713_3776 : Covers 3713 3777 :=
  block (lo := 3713) [
    4, 17, 40, 7, 0, 1, 13, 3, 115, 37, 6, 7, 16, 0, 1, 19, 0, 0, 1, 2, 4, 4, 5, 7, 7, 9, 0,
    1, 0, 1, 4, 0, 0, 1, 2, 4, 19, 0, 1, 13, 14, 0, 1, 2, 7, 4, 0, 1, 22, 0, 1, 19, 0, 1, 22,
    9, 0, 1, 0, 1, 4, 0, 0, 1] rfl

set_option maxRecDepth 8192 in
private theorem widths_3777_3840 : Covers 3777 3841 :=
  block (lo := 3777) [
    2, 4, 4, 0, 0, 1, 2, 13, 4, 5, 0, 1, 0, 1, 16, 0, 1, 7, 0, 0, 1, 2, 4, 4, 5, 0, 1, 0, 1,
    10, 3, 4, 7, 6, 0, 1, 2, 19, 4, 27, 13, 22, 8, 0, 1, 0, 1, 4, 0, 1, 7, 6, 4, 10, 6, 7, 22,
    12, 0, 1, 0, 1, 4, 3] rfl

set_option maxRecDepth 8192 in
private theorem widths_3841_3904 : Covers 3841 3905 :=
  block (lo := 3841) [
    0, 1, 2, 0, 1, 0, 1, 4, 3, 0, 1, 0, 1, 19, 3, 10, 7, 6, 0, 1, 2, 0, 1, 0, 1, 25, 3, 16, 7,
    6, 0, 1, 2, 22, 13, 5, 0, 1, 0, 0, 1, 2, 4, 4, 5, 7, 10, 11, 37, 10, 11, 13, 16, 17, 0, 1,
    0, 1, 4, 3, 22, 7, 6, 7] rfl

set_option maxRecDepth 8192 in
private theorem widths_3905_3968 : Covers 3905 3969 :=
  block (lo := 3905) [
    25, 11, 10, 31, 0, 1, 16, 0, 1, 37, 0, 1, 58, 21, 4, 25, 0, 1, 61, 3, 4, 31, 0, 1, 34, 3,
    10, 73, 12, 0, 1, 2, 0, 1, 0, 0, 1, 0, 1, 4, 3, 25, 7, 6, 7, 10, 0, 1, 19, 0, 1, 16, 3, 4,
    19, 0, 1, 22, 9, 0, 1, 2, 0, 1] rfl

set_option maxRecDepth 8192 in
private theorem widths_3969_4032 : Covers 3969 4033 :=
  block (lo := 3969) [
    0, 1, 37, 3, 19, 7, 0, 0, 1, 2, 4, 16, 5, 0, 1, 2, 10, 10, 5, 19, 7, 8, 16, 10, 11, 19,
    28, 20, 0, 1, 2, 31, 61, 5, 34, 7, 0, 0, 1, 2, 0, 1, 2, 7, 4, 8, 10, 10, 12, 49, 37, 0, 1,
    13, 14, 4, 16, 6, 0, 1, 2, 0, 1, 2] rfl

set_option maxRecDepth 8192 in
private theorem widths_4033_4096 : Covers 4033 4097 :=
  block (lo := 4033) [
    79, 4, 0, 1, 10, 11, 4, 10, 0, 1, 16, 0, 0, 1, 0, 1, 4, 3, 0, 1, 2, 7, 4, 0, 1, 7, 0, 1,
    10, 0, 1, 13, 3, 7, 22, 6, 13, 19, 12, 10, 46, 0, 1, 25, 3, 16, 28, 6, 0, 1, 2, 0, 1, 0,
    1, 4, 3, 0, 1, 2, 19, 4, 5, 0] rfl

theorem finite_widths : OMA.R_grid_prime_labeling_R1_H1_R1.H1 := by
  have h : Covers 1 4097 :=
    (join (join (join (join (join (join widths_1_64 widths_65_128) (join widths_129_192 widths_193_256)) (join (join widths_257_320 widths_321_384) (join widths_385_448 widths_449_512))) (join (join (join widths_513_576 widths_577_640) (join widths_641_704 widths_705_768)) (join (join widths_769_832 widths_833_896) (join widths_897_960 widths_961_1024)))) (join (join (join (join widths_1025_1088 widths_1089_1152) (join widths_1153_1216 widths_1217_1280)) (join (join widths_1281_1344 widths_1345_1408) (join widths_1409_1472 widths_1473_1536))) (join (join (join widths_1537_1600 widths_1601_1664) (join widths_1665_1728 widths_1729_1792)) (join (join widths_1793_1856 widths_1857_1920) (join widths_1921_1984 widths_1985_2048))))) (join (join (join (join (join widths_2049_2112 widths_2113_2176) (join widths_2177_2240 widths_2241_2304)) (join (join widths_2305_2368 widths_2369_2432) (join widths_2433_2496 widths_2497_2560))) (join (join (join widths_2561_2624 widths_2625_2688) (join widths_2689_2752 widths_2753_2816)) (join (join widths_2817_2880 widths_2881_2944) (join widths_2945_3008 widths_3009_3072)))) (join (join (join (join widths_3073_3136 widths_3137_3200) (join widths_3201_3264 widths_3265_3328)) (join (join widths_3329_3392 widths_3393_3456) (join widths_3457_3520 widths_3521_3584))) (join (join (join widths_3585_3648 widths_3649_3712) (join widths_3713_3776 widths_3777_3840)) (join (join widths_3841_3904 widths_3905_3968) (join widths_3969_4032 widths_4033_4096))))))
  intro n hn hl
  exact h n hn (by omega)

end LadderCutCertificate

theorem OMA.solution : OMA.R_grid_prime_labeling_R1_H1_R1.H1 :=
  LadderCutCertificate.finite_widths
