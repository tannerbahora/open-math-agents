import OMAReductions.R_oeis_a216539_R1_H2_R1
import Mathlib

/-! A composite endpoint supplies a proper divisor. For a prime endpoint
the table supplies a common difference. Primality above 256 is certified
by coprimality to 256!, since all numbers tested are at most 65536. -/

namespace A216539Certificate
open OMA.S_oeis_a216539 OMA.R_oeis_a216539_R1_H2_R1

private def M : ℕ := 857817775342842654119082271681232625157781520279485619859655650377269452553147589377440291360451408450375885342336584306157196834693696475322289288497426025679637332563368786442675207626794560187968867971521143307702077526646451464709187326100832876325702818980773671781454170250523018608495319068138257481070252817559459476987034665712738139286205234756808218860701203611083152093501947437109101726968262861606263662435022840944191408424615936000000000000000000000000000000000000000000000000000000000000000

private theorem factorial_value : Nat.factorial 256 = M := by decide +kernel

private def primeFlag (v : ℕ) : Bool :=
  if v ≤ 256 then decide v.Prime else v.gcd M == 1

private theorem prime_of_flag {v : ℕ} (h : primeFlag v = true) (hb : v ≤ 65536) : v.Prime := by
  unfold primeFlag at h
  split at h
  · simpa using h
  · rename_i hlarge
    have hg : v.gcd M = 1 := by simpa using h
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by omega, ?_⟩
    intro a ha hle hd
    have hs : v.sqrt < 257 := Nat.sqrt_lt.mpr (by omega)
    have hfac : a ∣ Nat.factorial 256 := Nat.dvd_factorial (by omega) (by omega)
    rw [factorial_value] at hfac
    have hgcd := Nat.dvd_gcd hd hfac
    rw [hg, Nat.dvd_one] at hgcd
    omega

private def good (p code : ℕ) : Bool :=
  let w := code / 2
  if code % 2 = 1 then decide (1 < w ∧ w < p ∧ p % w = 0)
  else decide (0 < w ∧ 2*w < p) && primeFlag (p-2*w) && primeFlag (p-w)

private theorem ap_of_good {p code : ℕ} (h : good p code = true)
    (hb : p ≤ 65536) (hp : p.Prime) : HasAP 3 p := by
  unfold good at h
  dsimp only at h
  split at h
  · obtain ⟨hw,hw',hmod⟩ : 1 < code / 2 ∧ code / 2 < p ∧ p % (code / 2) = 0 := of_decide_eq_true h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with he | he <;> omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hd,hb'⟩,hq⟩,hm⟩ := h
    let d := code / 2
    change 0 < d at hd
    change 2*d < p at hb'
    have hq' := prime_of_flag hq (by omega)
    have hm' := prime_of_flag hm (by omega)
    exact make_ap hp hq' (d:=d) (by rwa [show p-2*d+d = p-d by omega]) hd (by omega)

private def Covers (lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < hi → (2*i+1).Prime → HasAP 3 (2*i+1)

private def checkFrom (lo : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => good (2*lo+1) d && checkFrom (lo+1) ds

private theorem block {lo : ℕ} (rows : List ℕ) (check : checkFrom lo rows = true)
    (bound : lo+rows.length ≤ 32768) : Covers lo (lo + rows.length) := by
  induction rows generalizing lo with
  | nil => intro i hl hh; simp at hh; omega
  | cons d ds ih =>
    simp only [checkFrom, Bool.and_eq_true] at check
    simp only [List.length_cons] at bound ⊢
    intro i hl hh hp
    by_cases he : i = lo
    · subst i
      exact ap_of_good check.1 (by omega) hp
    · exact ih check.2 (by omega) i (by omega) (by omega) hp

private theorem join {a b c : ℕ} (ha : Covers a b) (hb : Covers b c) : Covers a c := by
  intro i lo hi hp
  by_cases h : i < b
  · exact ha i lo h hp
  · exact hb i (by omega) hi hp


set_option maxRecDepth 8192 in
private theorem checked_19_67 : Covers 19 67 :=
  block (lo := 19) [7, 24, 12, 7, 36, 15, 7, 12, 11, 7, 12, 48, 7, 11, 48, 7, 24, 12, 7, 15, 12, 7, 24, 11, 7, 36, 15, 7, 11, 36, 7, 60, 60, 7, 36, 12, 7, 12, 11, 7, 15, 23, 7, 11, 48, 7, 48, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_67_115 : Covers 67 115 :=
  block (lo := 67) [7, 48, 60, 7, 23, 11, 7, 36, 24, 7, 11, 60, 7, 15, 12, 7, 36, 27, 7, 72, 11, 7, 12, 84, 7, 11, 23, 7, 24, 84, 7, 48, 36, 7, 15, 11, 7, 23, 60, 7, 11, 15, 7, 27, 24, 7, 60, 36] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_115_163 : Covers 115 163 :=
  block (lo := 115) [7, 84, 11, 7, 12, 60, 7, 11, 27, 7, 24, 23, 7, 60, 15, 7, 12, 11, 7, 12, 60, 7, 11, 96, 7, 24, 12, 7, 15, 35, 7, 24, 11, 7, 27, 15, 7, 11, 156, 7, 60, 72, 7, 48, 23, 7, 35, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_163_211 : Covers 163 211 :=
  block (lo := 163) [7, 15, 48, 7, 11, 60, 7, 23, 15, 7, 108, 36, 7, 72, 11, 7, 12, 39, 7, 11, 36, 7, 15, 132, 7, 27, 12, 7, 72, 11, 7, 72, 35, 7, 11, 48, 7, 84, 27, 7, 23, 60, 7, 15, 11, 7, 36, 24] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_211_259 : Covers 211 259 :=
  block (lo := 211) [7, 11, 15, 7, 84, 24, 7, 39, 60, 7, 24, 11, 7, 60, 23, 7, 11, 36, 7, 60, 84, 7, 36, 15, 7, 23, 11, 7, 36, 27, 7, 11, 48, 7, 24, 35, 7, 15, 120, 7, 24, 11, 7, 60, 15, 7, 11, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_259_307 : Covers 259 307 :=
  block (lo := 259) [7, 60, 252, 7, 35, 47, 7, 27, 11, 7, 15, 84, 7, 11, 48, 7, 39, 15, 7, 96, 27, 7, 84, 11, 7, 12, 48, 7, 11, 156, 7, 15, 23, 7, 156, 39, 7, 72, 11, 7, 12, 60, 7, 11, 60, 7, 27, 12] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_307_355 : Covers 307 355 :=
  block (lo := 307) [7, 48, 12, 7, 15, 11, 7, 35, 24, 7, 11, 15, 7, 48, 24, 7, 60, 23, 7, 12, 11, 7, 12, 60, 7, 11, 47, 7, 23, 60, 7, 36, 15, 7, 84, 11, 7, 27, 60, 7, 11, 35, 7, 48, 39, 7, 15, 36] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_355_403 : Covers 355 403 :=
  block (lo := 355) [7, 47, 11, 7, 36, 15, 7, 11, 36, 7, 35, 120, 7, 23, 12, 7, 84, 11, 7, 15, 24, 7, 11, 48, 7, 84, 15, 7, 27, 36, 7, 180, 11, 7, 39, 23, 7, 11, 36, 7, 15, 27, 7, 156, 35, 7, 23, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_403_451 : Covers 403 451 :=
  block (lo := 403) [7, 132, 84, 7, 11, 39, 7, 24, 72, 7, 108, 120, 7, 15, 11, 7, 156, 59, 7, 11, 15, 7, 47, 84, 7, 36, 72, 7, 180, 11, 7, 23, 27, 7, 11, 48, 7, 84, 60, 7, 48, 15, 7, 39, 11, 7, 59, 35] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_451_499 : Covers 451 499 :=
  block (lo := 451) [7, 11, 48, 7, 48, 23, 7, 15, 132, 7, 27, 11, 7, 132, 15, 7, 11, 60, 7, 60, 47, 7, 36, 27, 7, 12, 11, 7, 15, 63, 7, 11, 60, 7, 60, 15, 7, 48, 23, 7, 12, 11, 7, 47, 108, 7, 11, 60] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_499_547 : Covers 499 547 :=
  block (lo := 499) [7, 15, 35, 7, 39, 180, 7, 60, 11, 7, 72, 24, 7, 11, 27, 7, 120, 24, 7, 35, 312, 7, 15, 11, 7, 36, 60, 7, 11, 15, 7, 84, 24, 7, 23, 36, 7, 59, 11, 7, 27, 47, 7, 11, 36, 7, 60, 60] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_547_595 : Covers 547 595 :=
  block (lo := 547) [7, 156, 15, 7, 12, 11, 7, 12, 23, 7, 11, 48, 7, 39, 60, 7, 15, 12, 7, 23, 11, 7, 35, 15, 7, 11, 63, 7, 120, 60, 7, 27, 39, 7, 132, 11, 7, 15, 84, 7, 11, 23, 7, 168, 15, 7, 156, 59] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_595_643 : Covers 595 643 :=
  block (lo := 595) [7, 12, 11, 7, 23, 168, 7, 11, 35, 7, 15, 84, 7, 108, 47, 7, 60, 11, 7, 12, 60, 7, 11, 168, 7, 35, 23, 7, 59, 36, 7, 15, 11, 7, 72, 27, 7, 11, 15, 7, 63, 39, 7, 96, 156, 7, 120, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_643_691 : Covers 643 691 :=
  block (lo := 643) [7, 12, 120, 7, 11, 96, 7, 24, 12, 7, 48, 15, 7, 27, 11, 7, 36, 84, 7, 11, 48, 7, 23, 63, 7, 15, 27, 7, 35, 11, 7, 39, 15, 7, 11, 47, 7, 84, 59, 7, 180, 75, 7, 12, 11, 7, 15, 168] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_691_739 : Covers 691 739 :=
  block (lo := 691) [7, 11, 39, 7, 27, 15, 7, 23, 336, 7, 47, 11, 7, 180, 35, 7, 11, 27, 7, 15, 192, 7, 108, 216, 7, 132, 11, 7, 12, 23, 7, 11, 48, 7, 24, 252, 7, 63, 12, 7, 15, 11, 7, 27, 24, 7, 11, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_739_787 : Covers 739 787 :=
  block (lo := 739) [7, 108, 24, 7, 120, 36, 7, 12, 11, 7, 12, 39, 7, 11, 23, 7, 24, 35, 7, 75, 15, 7, 24, 11, 7, 23, 84, 7, 11, 59, 7, 47, 120, 7, 15, 120, 7, 60, 11, 7, 72, 15, 7, 11, 36, 7, 120, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_787_835 : Covers 787 835 :=
  block (lo := 787) [7, 39, 96, 7, 24, 11, 7, 15, 75, 7, 11, 108, 7, 228, 15, 7, 48, 60, 7, 12, 11, 7, 12, 24, 7, 11, 60, 7, 15, 47, 7, 36, 23, 7, 63, 11, 7, 35, 27, 7, 11, 60, 7, 23, 84, 7, 60, 12] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_835_883 : Covers 835 883 :=
  block (lo := 835) [7, 15, 11, 7, 47, 83, 7, 11, 15, 7, 39, 72, 7, 60, 72, 7, 27, 11, 7, 216, 59, 7, 11, 35, 7, 24, 60, 7, 23, 15, 7, 24, 11, 7, 75, 84, 7, 11, 48, 7, 35, 12, 7, 15, 12, 7, 83, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_883_931 : Covers 883 931 :=
  block (lo := 883) [7, 59, 15, 7, 11, 36, 7, 27, 60, 7, 180, 12, 7, 23, 11, 7, 15, 24, 7, 11, 27, 7, 204, 15, 7, 47, 35, 7, 204, 11, 7, 63, 84, 7, 11, 23, 7, 15, 39, 7, 228, 87, 7, 35, 11, 7, 23, 60] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_931_979 : Covers 931 979 :=
  block (lo := 931) [7, 11, 168, 7, 48, 12, 7, 180, 12, 7, 15, 11, 7, 156, 63, 7, 11, 15, 7, 24, 23, 7, 36, 47, 7, 12, 11, 7, 39, 35, 7, 11, 83, 7, 60, 132, 7, 27, 15, 7, 59, 11, 7, 36, 168, 7, 11, 39] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_979_1027 : Covers 979 1027 :=
  block (lo := 979) [7, 75, 27, 7, 15, 23, 7, 84, 11, 7, 132, 15, 7, 11, 108, 7, 23, 120, 7, 48, 12, 7, 180, 11, 7, 15, 24, 7, 11, 276, 7, 87, 15, 7, 48, 36, 7, 39, 11, 7, 132, 27, 7, 11, 47, 7, 15, 120] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_1027_1075 : Covers 1027 1075 :=
  block (lo := 1027) [7, 23, 59, 7, 132, 11, 7, 180, 39, 7, 11, 63, 7, 84, 132, 7, 48, 72, 7, 15, 11, 7, 36, 23, 7, 11, 15, 7, 24, 60, 7, 59, 27, 7, 23, 11, 7, 60, 264, 7, 11, 48, 7, 60, 12, 7, 39, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_1075_1123 : Covers 1075 1123 :=
  block (lo := 1075) [7, 24, 11, 7, 35, 48, 7, 11, 23, 7, 27, 83, 7, 15, 36, 7, 75, 11, 7, 23, 15, 7, 11, 27, 7, 63, 120, 7, 108, 95, 7, 144, 11, 7, 15, 84, 7, 11, 35, 7, 47, 15, 7, 168, 36, 7, 180, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_1123_1171 : Covers 1123 1171 :=
  block (lo := 1123) [7, 27, 240, 7, 11, 75, 7, 15, 63, 7, 60, 132, 7, 60, 11, 7, 87, 60, 7, 11, 36, 7, 59, 12, 7, 60, 23, 7, 15, 11, 7, 72, 60, 7, 11, 15, 7, 23, 47, 7, 27, 35, 7, 120, 11, 7, 132, 60] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_1171_1219 : Covers 1171 1219 :=
  block (lo := 1171) [7, 11, 108, 7, 84, 27, 7, 48, 15, 7, 35, 11, 7, 47, 60, 7, 11, 216, 7, 48, 12, 7, 15, 12, 7, 84, 11, 7, 132, 15, 7, 11, 59, 7, 60, 39, 7, 36, 83, 7, 12, 11, 7, 15, 23, 7, 11, 96] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_1219_1267 : Covers 1219 1267 :=
  block (lo := 1219) [7, 48, 15, 7, 48, 63, 7, 23, 11, 7, 36, 47, 7, 11, 156, 7, 15, 180, 7, 36, 75, 7, 27, 11, 7, 39, 95, 7, 11, 23, 7, 83, 132, 7, 47, 27, 7, 15, 11, 7, 23, 300, 7, 11, 15, 7, 108, 35] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_1267_1315 : Covers 1267 1315 :=
  block (lo := 1267) [7, 87, 36, 7, 132, 11, 7, 216, 168, 7, 11, 36, 7, 27, 23, 7, 35, 15, 7, 63, 11, 7, 240, 59, 7, 11, 27, 7, 348, 72, 7, 15, 47, 7, 39, 11, 7, 60, 15, 7, 11, 228, 7, 144, 87, 7, 75, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_1315_1363 : Covers 1315 1363 :=
  block (lo := 1315) [7, 24, 11, 7, 15, 39, 7, 11, 108, 7, 23, 15, 7, 48, 276, 7, 84, 11, 7, 35, 24, 7, 11, 60, 7, 15, 12, 7, 108, 12, 7, 60, 11, 7, 12, 75, 7, 11, 36, 7, 24, 192, 7, 23, 12, 7, 15, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_1363_1411 : Covers 1363 1411 :=
  block (lo := 1363) [7, 36, 24, 7, 11, 15, 7, 84, 27, 7, 83, 36, 7, 24, 11, 7, 63, 23, 7, 11, 36, 7, 35, 95, 7, 48, 15, 7, 23, 11, 7, 96, 84, 7, 11, 180, 7, 24, 12, 7, 15, 107, 7, 59, 11, 7, 132, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_1411_1459 : Covers 1411 1459 :=
  block (lo := 1411) [7, 11, 23, 7, 39, 84, 7, 36, 35, 7, 132, 11, 7, 15, 120, 7, 11, 108, 7, 84, 15, 7, 95, 39, 7, 27, 11, 7, 36, 87, 7, 11, 168, 7, 15, 23, 7, 36, 27, 7, 84, 11, 7, 12, 83, 7, 11, 60] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_1459_1507 : Covers 1459 1507 :=
  block (lo := 1459) [7, 47, 75, 7, 48, 59, 7, 15, 11, 7, 60, 35, 7, 11, 15, 7, 27, 204, 7, 60, 23, 7, 120, 11, 7, 12, 168, 7, 11, 27, 7, 23, 39, 7, 59, 15, 7, 83, 11, 7, 60, 168, 7, 11, 63, 7, 84, 47] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_1507_1555 : Covers 1507 1555 :=
  block (lo := 1507) [7, 15, 132, 7, 24, 11, 7, 27, 15, 7, 11, 36, 7, 84, 35, 7, 23, 96, 7, 87, 11, 7, 15, 24, 7, 11, 96, 7, 75, 15, 7, 35, 60, 7, 84, 11, 7, 132, 23, 7, 11, 39, 7, 15, 59, 7, 27, 60] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_1555_1603 : Covers 1555 1603 :=
  block (lo := 1555) [7, 23, 11, 7, 156, 84, 7, 11, 107, 7, 63, 27, 7, 96, 87, 7, 15, 11, 7, 95, 47, 7, 11, 15, 7, 59, 84, 7, 156, 120, 7, 39, 11, 7, 23, 120, 7, 11, 216, 7, 108, 63, 7, 47, 15, 7, 240, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_1603_1651 : Covers 1603 1651 :=
  block (lo := 1603) [7, 240, 27, 7, 11, 96, 7, 264, 23, 7, 15, 120, 7, 107, 11, 7, 83, 15, 7, 11, 35, 7, 60, 72, 7, 348, 180, 7, 27, 11, 7, 15, 84, 7, 11, 59, 7, 35, 15, 7, 39, 23, 7, 75, 11, 7, 96, 84] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_1651_1699 : Covers 1651 1699 :=
  block (lo := 1651) [7, 11, 240, 7, 15, 12, 7, 63, 12, 7, 132, 11, 7, 240, 24, 7, 11, 95, 7, 27, 24, 7, 48, 35, 7, 15, 11, 7, 60, 60, 7, 11, 15, 7, 24, 60, 7, 23, 63, 7, 35, 11, 7, 60, 60, 7, 11, 87] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_1699_1747 : Covers 1699 1747 :=
  block (lo := 1699) [7, 39, 83, 7, 36, 15, 7, 84, 11, 7, 27, 23, 7, 11, 47, 7, 95, 120, 7, 15, 39, 7, 23, 11, 7, 120, 15, 7, 11, 228, 7, 204, 144, 7, 108, 12, 7, 47, 11, 7, 15, 119, 7, 11, 23, 7, 84, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_1747_1795 : Covers 1747 1795 :=
  block (lo := 1747) [7, 27, 312, 7, 63, 11, 7, 23, 240, 7, 11, 288, 7, 15, 27, 7, 120, 60, 7, 84, 11, 7, 12, 24, 7, 11, 36, 7, 107, 23, 7, 300, 60, 7, 15, 11, 7, 87, 24, 7, 11, 15, 7, 48, 24, 7, 35, 75] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_1795_1843 : Covers 1795 1843 :=
  block (lo := 1795) [7, 132, 11, 7, 119, 27, 7, 11, 48, 7, 47, 84, 7, 156, 15, 7, 84, 11, 7, 39, 48, 7, 11, 108, 7, 23, 12, 7, 15, 83, 7, 27, 11, 7, 132, 15, 7, 11, 39, 7, 180, 60, 7, 120, 27, 7, 59, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_1843_1891 : Covers 1843 1891 :=
  block (lo := 1843) [7, 15, 108, 7, 11, 168, 7, 84, 15, 7, 23, 36, 7, 95, 11, 7, 96, 123, 7, 11, 36, 7, 15, 120, 7, 75, 12, 7, 39, 11, 7, 47, 23, 7, 11, 27, 7, 84, 107, 7, 96, 60, 7, 15, 11, 7, 120, 39] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_1891_1939 : Covers 1891 1939 :=
  block (lo := 1891) [7, 11, 15, 7, 35, 120, 7, 36, 59, 7, 84, 11, 7, 27, 75, 7, 11, 23, 7, 120, 180, 7, 87, 15, 7, 72, 11, 7, 23, 47, 7, 11, 108, 7, 180, 60, 7, 15, 35, 7, 60, 11, 7, 107, 15, 7, 11, 108] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_1939_1987 : Covers 1939 1987 :=
  block (lo := 1939) [7, 60, 23, 7, 27, 192, 7, 35, 11, 7, 15, 95, 7, 11, 60, 7, 60, 15, 7, 240, 192, 7, 12, 11, 7, 12, 24, 7, 11, 63, 7, 15, 24, 7, 36, 23, 7, 119, 11, 7, 75, 35, 7, 11, 48, 7, 23, 59] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_1987_2035 : Covers 1987 2035 :=
  block (lo := 1987) [7, 83, 47, 7, 15, 11, 7, 156, 27, 7, 11, 15, 7, 168, 72, 7, 156, 39, 7, 12, 11, 7, 12, 228, 7, 11, 120, 7, 59, 75, 7, 23, 15, 7, 27, 11, 7, 60, 48, 7, 11, 180, 7, 63, 35, 7, 15, 27] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_2035_2083 : Covers 2035 2083 :=
  block (lo := 2035) [7, 144, 11, 7, 60, 15, 7, 11, 123, 7, 84, 72, 7, 35, 96, 7, 23, 11, 7, 15, 108, 7, 11, 47, 7, 27, 15, 7, 108, 36, 7, 84, 11, 7, 12, 83, 7, 11, 23, 7, 15, 264, 7, 156, 60, 7, 47, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_2083_2131 : Covers 2083 2131 :=
  block (lo := 2083) [7, 23, 87, 7, 11, 48, 7, 75, 95, 7, 107, 119, 7, 15, 11, 7, 27, 48, 7, 11, 15, 7, 264, 23, 7, 168, 120, 7, 83, 11, 7, 180, 204, 7, 11, 39, 7, 24, 24, 7, 63, 15, 7, 24, 11, 7, 240, 60] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_2131_2179 : Covers 2131 2179 :=
  block (lo := 2131) [7, 11, 35, 7, 60, 144, 7, 15, 23, 7, 24, 11, 7, 36, 15, 7, 11, 240, 7, 23, 27, 7, 119, 63, 7, 39, 11, 7, 15, 59, 7, 11, 108, 7, 123, 15, 7, 96, 240, 7, 87, 11, 7, 120, 39, 7, 11, 60] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_2179_2227 : Covers 2179 2227 :=
  block (lo := 2179) [7, 15, 132, 7, 23, 35, 7, 240, 11, 7, 59, 27, 7, 11, 83, 7, 108, 47, 7, 48, 107, 7, 15, 11, 7, 36, 23, 7, 11, 15, 7, 24, 192, 7, 39, 87, 7, 23, 11, 7, 47, 168, 7, 11, 216, 7, 60, 123] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_2227_2275 : Covers 2227 2275 :=
  block (lo := 2227) [7, 120, 15, 7, 12, 11, 7, 83, 35, 7, 11, 23, 7, 60, 120, 7, 15, 135, 7, 72, 11, 7, 23, 15, 7, 11, 168, 7, 27, 312, 7, 108, 12, 7, 60, 11, 7, 15, 47, 7, 11, 27, 7, 39, 15, 7, 276, 252] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_2275_2323 : Covers 2275 2323 :=
  block (lo := 2275) [7, 59, 11, 7, 95, 408, 7, 11, 120, 7, 15, 35, 7, 47, 39, 7, 120, 11, 7, 27, 84, 7, 11, 156, 7, 87, 12, 7, 35, 23, 7, 15, 11, 7, 63, 60, 7, 11, 15, 7, 23, 83, 7, 180, 36, 7, 120, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_2323_2371 : Covers 2323 2371 :=
  block (lo := 2323) [7, 12, 60, 7, 11, 36, 7, 119, 12, 7, 27, 15, 7, 180, 11, 7, 396, 63, 7, 11, 87, 7, 108, 27, 7, 15, 75, 7, 24, 11, 7, 35, 15, 7, 11, 107, 7, 84, 120, 7, 59, 132, 7, 60, 11, 7, 15, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_2371_2419 : Covers 2371 2419 :=
  block (lo := 2371) [7, 11, 95, 7, 60, 15, 7, 135, 192, 7, 23, 11, 7, 39, 27, 7, 11, 35, 7, 15, 120, 7, 108, 60, 7, 120, 11, 7, 12, 144, 7, 11, 23, 7, 35, 24, 7, 168, 123, 7, 15, 11, 7, 23, 348, 7, 11, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_2419_2467 : Covers 2419 2467 :=
  block (lo := 2419) [7, 95, 59, 7, 75, 27, 7, 47, 11, 7, 87, 60, 7, 11, 63, 7, 168, 23, 7, 156, 15, 7, 39, 11, 7, 372, 135, 7, 11, 119, 7, 27, 144, 7, 15, 96, 7, 35, 11, 7, 240, 15, 7, 11, 27, 7, 228, 144] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_2467_2515 : Covers 2467 2515 :=
  block (lo := 2467) [7, 120, 23, 7, 12, 11, 7, 15, 300, 7, 11, 48, 7, 23, 15, 7, 48, 36, 7, 84, 11, 7, 27, 35, 7, 11, 36, 7, 15, 84, 7, 39, 12, 7, 60, 11, 7, 72, 24, 7, 11, 59, 7, 204, 24, 7, 23, 95] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_2515_2563 : Covers 2515 2563 :=
  block (lo := 2515) [7, 15, 11, 7, 36, 143, 7, 11, 15, 7, 84, 63, 7, 27, 72, 7, 123, 11, 7, 75, 23, 7, 11, 108, 7, 60, 27, 7, 156, 15, 7, 23, 11, 7, 96, 288, 7, 11, 96, 7, 39, 12, 7, 15, 12, 7, 95, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_2563_2611 : Covers 2563 2611 :=
  block (lo := 2563) [7, 47, 15, 7, 11, 23, 7, 107, 75, 7, 96, 39, 7, 132, 11, 7, 15, 27, 7, 11, 108, 7, 168, 15, 7, 63, 120, 7, 143, 11, 7, 36, 59, 7, 11, 240, 7, 15, 23, 7, 83, 216, 7, 27, 11, 7, 35, 47] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_2611_2659 : Covers 2611 2659 :=
  block (lo := 2611) [7, 11, 60, 7, 84, 132, 7, 300, 27, 7, 15, 11, 7, 59, 119, 7, 11, 15, 7, 180, 39, 7, 47, 23, 7, 84, 11, 7, 180, 168, 7, 11, 35, 7, 23, 135, 7, 36, 15, 7, 132, 11, 7, 12, 95, 7, 11, 27] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_2659_2707 : Covers 2659 2707 :=
  block (lo := 2659) [7, 35, 312, 7, 15, 147, 7, 60, 11, 7, 39, 15, 7, 11, 228, 7, 180, 107, 7, 23, 47, 7, 63, 11, 7, 15, 83, 7, 11, 39, 7, 144, 15, 7, 108, 35, 7, 12, 11, 7, 12, 23, 7, 11, 348, 7, 15, 132] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_2707_2755 : Covers 2707 2755 :=
  block (lo := 2707) [7, 36, 12, 7, 23, 11, 7, 123, 24, 7, 11, 228, 7, 48, 12, 7, 27, 12, 7, 15, 11, 7, 107, 87, 7, 11, 15, 7, 168, 27, 7, 168, 60, 7, 12, 11, 7, 23, 35, 7, 11, 47, 7, 60, 180, 7, 228, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_2755_2803 : Covers 2755 2803 :=
  block (lo := 2755) [7, 75, 11, 7, 36, 84, 7, 11, 48, 7, 24, 23, 7, 15, 59, 7, 47, 11, 7, 63, 15, 7, 11, 108, 7, 135, 84, 7, 39, 12, 7, 132, 11, 7, 15, 24, 7, 11, 75, 7, 120, 15, 7, 59, 23, 7, 27, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_2803_2851 : Covers 2803 2851 :=
  block (lo := 2803) [7, 143, 63, 7, 11, 83, 7, 15, 120, 7, 35, 27, 7, 87, 11, 7, 132, 120, 7, 11, 168, 7, 120, 12, 7, 276, 12, 7, 15, 11, 7, 192, 107, 7, 11, 15, 7, 27, 60, 7, 23, 132, 7, 384, 11, 7, 83, 120] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_2851_2899 : Covers 2851 2899 :=
  block (lo := 2851) [7, 11, 27, 7, 120, 59, 7, 48, 15, 7, 119, 11, 7, 35, 23, 7, 11, 96, 7, 48, 84, 7, 15, 12, 7, 23, 11, 7, 27, 15, 7, 11, 147, 7, 59, 47, 7, 107, 156, 7, 132, 11, 7, 15, 108, 7, 11, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_2899_2947 : Covers 2899 2947 :=
  block (lo := 2899) [7, 300, 15, 7, 276, 75, 7, 12, 11, 7, 23, 84, 7, 11, 168, 7, 15, 39, 7, 27, 96, 7, 60, 11, 7, 132, 24, 7, 11, 36, 7, 120, 23, 7, 348, 180, 7, 15, 11, 7, 36, 24, 7, 11, 15, 7, 87, 143] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_2947_2995 : Covers 2947 2995 :=
  block (lo := 2947) [7, 36, 35, 7, 120, 11, 7, 39, 47, 7, 11, 123, 7, 63, 84, 7, 48, 15, 7, 35, 11, 7, 72, 27, 7, 11, 39, 7, 23, 204, 7, 15, 119, 7, 135, 11, 7, 95, 15, 7, 11, 87, 7, 84, 63, 7, 120, 107] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_2995_3043 : Covers 2995 3043 :=
  block (lo := 2995) [7, 27, 11, 7, 15, 35, 7, 11, 168, 7, 144, 15, 7, 23, 27, 7, 39, 11, 7, 180, 75, 7, 11, 168, 7, 15, 384, 7, 36, 47, 7, 252, 11, 7, 147, 23, 7, 11, 60, 7, 27, 384, 7, 119, 12, 7, 15, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_3043_3091 : Covers 3043 3091 :=
  block (lo := 3043) [7, 372, 24, 7, 11, 15, 7, 240, 35, 7, 63, 83, 7, 24, 11, 7, 59, 84, 7, 11, 23, 7, 84, 180, 7, 35, 15, 7, 264, 11, 7, 23, 60, 7, 11, 95, 7, 123, 84, 7, 15, 63, 7, 60, 11, 7, 75, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_3091_3139 : Covers 3091 3139 :=
  block (lo := 3091) [7, 11, 47, 7, 83, 23, 7, 108, 132, 7, 60, 11, 7, 15, 120, 7, 11, 348, 7, 48, 15, 7, 27, 156, 7, 47, 11, 7, 35, 159, 7, 11, 36, 7, 15, 27, 7, 168, 23, 7, 120, 11, 7, 12, 108, 7, 11, 60] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_3139_3187 : Covers 3139 3187 :=
  block (lo := 3139) [7, 23, 123, 7, 348, 39, 7, 15, 11, 7, 156, 168, 7, 11, 15, 7, 24, 119, 7, 60, 143, 7, 12, 11, 7, 12, 27, 7, 11, 120, 7, 35, 132, 7, 23, 15, 7, 84, 11, 7, 60, 228, 7, 11, 276, 7, 47, 12] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_3187_3235 : Covers 3187 3235 :=
  block (lo := 3187) [7, 15, 12, 7, 27, 11, 7, 60, 15, 7, 11, 36, 7, 75, 39, 7, 87, 27, 7, 23, 11, 7, 15, 48, 7, 11, 60, 7, 119, 15, 7, 83, 95, 7, 35, 11, 7, 120, 108, 7, 11, 23, 7, 15, 47, 7, 59, 96] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_3235_3283 : Covers 3235 3283 :=
  block (lo := 3235) [7, 300, 11, 7, 23, 60, 7, 11, 27, 7, 204, 87, 7, 147, 135, 7, 15, 11, 7, 47, 35, 7, 11, 15, 7, 264, 23, 7, 123, 156, 7, 95, 11, 7, 27, 63, 7, 11, 300, 7, 60, 252, 7, 159, 15, 7, 420, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_3283_3331 : Covers 3283 3331 :=
  block (lo := 3283) [7, 96, 204, 7, 11, 48, 7, 60, 59, 7, 15, 23, 7, 39, 11, 7, 36, 15, 7, 11, 60, 7, 23, 35, 7, 27, 276, 7, 75, 11, 7, 15, 39, 7, 11, 60, 7, 59, 15, 7, 35, 123, 7, 180, 11, 7, 336, 84] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_3331_3379 : Covers 3331 3379 :=
  block (lo := 3331) [7, 11, 119, 7, 15, 192, 7, 23, 252, 7, 83, 11, 7, 216, 144, 7, 11, 75, 7, 504, 24, 7, 39, 36, 7, 15, 11, 7, 60, 23, 7, 11, 15, 7, 107, 60, 7, 36, 47, 7, 23, 11, 7, 35, 87, 7, 11, 59] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_3379_3427 : Covers 3379 3427 :=
  block (lo := 3379) [7, 540, 60, 7, 135, 15, 7, 27, 11, 7, 120, 144, 7, 11, 23, 7, 480, 60, 7, 15, 27, 7, 24, 11, 7, 23, 15, 7, 11, 35, 7, 39, 60, 7, 48, 96, 7, 144, 11, 7, 15, 264, 7, 11, 83, 7, 27, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_3427_3475 : Covers 3427 3475 :=
  block (lo := 3427) [7, 156, 39, 7, 60, 11, 7, 12, 180, 7, 11, 27, 7, 15, 120, 7, 143, 167, 7, 123, 11, 7, 72, 135, 7, 11, 228, 7, 84, 63, 7, 180, 23, 7, 15, 11, 7, 27, 59, 7, 11, 15, 7, 23, 107, 7, 156, 156] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_3475_3523 : Covers 3475 3523 :=
  block (lo := 3475) [7, 35, 11, 7, 96, 180, 7, 11, 276, 7, 24, 39, 7, 60, 15, 7, 12, 11, 7, 59, 84, 7, 11, 336, 7, 84, 95, 7, 15, 87, 7, 312, 11, 7, 36, 15, 7, 11, 60, 7, 159, 27, 7, 63, 156, 7, 60, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_3523_3571 : Covers 3523 3571 :=
  block (lo := 3523) [7, 15, 23, 7, 11, 60, 7, 47, 15, 7, 75, 240, 7, 23, 11, 7, 120, 147, 7, 11, 39, 7, 15, 83, 7, 95, 63, 7, 120, 11, 7, 132, 27, 7, 11, 23, 7, 204, 35, 7, 48, 180, 7, 15, 11, 7, 23, 75] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_3571_3619 : Covers 3571 3619 :=
  block (lo := 3571) [7, 11, 15, 7, 48, 47, 7, 35, 336, 7, 27, 11, 7, 135, 143, 7, 11, 216, 7, 87, 23, 7, 168, 15, 7, 84, 11, 7, 47, 39, 7, 11, 300, 7, 168, 372, 7, 15, 12, 7, 63, 11, 7, 36, 15, 7, 11, 60] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_3619_3667 : Covers 3619 3667 :=
  block (lo := 3619) [7, 27, 372, 7, 36, 23, 7, 132, 11, 7, 15, 107, 7, 11, 27, 7, 23, 15, 7, 39, 59, 7, 72, 11, 7, 75, 47, 7, 11, 120, 7, 15, 135, 7, 120, 132, 7, 143, 11, 7, 27, 24, 7, 11, 35, 7, 48, 24] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_3667_3715 : Covers 3667 3715 :=
  block (lo := 3667) [7, 23, 83, 7, 15, 11, 7, 240, 108, 7, 11, 15, 7, 35, 75, 7, 107, 36, 7, 147, 11, 7, 95, 23, 7, 11, 167, 7, 39, 84, 7, 27, 15, 7, 23, 11, 7, 63, 204, 7, 11, 48, 7, 83, 27, 7, 15, 35] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_3715_3763 : Covers 3715 3763 :=
  block (lo := 3715) [7, 204, 11, 7, 87, 15, 7, 11, 23, 7, 204, 59, 7, 348, 216, 7, 35, 11, 7, 15, 63, 7, 11, 168, 7, 48, 15, 7, 276, 156, 7, 119, 11, 7, 540, 27, 7, 11, 96, 7, 15, 23, 7, 36, 147, 7, 72, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_3763_3811 : Covers 3763 3811 :=
  block (lo := 3763) [7, 12, 35, 7, 11, 60, 7, 24, 39, 7, 48, 180, 7, 15, 11, 7, 36, 24, 7, 11, 15, 7, 135, 24, 7, 36, 23, 7, 84, 11, 7, 12, 84, 7, 11, 143, 7, 23, 192, 7, 48, 15, 7, 47, 11, 7, 39, 60] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_3811_3859 : Covers 3811 3859 :=
  block (lo := 3811) [7, 11, 59, 7, 27, 35, 7, 15, 36, 7, 120, 11, 7, 120, 15, 7, 11, 27, 7, 95, 159, 7, 23, 96, 7, 132, 11, 7, 15, 120, 7, 11, 96, 7, 84, 15, 7, 87, 60, 7, 60, 11, 7, 27, 23, 7, 11, 36] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_3859_3907 : Covers 3859 3907 :=
  block (lo := 3859) [7, 15, 84, 7, 168, 119, 7, 23, 11, 7, 143, 120, 7, 11, 123, 7, 47, 72, 7, 108, 36, 7, 15, 11, 7, 35, 39, 7, 11, 15, 7, 63, 87, 7, 27, 72, 7, 204, 11, 7, 23, 59, 7, 11, 75, 7, 147, 27] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_3907_3955 : Covers 3907 3955 :=
  block (lo := 3907) [7, 228, 15, 7, 132, 11, 7, 12, 83, 7, 11, 35, 7, 24, 23, 7, 15, 95, 7, 24, 11, 7, 59, 15, 7, 11, 228, 7, 35, 300, 7, 48, 12, 7, 60, 11, 7, 15, 27, 7, 11, 107, 7, 48, 15, 7, 180, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_3955_4003 : Covers 3955 4003 :=
  block (lo := 3955) [7, 83, 11, 7, 36, 179, 7, 11, 336, 7, 15, 360, 7, 36, 35, 7, 27, 11, 7, 96, 540, 7, 11, 147, 7, 39, 552, 7, 63, 27, 7, 15, 11, 7, 159, 47, 7, 11, 15, 7, 123, 60, 7, 23, 39, 7, 107, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_4003_4051 : Covers 4003 4051 :=
  block (lo := 4003) [7, 180, 288, 7, 11, 276, 7, 27, 143, 7, 47, 15, 7, 59, 11, 7, 312, 23, 7, 11, 27, 7, 167, 120, 7, 15, 96, 7, 23, 11, 7, 60, 15, 7, 11, 83, 7, 144, 119, 7, 360, 72, 7, 12, 11, 7, 15, 84] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_4051_4099 : Covers 4051 4099 :=
  block (lo := 4051) [7, 11, 23, 7, 204, 15, 7, 48, 47, 7, 12, 11, 7, 23, 95, 7, 11, 159, 7, 15, 35, 7, 60, 59, 7, 63, 11, 7, 83, 144, 7, 11, 156, 7, 48, 23, 7, 27, 252, 7, 15, 11, 7, 39, 24, 7, 11, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_4099_4147 : Covers 4099 4147 :=
  block (lo := 4099) [7, 119, 27, 7, 59, 216, 7, 87, 11, 7, 96, 60, 7, 11, 39, 7, 120, 24, 7, 228, 15, 7, 12, 11, 7, 147, 75, 7, 11, 47, 7, 23, 84, 7, 15, 180, 7, 204, 11, 7, 35, 15, 7, 11, 108, 7, 120, 60] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_4147_4195 : Covers 4147 4195 :=
  block (lo := 4147) [7, 348, 87, 7, 39, 11, 7, 15, 48, 7, 11, 48, 7, 107, 15, 7, 23, 36, 7, 27, 11, 7, 63, 39, 7, 11, 35, 7, 15, 84, 7, 123, 27, 7, 132, 11, 7, 252, 23, 7, 11, 48, 7, 35, 167, 7, 300, 72] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_4195_4243 : Covers 4195 4243 :=
  block (lo := 4195) [7, 15, 11, 7, 75, 63, 7, 11, 15, 7, 27, 95, 7, 39, 132, 7, 252, 11, 7, 132, 240, 7, 11, 23, 7, 47, 24, 7, 156, 15, 7, 159, 11, 7, 23, 84, 7, 11, 48, 7, 87, 75, 7, 15, 123, 7, 35, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_4243_4291 : Covers 4243 4291 :=
  block (lo := 4243) [7, 27, 15, 7, 11, 59, 7, 228, 23, 7, 95, 135, 7, 432, 11, 7, 15, 204, 7, 11, 216, 7, 39, 15, 7, 300, 372, 7, 312, 11, 7, 167, 35, 7, 11, 87, 7, 15, 372, 7, 27, 23, 7, 60, 11, 7, 47, 120] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_4291_4339 : Covers 4291 4339 :=
  block (lo := 4291) [7, 11, 63, 7, 23, 27, 7, 168, 36, 7, 15, 11, 7, 72, 159, 7, 11, 15, 7, 75, 84, 7, 180, 336, 7, 179, 11, 7, 107, 120, 7, 11, 48, 7, 83, 35, 7, 23, 15, 7, 240, 11, 7, 600, 27, 7, 11, 96] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_4339_4387 : Covers 4339 4387 :=
  block (lo := 4339) [7, 108, 39, 7, 15, 300, 7, 24, 11, 7, 36, 15, 7, 11, 60, 7, 63, 72, 7, 47, 12, 7, 23, 11, 7, 15, 24, 7, 11, 48, 7, 144, 15, 7, 300, 27, 7, 12, 11, 7, 39, 48, 7, 11, 23, 7, 15, 63] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_4387_4435 : Covers 4387 4435 :=
  block (lo := 4387) [7, 135, 132, 7, 84, 11, 7, 23, 119, 7, 11, 39, 7, 27, 84, 7, 108, 47, 7, 15, 11, 7, 72, 84, 7, 11, 15, 7, 24, 23, 7, 168, 36, 7, 75, 11, 7, 312, 107, 7, 11, 35, 7, 24, 84, 7, 36, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_4435_4483 : Covers 4435 4483 :=
  block (lo := 4435) [7, 39, 11, 7, 27, 167, 7, 11, 48, 7, 35, 180, 7, 15, 23, 7, 59, 11, 7, 119, 15, 7, 11, 75, 7, 23, 60, 7, 159, 216, 7, 192, 11, 7, 15, 204, 7, 11, 47, 7, 168, 15, 7, 27, 35, 7, 264, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_4483_4531 : Covers 4483 4531 :=
  block (lo := 4483) [7, 36, 84, 7, 11, 95, 7, 15, 27, 7, 23, 179, 7, 35, 11, 7, 132, 60, 7, 11, 168, 7, 348, 12, 7, 143, 59, 7, 15, 11, 7, 60, 23, 7, 11, 15, 7, 180, 72, 7, 167, 156, 7, 23, 11, 7, 60, 27] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_4531_4579 : Covers 4531 4579 :=
  block (lo := 4531) [7, 11, 288, 7, 95, 87, 7, 59, 15, 7, 63, 11, 7, 123, 48, 7, 11, 23, 7, 39, 180, 7, 15, 216, 7, 27, 11, 7, 23, 15, 7, 11, 36, 7, 47, 84, 7, 276, 27, 7, 83, 11, 7, 15, 48, 7, 11, 48] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_4579_4627 : Covers 4579 4627 :=
  block (lo := 4579) [7, 300, 15, 7, 179, 107, 7, 324, 11, 7, 135, 48, 7, 11, 60, 7, 15, 59, 7, 35, 96, 7, 384, 11, 7, 72, 123, 7, 11, 27, 7, 360, 47, 7, 396, 23, 7, 15, 11, 7, 36, 84, 7, 11, 15, 7, 23, 39] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_4627_4675 : Covers 4627 4675 :=
  block (lo := 4627) [7, 36, 95, 7, 119, 11, 7, 27, 147, 7, 11, 336, 7, 108, 84, 7, 75, 15, 7, 72, 11, 7, 35, 143, 7, 11, 83, 7, 108, 135, 7, 15, 276, 7, 84, 11, 7, 39, 15, 7, 11, 408, 7, 60, 372, 7, 27, 12] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_4675_4723 : Covers 4675 4723 :=
  block (lo := 4675) [7, 95, 11, 7, 15, 23, 7, 11, 35, 7, 60, 15, 7, 168, 167, 7, 23, 11, 7, 83, 108, 7, 11, 120, 7, 15, 12, 7, 47, 195, 7, 72, 11, 7, 96, 144, 7, 11, 23, 7, 108, 84, 7, 228, 36, 7, 15, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_4723_4771 : Covers 4723 4771 :=
  block (lo := 4723) [7, 23, 27, 7, 11, 15, 7, 48, 60, 7, 96, 35, 7, 12, 11, 7, 12, 39, 7, 11, 107, 7, 24, 23, 7, 36, 15, 7, 27, 11, 7, 75, 228, 7, 11, 63, 7, 48, 179, 7, 15, 27, 7, 72, 11, 7, 120, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_4771_4819 : Covers 4771 4819 :=
  block (lo := 4771) [7, 11, 228, 7, 60, 83, 7, 39, 23, 7, 147, 11, 7, 15, 35, 7, 11, 123, 7, 23, 15, 7, 96, 87, 7, 107, 11, 7, 59, 180, 7, 11, 27, 7, 15, 432, 7, 119, 216, 7, 72, 11, 7, 156, 168, 7, 11, 47] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_4819_4867 : Covers 4819 4867 :=
  block (lo := 4819) [7, 63, 24, 7, 23, 36, 7, 15, 11, 7, 27, 60, 7, 11, 15, 7, 39, 35, 7, 180, 36, 7, 47, 11, 7, 276, 23, 7, 11, 36, 7, 179, 63, 7, 35, 15, 7, 23, 11, 7, 180, 120, 7, 11, 143, 7, 75, 72] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_4867_4915 : Covers 4867 4915 :=
  block (lo := 4867) [7, 15, 120, 7, 312, 11, 7, 60, 15, 7, 11, 23, 7, 87, 27, 7, 48, 72, 7, 59, 11, 7, 15, 84, 7, 11, 108, 7, 48, 15, 7, 195, 83, 7, 252, 11, 7, 35, 180, 7, 11, 96, 7, 15, 23, 7, 63, 96] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_4915_4963 : Covers 4915 4963 :=
  block (lo := 4915) [7, 84, 11, 7, 72, 27, 7, 11, 87, 7, 264, 119, 7, 108, 180, 7, 15, 11, 7, 143, 84, 7, 11, 15, 7, 83, 24, 7, 96, 23, 7, 27, 11, 7, 39, 84, 7, 11, 48, 7, 23, 47, 7, 95, 15, 7, 72, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_4963_5011 : Covers 4963 5011 :=
  block (lo := 4963) [7, 180, 48, 7, 11, 39, 7, 108, 123, 7, 15, 132, 7, 75, 11, 7, 47, 15, 7, 11, 36, 7, 27, 144, 7, 23, 35, 7, 135, 11, 7, 15, 195, 7, 11, 27, 7, 147, 15, 7, 156, 276, 7, 35, 11, 7, 87, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_5011_5059 : Covers 5011 5059 :=
  block (lo := 5011) [7, 11, 75, 7, 15, 159, 7, 360, 132, 7, 23, 11, 7, 27, 39, 7, 11, 179, 7, 540, 59, 7, 60, 60, 7, 15, 11, 7, 276, 35, 7, 11, 15, 7, 24, 324, 7, 47, 60, 7, 24, 11, 7, 23, 144, 7, 11, 135] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_5059_5107 : Covers 5059 5107 :=
  block (lo := 5059) [7, 59, 107, 7, 27, 15, 7, 192, 11, 7, 72, 420, 7, 11, 147, 7, 144, 23, 7, 15, 120, 7, 24, 11, 7, 36, 15, 7, 11, 36, 7, 240, 35, 7, 123, 47, 7, 24, 11, 7, 15, 203, 7, 11, 119, 7, 60, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_5107_5155 : Covers 5107 5155 :=
  block (lo := 5107) [7, 35, 23, 7, 60, 11, 7, 107, 27, 7, 11, 59, 7, 15, 132, 7, 108, 75, 7, 60, 11, 7, 12, 63, 7, 11, 336, 7, 24, 264, 7, 87, 39, 7, 15, 11, 7, 36, 83, 7, 11, 15, 7, 108, 60, 7, 23, 27] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_5155_5203 : Covers 5155 5203 :=
  block (lo := 5155) [7, 24, 11, 7, 35, 420, 7, 11, 47, 7, 60, 60, 7, 48, 15, 7, 12, 11, 7, 159, 23, 7, 11, 180, 7, 27, 87, 7, 15, 96, 7, 23, 11, 7, 195, 15, 7, 11, 27, 7, 120, 39, 7, 75, 132, 7, 203, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_5203_5251 : Covers 5203 5251 :=
  block (lo := 5203) [7, 15, 59, 7, 11, 23, 7, 35, 15, 7, 168, 60, 7, 180, 11, 7, 23, 107, 7, 11, 63, 7, 15, 360, 7, 288, 60, 7, 72, 11, 7, 39, 75, 7, 11, 48, 7, 95, 23, 7, 60, 35, 7, 15, 11, 7, 72, 48] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_5251_5299 : Covers 5251 5299 :=
  block (lo := 5251) [7, 11, 15, 7, 47, 420, 7, 27, 135, 7, 35, 11, 7, 192, 264, 7, 11, 83, 7, 167, 27, 7, 107, 15, 7, 123, 11, 7, 60, 119, 7, 11, 108, 7, 23, 195, 7, 15, 143, 7, 39, 11, 7, 60, 15, 7, 11, 168] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_5299_5347 : Covers 5299 5347 :=
  block (lo := 5299) [7, 144, 47, 7, 216, 207, 7, 12, 11, 7, 15, 27, 7, 11, 60, 7, 144, 15, 7, 23, 372, 7, 59, 11, 7, 47, 24, 7, 11, 60, 7, 15, 12, 7, 108, 95, 7, 27, 11, 7, 119, 23, 7, 11, 48, 7, 204, 35] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_5347_5395 : Covers 5347 5395 :=
  block (lo := 5347) [7, 39, 27, 7, 15, 11, 7, 420, 48, 7, 11, 15, 7, 143, 72, 7, 35, 132, 7, 132, 11, 7, 252, 47, 7, 11, 23, 7, 27, 252, 7, 63, 15, 7, 95, 11, 7, 23, 84, 7, 11, 27, 7, 180, 83, 7, 15, 36] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_5395_5443 : Covers 5395 5443 :=
  block (lo := 5395) [7, 87, 11, 7, 132, 15, 7, 11, 203, 7, 39, 23, 7, 59, 63, 7, 159, 11, 7, 15, 120, 7, 11, 360, 7, 75, 15, 7, 216, 39, 7, 144, 11, 7, 12, 264, 7, 11, 156, 7, 15, 167, 7, 147, 23, 7, 384, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_5443_5491 : Covers 5443 5491 :=
  block (lo := 5443) [7, 180, 60, 7, 11, 35, 7, 23, 72, 7, 27, 156, 7, 15, 11, 7, 123, 135, 7, 11, 15, 7, 35, 27, 7, 156, 72, 7, 63, 11, 7, 336, 95, 7, 11, 96, 7, 195, 39, 7, 23, 15, 7, 240, 11, 7, 180, 159] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_5491_5539 : Covers 5491 5539 :=
  block (lo := 5491) [7, 11, 96, 7, 59, 204, 7, 15, 35, 7, 312, 11, 7, 203, 15, 7, 11, 47, 7, 207, 147, 7, 48, 83, 7, 23, 11, 7, 15, 123, 7, 11, 108, 7, 87, 15, 7, 108, 336, 7, 27, 11, 7, 132, 24, 7, 11, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_5539_5587 : Covers 5539 5587 :=
  block (lo := 5539) [7, 15, 24, 7, 60, 27, 7, 240, 11, 7, 23, 35, 7, 11, 59, 7, 83, 252, 7, 48, 72, 7, 15, 11, 7, 63, 144, 7, 11, 15, 7, 27, 23, 7, 143, 36, 7, 39, 11, 7, 132, 204, 7, 11, 27, 7, 168, 24] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_5587_5635 : Covers 5587 5635 :=
  block (lo := 5587) [7, 120, 15, 7, 107, 11, 7, 135, 39, 7, 11, 48, 7, 47, 35, 7, 15, 23, 7, 240, 11, 7, 27, 15, 7, 11, 207, 7, 23, 95, 7, 35, 156, 7, 612, 11, 7, 15, 180, 7, 11, 348, 7, 168, 15, 7, 39, 119] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_5635_5683 : Covers 5635 5683 :=
  block (lo := 5635) [7, 60, 11, 7, 36, 59, 7, 11, 228, 7, 15, 47, 7, 23, 252, 7, 179, 11, 7, 87, 24, 7, 11, 60, 7, 468, 27, 7, 95, 156, 7, 15, 11, 7, 35, 23, 7, 11, 15, 7, 180, 192, 7, 83, 75, 7, 23, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_5683_5731 : Covers 5683 5731 :=
  block (lo := 5683) [7, 96, 167, 7, 11, 63, 7, 39, 132, 7, 119, 15, 7, 300, 11, 7, 156, 27, 7, 11, 23, 7, 924, 203, 7, 15, 39, 7, 24, 11, 7, 23, 15, 7, 11, 108, 7, 35, 312, 7, 48, 215, 7, 27, 11, 7, 15, 147] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_5731_5779 : Covers 5731 5779 :=
  block (lo := 5731) [7, 11, 168, 7, 48, 15, 7, 47, 27, 7, 72, 11, 7, 276, 48, 7, 11, 60, 7, 15, 12, 7, 75, 35, 7, 59, 11, 7, 72, 83, 7, 11, 60, 7, 27, 39, 7, 167, 23, 7, 15, 11, 7, 60, 48, 7, 11, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_5779_5827 : Covers 5779 5827 :=
  block (lo := 5779) [7, 23, 63, 7, 87, 47, 7, 143, 11, 7, 60, 75, 7, 11, 120, 7, 135, 420, 7, 228, 15, 7, 83, 11, 7, 27, 35, 7, 11, 180, 7, 300, 119, 7, 15, 59, 7, 372, 11, 7, 207, 15, 7, 11, 39, 7, 123, 87] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_5827_5875 : Covers 5827 5875 :=
  block (lo := 5827) [7, 336, 179, 7, 215, 11, 7, 15, 23, 7, 11, 180, 7, 48, 15, 7, 27, 192, 7, 23, 11, 7, 300, 24, 7, 11, 47, 7, 15, 27, 7, 36, 252, 7, 39, 11, 7, 75, 228, 7, 11, 23, 7, 119, 24, 7, 35, 63] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_5875_5923 : Covers 5875 5923 :=
  block (lo := 5875) [7, 15, 11, 7, 23, 39, 7, 11, 15, 7, 159, 123, 7, 120, 792, 7, 204, 11, 7, 12, 27, 7, 11, 95, 7, 24, 23, 7, 456, 15, 7, 12, 11, 7, 107, 204, 7, 11, 96, 7, 48, 12, 7, 15, 12, 7, 27, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_5923_5971 : Covers 5923 5971 :=
  block (lo := 5923) [7, 35, 15, 7, 11, 143, 7, 59, 84, 7, 168, 23, 7, 63, 11, 7, 15, 219, 7, 11, 48, 7, 23, 15, 7, 180, 147, 7, 72, 11, 7, 12, 87, 7, 11, 35, 7, 15, 180, 7, 60, 159, 7, 132, 11, 7, 12, 108] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_5971_6019 : Covers 5971 6019 :=
  block (lo := 5971) [7, 11, 27, 7, 35, 132, 7, 23, 36, 7, 15, 11, 7, 60, 384, 7, 11, 15, 7, 84, 47, 7, 120, 39, 7, 135, 11, 7, 27, 23, 7, 11, 168, 7, 84, 83, 7, 123, 15, 7, 23, 11, 7, 47, 107, 7, 11, 348] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_6019_6067 : Covers 6019 6067 :=
  block (lo := 6019) [7, 60, 72, 7, 15, 12, 7, 35, 11, 7, 63, 15, 7, 11, 23, 7, 60, 132, 7, 27, 95, 7, 87, 11, 7, 15, 215, 7, 11, 48, 7, 60, 15, 7, 240, 72, 7, 12, 11, 7, 12, 35, 7, 11, 135, 7, 15, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_6067_6115 : Covers 6067 6115 :=
  block (lo := 6067) [7, 107, 123, 7, 72, 11, 7, 216, 59, 7, 11, 120, 7, 120, 240, 7, 47, 87, 7, 15, 11, 7, 39, 27, 7, 11, 15, 7, 147, 179, 7, 96, 23, 7, 84, 11, 7, 59, 204, 7, 11, 39, 7, 23, 35, 7, 156, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_6115_6163 : Covers 6115 6163 :=
  block (lo := 6115) [7, 27, 11, 7, 252, 168, 7, 11, 75, 7, 24, 180, 7, 15, 27, 7, 24, 11, 7, 300, 15, 7, 11, 228, 7, 84, 143, 7, 23, 252, 7, 39, 11, 7, 15, 24, 7, 11, 63, 7, 27, 15, 7, 219, 195, 7, 84, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_6163_6211 : Covers 6163 6211 :=
  block (lo := 6163) [7, 132, 23, 7, 11, 27, 7, 15, 132, 7, 240, 107, 7, 23, 11, 7, 35, 95, 7, 11, 167, 7, 179, 264, 7, 96, 336, 7, 15, 11, 7, 27, 180, 7, 11, 15, 7, 240, 159, 7, 39, 36, 7, 132, 11, 7, 23, 264] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_6211_6259 : Covers 6211 6259 :=
  block (lo := 6211) [7, 11, 35, 7, 63, 24, 7, 336, 15, 7, 47, 11, 7, 119, 60, 7, 11, 48, 7, 35, 23, 7, 15, 75, 7, 72, 11, 7, 132, 15, 7, 11, 108, 7, 228, 27, 7, 120, 59, 7, 12, 11, 7, 15, 120, 7, 11, 60] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_6259_6307 : Covers 6259 6307 :=
  block (lo := 6259) [7, 39, 15, 7, 48, 23, 7, 167, 11, 7, 276, 108, 7, 11, 60, 7, 15, 12, 7, 59, 39, 7, 35, 11, 7, 132, 27, 7, 11, 60, 7, 47, 72, 7, 83, 12, 7, 15, 11, 7, 87, 24, 7, 11, 15, 7, 84, 24] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_6307_6355 : Covers 6307 6355 :=
  block (lo := 6307) [7, 23, 36, 7, 27, 11, 7, 147, 35, 7, 11, 36, 7, 144, 95, 7, 156, 15, 7, 12, 11, 7, 12, 23, 7, 11, 107, 7, 24, 39, 7, 15, 63, 7, 23, 11, 7, 36, 15, 7, 11, 120, 7, 27, 252, 7, 195, 143] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_6355_6403 : Covers 6355 6403 :=
  block (lo := 6355) [7, 144, 11, 7, 15, 168, 7, 11, 23, 7, 59, 15, 7, 95, 36, 7, 204, 11, 7, 23, 83, 7, 11, 36, 7, 15, 252, 7, 35, 227, 7, 107, 11, 7, 27, 84, 7, 11, 39, 7, 264, 23, 7, 135, 36, 7, 15, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_6403_6451 : Covers 6403 6451 :=
  block (lo := 6403) [7, 240, 47, 7, 11, 15, 7, 324, 84, 7, 203, 132, 7, 83, 11, 7, 75, 84, 7, 11, 59, 7, 143, 24, 7, 27, 15, 7, 39, 11, 7, 35, 123, 7, 11, 159, 7, 23, 27, 7, 15, 132, 7, 204, 11, 7, 156, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_6451_6499 : Covers 6451 6499 :=
  block (lo := 6451) [7, 11, 108, 7, 240, 75, 7, 348, 156, 7, 12, 11, 7, 15, 135, 7, 11, 35, 7, 48, 15, 7, 23, 47, 7, 60, 11, 7, 36, 27, 7, 11, 228, 7, 15, 132, 7, 39, 12, 7, 60, 11, 7, 63, 23, 7, 11, 83] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_6499_6547 : Covers 6499 6547 :=
  block (lo := 6499) [7, 84, 300, 7, 48, 180, 7, 15, 11, 7, 95, 59, 7, 11, 15, 7, 167, 60, 7, 228, 27, 7, 84, 11, 7, 12, 63, 7, 11, 23, 7, 75, 60, 7, 147, 15, 7, 35, 11, 7, 23, 207, 7, 11, 47, 7, 27, 60] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_6547_6595 : Covers 6547 6595 :=
  block (lo := 6547) [7, 15, 132, 7, 120, 11, 7, 216, 15, 7, 11, 27, 7, 168, 23, 7, 168, 39, 7, 47, 11, 7, 15, 35, 7, 11, 168, 7, 48, 15, 7, 119, 192, 7, 120, 11, 7, 27, 24, 7, 11, 168, 7, 15, 12, 7, 276, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_6595_6643 : Covers 6595 6643 :=
  block (lo := 6595) [7, 159, 11, 7, 135, 87, 7, 11, 95, 7, 23, 147, 7, 108, 72, 7, 15, 11, 7, 540, 203, 7, 11, 15, 7, 24, 35, 7, 27, 156, 7, 59, 11, 7, 216, 179, 7, 11, 96, 7, 47, 27, 7, 23, 15, 7, 75, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_6643_6691 : Covers 6643 6691 :=
  block (lo := 6643) [7, 195, 144, 7, 11, 408, 7, 95, 107, 7, 15, 276, 7, 192, 11, 7, 39, 15, 7, 11, 36, 7, 144, 135, 7, 216, 180, 7, 23, 11, 7, 15, 27, 7, 11, 39, 7, 63, 15, 7, 108, 59, 7, 87, 11, 7, 35, 84] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_6691_6739 : Covers 6691 6739 :=
  block (lo := 6691) [7, 11, 23, 7, 15, 119, 7, 60, 180, 7, 27, 11, 7, 23, 144, 7, 11, 36, 7, 108, 63, 7, 59, 27, 7, 15, 11, 7, 179, 60, 7, 11, 15, 7, 444, 23, 7, 120, 87, 7, 12, 11, 7, 12, 39, 7, 11, 300] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_6739_6787 : Covers 6739 6787 :=
  block (lo := 6739) [7, 27, 195, 7, 36, 15, 7, 207, 11, 7, 336, 47, 7, 11, 27, 7, 119, 72, 7, 15, 23, 7, 72, 11, 7, 167, 15, 7, 11, 120, 7, 23, 59, 7, 39, 35, 7, 132, 11, 7, 15, 143, 7, 11, 300, 7, 83, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_6787_6835 : Covers 6787 6835 :=
  block (lo := 6787) [7, 108, 75, 7, 35, 11, 7, 215, 300, 7, 11, 60, 7, 15, 123, 7, 23, 63, 7, 300, 11, 7, 132, 107, 7, 11, 60, 7, 87, 192, 7, 27, 47, 7, 15, 11, 7, 72, 23, 7, 11, 15, 7, 39, 27, 7, 159, 72] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_6835_6883 : Covers 6835 6883 :=
  block (lo := 6835) [7, 23, 11, 7, 60, 168, 7, 11, 120, 7, 228, 12, 7, 240, 15, 7, 143, 11, 7, 60, 84, 7, 11, 23, 7, 24, 312, 7, 15, 36, 7, 63, 11, 7, 23, 15, 7, 11, 119, 7, 60, 35, 7, 288, 72, 7, 12, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_6883_6931 : Covers 6883 6931 :=
  block (lo := 6883) [7, 15, 95, 7, 11, 47, 7, 60, 15, 7, 35, 60, 7, 27, 11, 7, 36, 75, 7, 11, 96, 7, 15, 39, 7, 83, 27, 7, 47, 11, 7, 132, 144, 7, 11, 203, 7, 84, 219, 7, 123, 23, 7, 15, 11, 7, 60, 167] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_6931_6979 : Covers 6931 6979 :=
  block (lo := 6931) [7, 11, 15, 7, 23, 84, 7, 36, 312, 7, 84, 11, 7, 35, 59, 7, 11, 27, 7, 120, 144, 7, 48, 15, 7, 12, 11, 7, 63, 228, 7, 11, 39, 7, 48, 60, 7, 15, 107, 7, 147, 11, 7, 27, 15, 7, 11, 35] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_6979_7027 : Covers 6979 7027 :=
  block (lo := 6979) [7, 47, 60, 7, 108, 123, 7, 179, 11, 7, 15, 23, 7, 11, 143, 7, 35, 15, 7, 168, 192, 7, 23, 11, 7, 252, 180, 7, 11, 215, 7, 15, 75, 7, 27, 300, 7, 132, 11, 7, 203, 39, 7, 11, 23, 7, 84, 27] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_7027_7075 : Covers 7027 7075 :=
  block (lo := 7027) [7, 48, 35, 7, 15, 11, 7, 23, 384, 7, 11, 15, 7, 48, 324, 7, 156, 147, 7, 35, 11, 7, 47, 119, 7, 11, 348, 7, 207, 23, 7, 39, 15, 7, 59, 11, 7, 143, 27, 7, 11, 135, 7, 159, 72, 7, 15, 276] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_7075_7123 : Covers 7075 7123 :=
  block (lo := 7075) [7, 144, 11, 7, 252, 15, 7, 11, 63, 7, 75, 480, 7, 180, 23, 7, 27, 11, 7, 15, 47, 7, 11, 48, 7, 23, 15, 7, 240, 27, 7, 123, 11, 7, 119, 48, 7, 11, 83, 7, 15, 87, 7, 47, 59, 7, 312, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_7123_7171 : Covers 7123 7171 :=
  block (lo := 7123) [7, 192, 108, 7, 11, 107, 7, 27, 35, 7, 23, 39, 7, 15, 11, 7, 219, 60, 7, 11, 15, 7, 63, 144, 7, 35, 159, 7, 252, 11, 7, 83, 23, 7, 11, 207, 7, 144, 252, 7, 168, 15, 7, 23, 11, 7, 27, 120] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_7171_7219 : Covers 7171 7219 :=
  block (lo := 7171) [7, 11, 348, 7, 227, 63, 7, 15, 167, 7, 107, 11, 7, 672, 15, 7, 11, 23, 7, 147, 39, 7, 420, 96, 7, 75, 11, 7, 15, 108, 7, 11, 528, 7, 84, 15, 7, 27, 276, 7, 492, 11, 7, 95, 24, 7, 11, 36] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_7219_7267 : Covers 7219 7267 :=
  block (lo := 7219) [7, 15, 23, 7, 120, 60, 7, 195, 11, 7, 39, 24, 7, 11, 35, 7, 59, 83, 7, 63, 60, 7, 15, 11, 7, 240, 87, 7, 11, 15, 7, 35, 84, 7, 179, 23, 7, 47, 11, 7, 192, 27, 7, 11, 147, 7, 23, 144] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_7267_7315 : Covers 7267 7315 :=
  block (lo := 7267) [7, 660, 15, 7, 240, 11, 7, 12, 144, 7, 11, 108, 7, 24, 12, 7, 15, 35, 7, 27, 11, 7, 123, 15, 7, 11, 59, 7, 144, 60, 7, 23, 27, 7, 35, 11, 7, 15, 39, 7, 11, 95, 7, 60, 15, 7, 180, 72] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_7315_7363 : Covers 7315 7363 :=
  block (lo := 7315) [7, 12, 11, 7, 12, 23, 7, 11, 195, 7, 15, 120, 7, 36, 215, 7, 23, 11, 7, 300, 35, 7, 11, 27, 7, 107, 180, 7, 39, 75, 7, 15, 11, 7, 60, 123, 7, 11, 15, 7, 95, 60, 7, 96, 83, 7, 132, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_7363_7411 : Covers 7363 7411 :=
  block (lo := 7363) [7, 23, 588, 7, 11, 108, 7, 84, 47, 7, 48, 15, 7, 12, 11, 7, 12, 59, 7, 11, 348, 7, 24, 23, 7, 15, 96, 7, 24, 11, 7, 47, 15, 7, 11, 60, 7, 39, 227, 7, 27, 119, 7, 60, 11, 7, 15, 84] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_7411_7459 : Covers 7411 7459 :=
  block (lo := 7411) [7, 11, 60, 7, 384, 15, 7, 75, 23, 7, 60, 11, 7, 63, 168, 7, 11, 167, 7, 15, 179, 7, 108, 276, 7, 215, 11, 7, 96, 47, 7, 11, 36, 7, 24, 107, 7, 228, 95, 7, 15, 11, 7, 35, 27, 7, 11, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_7459_7507 : Covers 7459 7507 :=
  block (lo := 7459) [7, 87, 72, 7, 23, 216, 7, 219, 11, 7, 96, 135, 7, 11, 120, 7, 108, 39, 7, 288, 15, 7, 27, 11, 7, 156, 23, 7, 11, 35, 7, 143, 432, 7, 15, 27, 7, 23, 11, 7, 107, 15, 7, 11, 87, 7, 35, 384] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_7507_7555 : Covers 7507 7555 :=
  block (lo := 7507) [7, 120, 47, 7, 167, 11, 7, 15, 204, 7, 11, 23, 7, 27, 15, 7, 83, 203, 7, 312, 11, 7, 23, 264, 7, 11, 27, 7, 15, 252, 7, 120, 35, 7, 132, 11, 7, 159, 60, 7, 11, 63, 7, 48, 23, 7, 276, 59] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_7555_7603 : Covers 7555 7603 :=
  block (lo := 7555) [7, 15, 11, 7, 27, 60, 7, 11, 15, 7, 48, 75, 7, 60, 156, 7, 39, 11, 7, 96, 219, 7, 11, 47, 7, 24, 119, 7, 59, 15, 7, 24, 11, 7, 87, 35, 7, 11, 96, 7, 23, 264, 7, 15, 12, 7, 47, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_7603_7651 : Covers 7603 7651 :=
  block (lo := 7603) [7, 135, 15, 7, 11, 156, 7, 63, 27, 7, 288, 195, 7, 264, 11, 7, 15, 48, 7, 11, 159, 7, 203, 15, 7, 23, 120, 7, 180, 11, 7, 192, 420, 7, 11, 36, 7, 15, 35, 7, 408, 96, 7, 83, 11, 7, 72, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_7651_7699 : Covers 7651 7699 :=
  block (lo := 7651) [7, 11, 36, 7, 123, 72, 7, 35, 12, 7, 15, 11, 7, 60, 24, 7, 11, 15, 7, 47, 135, 7, 207, 36, 7, 27, 11, 7, 60, 84, 7, 11, 23, 7, 39, 24, 7, 216, 15, 7, 300, 11, 7, 23, 60, 7, 11, 179] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_7699_7747 : Covers 7699 7747 :=
  block (lo := 7699) [7, 228, 147, 7, 15, 39, 7, 252, 11, 7, 35, 15, 7, 11, 108, 7, 27, 23, 7, 87, 132, 7, 60, 11, 7, 15, 24, 7, 11, 27, 7, 324, 15, 7, 108, 63, 7, 12, 11, 7, 47, 227, 7, 11, 35, 7, 15, 132] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_7747_7795 : Covers 7747 7795 :=
  block (lo := 7747) [7, 168, 23, 7, 75, 11, 7, 27, 120, 7, 11, 119, 7, 23, 39, 7, 60, 107, 7, 15, 11, 7, 83, 180, 7, 11, 15, 7, 108, 207, 7, 95, 132, 7, 159, 11, 7, 192, 47, 7, 11, 75, 7, 108, 144, 7, 23, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_7795_7843 : Covers 7795 7843 :=
  block (lo := 7795) [7, 63, 11, 7, 39, 324, 7, 11, 48, 7, 135, 27, 7, 15, 36, 7, 35, 11, 7, 156, 15, 7, 11, 39, 7, 144, 84, 7, 348, 276, 7, 23, 11, 7, 15, 120, 7, 11, 48, 7, 204, 15, 7, 123, 36, 7, 420, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_7843_7891 : Covers 7843 7891 :=
  block (lo := 7843) [7, 59, 27, 7, 11, 23, 7, 15, 83, 7, 227, 47, 7, 39, 11, 7, 23, 159, 7, 11, 120, 7, 180, 132, 7, 108, 12, 7, 15, 11, 7, 336, 39, 7, 11, 15, 7, 24, 23, 7, 36, 27, 7, 12, 11, 7, 63, 87] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_7891_7939 : Covers 7891 7939 :=
  block (lo := 7891) [7, 11, 108, 7, 60, 35, 7, 48, 15, 7, 12, 11, 7, 12, 195, 7, 11, 156, 7, 27, 180, 7, 15, 23, 7, 143, 11, 7, 95, 15, 7, 11, 27, 7, 23, 167, 7, 203, 72, 7, 59, 11, 7, 15, 119, 7, 11, 276] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_7939_7987 : Covers 7939 7987 :=
  block (lo := 7939) [7, 144, 15, 7, 156, 540, 7, 47, 11, 7, 27, 24, 7, 11, 168, 7, 15, 12, 7, 23, 12, 7, 240, 11, 7, 35, 179, 7, 11, 36, 7, 39, 215, 7, 75, 83, 7, 15, 11, 7, 72, 23, 7, 11, 15, 7, 168, 72] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_7987_8035 : Covers 7987 8035 :=
  block (lo := 7987) [7, 27, 39, 7, 23, 11, 7, 119, 168, 7, 11, 35, 7, 228, 27, 7, 240, 15, 7, 135, 11, 7, 167, 75, 7, 11, 23, 7, 35, 120, 7, 15, 87, 7, 123, 11, 7, 23, 15, 7, 11, 168, 7, 180, 144, 7, 516, 12] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_8035_8083 : Covers 8035 8083 :=
  block (lo := 8035) [7, 12, 11, 7, 15, 27, 7, 11, 228, 7, 168, 15, 7, 348, 35, 7, 12, 11, 7, 179, 48, 7, 11, 143, 7, 15, 47, 7, 60, 255, 7, 27, 11, 7, 72, 108, 7, 11, 135, 7, 63, 59, 7, 215, 23, 7, 15, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_8083_8131 : Covers 8083 8131 :=
  block (lo := 8083) [7, 39, 207, 7, 11, 15, 7, 23, 192, 7, 96, 156, 7, 132, 11, 7, 195, 35, 7, 11, 39, 7, 27, 63, 7, 156, 15, 7, 252, 11, 7, 12, 240, 7, 11, 27, 7, 219, 75, 7, 15, 216, 7, 60, 11, 7, 143, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_8131_8179 : Covers 8131 8179 :=
  block (lo := 8131) [7, 11, 36, 7, 107, 84, 7, 83, 147, 7, 39, 11, 7, 15, 23, 7, 11, 87, 7, 228, 15, 7, 47, 95, 7, 23, 11, 7, 132, 39, 7, 11, 59, 7, 15, 300, 7, 35, 552, 7, 119, 11, 7, 96, 167, 7, 11, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_8179_8227 : Covers 8179 8227 :=
  block (lo := 8179) [7, 264, 180, 7, 27, 456, 7, 15, 11, 7, 23, 480, 7, 11, 15, 7, 75, 27, 7, 39, 47, 7, 95, 11, 7, 123, 144, 7, 11, 168, 7, 120, 23, 7, 420, 15, 7, 12, 11, 7, 35, 83, 7, 11, 216, 7, 264, 72] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_8227_8275 : Covers 8227 8275 :=
  block (lo := 8227) [7, 15, 219, 7, 203, 11, 7, 87, 15, 7, 11, 60, 7, 60, 107, 7, 516, 23, 7, 12, 11, 7, 15, 59, 7, 11, 35, 7, 23, 15, 7, 167, 660, 7, 27, 11, 7, 96, 123, 7, 11, 47, 7, 15, 143, 7, 120, 27] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_8275_8323 : Covers 8275 8323 :=
  block (lo := 8275) [7, 120, 11, 7, 59, 84, 7, 11, 228, 7, 147, 12, 7, 23, 119, 7, 15, 11, 7, 107, 95, 7, 11, 15, 7, 27, 84, 7, 120, 35, 7, 75, 11, 7, 132, 23, 7, 11, 27, 7, 24, 60, 7, 255, 15, 7, 23, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_8323_8371 : Covers 8323 8371 :=
  block (lo := 8323) [7, 396, 468, 7, 11, 180, 7, 108, 39, 7, 15, 159, 7, 24, 11, 7, 27, 15, 7, 11, 23, 7, 60, 120, 7, 119, 96, 7, 84, 11, 7, 15, 35, 7, 11, 147, 7, 47, 15, 7, 87, 72, 7, 59, 11, 7, 39, 84] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_8371_8419 : Covers 8371 8419 :=
  block (lo := 8371) [7, 11, 96, 7, 15, 23, 7, 27, 60, 7, 144, 11, 7, 83, 63, 7, 11, 39, 7, 195, 27, 7, 168, 207, 7, 15, 11, 7, 215, 107, 7, 11, 15, 7, 48, 35, 7, 135, 23, 7, 120, 11, 7, 276, 180, 7, 11, 227] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_8419_8467 : Covers 8419 8467 :=
  block (lo := 8419) [7, 23, 192, 7, 35, 15, 7, 39, 11, 7, 47, 27, 7, 11, 203, 7, 84, 95, 7, 15, 276, 7, 120, 11, 7, 396, 15, 7, 11, 123, 7, 228, 144, 7, 23, 75, 7, 27, 11, 7, 15, 180, 7, 11, 48, 7, 60, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_8467_8515 : Covers 8467 8515 :=
  block (lo := 8467) [7, 108, 27, 7, 12, 11, 7, 35, 23, 7, 11, 63, 7, 15, 84, 7, 39, 143, 7, 23, 11, 7, 96, 504, 7, 11, 288, 7, 27, 12, 7, 47, 179, 7, 15, 11, 7, 147, 48, 7, 11, 15, 7, 84, 59, 7, 96, 36] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_8515_8563 : Covers 8515 8563 :=
  block (lo := 8515) [7, 12, 11, 7, 23, 60, 7, 11, 36, 7, 35, 12, 7, 75, 15, 7, 227, 11, 7, 27, 87, 7, 11, 48, 7, 39, 23, 7, 15, 47, 7, 420, 11, 7, 156, 15, 7, 11, 60, 7, 143, 219, 7, 180, 35, 7, 180, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_8563_8611 : Covers 8563 8611 :=
  block (lo := 8563) [7, 15, 75, 7, 11, 60, 7, 123, 15, 7, 27, 23, 7, 35, 11, 7, 132, 263, 7, 11, 60, 7, 15, 27, 7, 179, 83, 7, 300, 11, 7, 516, 228, 7, 11, 59, 7, 207, 192, 7, 48, 576, 7, 15, 11, 7, 135, 35] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_8611_8659 : Covers 8611 8659 :=
  block (lo := 8611) [7, 11, 15, 7, 48, 39, 7, 23, 72, 7, 87, 11, 7, 95, 27, 7, 11, 180, 7, 83, 123, 7, 63, 15, 7, 47, 11, 7, 75, 23, 7, 11, 119, 7, 168, 252, 7, 15, 192, 7, 23, 11, 7, 39, 15, 7, 11, 576] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_8659_8707 : Covers 8659 8707 :=
  block (lo := 8659) [7, 228, 35, 7, 456, 27, 7, 12, 11, 7, 15, 48, 7, 11, 23, 7, 60, 15, 7, 35, 120, 7, 195, 11, 7, 23, 59, 7, 11, 36, 7, 15, 84, 7, 360, 12, 7, 204, 11, 7, 255, 24, 7, 11, 27, 7, 47, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_8707_8755 : Covers 8707 8755 :=
  block (lo := 8707) [7, 516, 36, 7, 15, 11, 7, 59, 228, 7, 11, 15, 7, 215, 24, 7, 147, 60, 7, 63, 11, 7, 27, 39, 7, 11, 36, 7, 240, 203, 7, 288, 15, 7, 12, 11, 7, 12, 48, 7, 11, 96, 7, 23, 47, 7, 15, 120] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_8755_8803 : Covers 8755 8803 :=
  block (lo := 8755) [7, 167, 11, 7, 336, 15, 7, 11, 35, 7, 95, 179, 7, 27, 96, 7, 107, 11, 7, 15, 84, 7, 11, 195, 7, 35, 15, 7, 23, 60, 7, 180, 11, 7, 192, 84, 7, 11, 87, 7, 15, 147, 7, 408, 60, 7, 59, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_8803_8851 : Covers 8803 8851 :=
  block (lo := 8803) [7, 276, 23, 7, 11, 159, 7, 135, 84, 7, 108, 35, 7, 15, 11, 7, 63, 27, 7, 11, 15, 7, 39, 255, 7, 60, 120, 7, 35, 11, 7, 180, 83, 7, 11, 23, 7, 24, 264, 7, 47, 15, 7, 27, 11, 7, 23, 63] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_8851_8899 : Covers 8851 8899 :=
  block (lo := 8851) [7, 11, 48, 7, 179, 264, 7, 15, 27, 7, 75, 11, 7, 120, 15, 7, 11, 156, 7, 227, 23, 7, 276, 180, 7, 83, 11, 7, 15, 24, 7, 11, 219, 7, 27, 15, 7, 59, 47, 7, 204, 11, 7, 120, 84, 7, 11, 27] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_8899_8947 : Covers 8899 8947 :=
  block (lo := 8899) [7, 15, 39, 7, 420, 23, 7, 95, 11, 7, 207, 143, 7, 11, 228, 7, 23, 35, 7, 108, 156, 7, 15, 11, 7, 27, 24, 7, 11, 15, 7, 107, 24, 7, 35, 215, 7, 123, 11, 7, 39, 564, 7, 11, 63, 7, 108, 59] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_8947_8995 : Covers 8947 8995 :=
  block (lo := 8947) [7, 23, 15, 7, 552, 11, 7, 240, 60, 7, 11, 39, 7, 264, 84, 7, 15, 180, 7, 159, 11, 7, 36, 15, 7, 11, 263, 7, 59, 27, 7, 36, 96, 7, 23, 11, 7, 15, 120, 7, 11, 96, 7, 144, 15, 7, 96, 60] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_8995_9043 : Covers 8995 9043 :=
  block (lo := 8995) [7, 39, 11, 7, 83, 95, 7, 11, 23, 7, 15, 84, 7, 87, 75, 7, 135, 11, 7, 23, 27, 7, 11, 35, 7, 120, 132, 7, 420, 72, 7, 15, 11, 7, 156, 180, 7, 11, 15, 7, 35, 23, 7, 36, 203, 7, 27, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_9043_9091 : Covers 9043 9091 :=
  block (lo := 9043) [7, 300, 159, 7, 11, 108, 7, 47, 87, 7, 39, 15, 7, 119, 11, 7, 60, 144, 7, 11, 156, 7, 84, 12, 7, 15, 23, 7, 24, 11, 7, 60, 15, 7, 11, 135, 7, 23, 83, 7, 75, 72, 7, 35, 11, 7, 15, 120] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_9091_9139 : Covers 9091 9139 :=
  block (lo := 9091) [7, 11, 27, 7, 144, 15, 7, 63, 156, 7, 219, 11, 7, 263, 84, 7, 11, 36, 7, 15, 12, 7, 23, 12, 7, 84, 11, 7, 27, 35, 7, 11, 143, 7, 120, 72, 7, 216, 39, 7, 15, 11, 7, 36, 23, 7, 11, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_9139_9187 : Covers 9139 9187 :=
  block (lo := 9139) [7, 203, 95, 7, 36, 72, 7, 23, 11, 7, 59, 168, 7, 11, 108, 7, 120, 12, 7, 27, 15, 7, 147, 11, 7, 372, 47, 7, 11, 23, 7, 108, 27, 7, 15, 119, 7, 24, 11, 7, 23, 15, 7, 11, 156, 7, 60, 39] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_9187_9235 : Covers 9187 9235 :=
  block (lo := 9187) [7, 35, 156, 7, 63, 11, 7, 15, 107, 7, 11, 168, 7, 60, 15, 7, 159, 83, 7, 84, 11, 7, 227, 27, 7, 11, 60, 7, 15, 132, 7, 207, 12, 7, 312, 11, 7, 39, 24, 7, 11, 60, 7, 120, 75, 7, 119, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_9235_9283 : Covers 9235 9283 :=
  block (lo := 9235) [7, 15, 11, 7, 35, 48, 7, 11, 15, 7, 23, 192, 7, 107, 27, 7, 384, 11, 7, 167, 215, 7, 11, 120, 7, 120, 84, 7, 195, 15, 7, 87, 11, 7, 36, 48, 7, 11, 35, 7, 27, 60, 7, 15, 135, 7, 39, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_9283_9331 : Covers 9283 9331 :=
  block (lo := 9283) [7, 63, 15, 7, 11, 27, 7, 35, 60, 7, 468, 59, 7, 180, 11, 7, 15, 23, 7, 11, 47, 7, 75, 15, 7, 156, 87, 7, 23, 11, 7, 27, 63, 7, 11, 240, 7, 15, 207, 7, 59, 35, 7, 47, 11, 7, 95, 360] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_9331_9379 : Covers 9331 9379 :=
  block (lo := 9331) [7, 11, 23, 7, 168, 143, 7, 39, 252, 7, 15, 11, 7, 23, 108, 7, 11, 15, 7, 360, 119, 7, 27, 107, 7, 192, 11, 7, 432, 195, 7, 11, 123, 7, 60, 23, 7, 83, 15, 7, 24, 11, 7, 36, 35, 7, 11, 240] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_9379_9427 : Covers 9379 9427 :=
  block (lo := 9379) [7, 147, 59, 7, 15, 275, 7, 60, 11, 7, 179, 15, 7, 11, 408, 7, 39, 312, 7, 48, 23, 7, 60, 11, 7, 15, 27, 7, 11, 63, 7, 23, 15, 7, 135, 39, 7, 75, 11, 7, 252, 167, 7, 11, 95, 7, 15, 35] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_9427_9475 : Covers 9427 9475 :=
  block (lo := 9427) [7, 219, 336, 7, 27, 11, 7, 252, 227, 7, 11, 87, 7, 159, 47, 7, 23, 27, 7, 15, 11, 7, 60, 83, 7, 11, 15, 7, 324, 252, 7, 396, 480, 7, 255, 11, 7, 47, 23, 7, 11, 59, 7, 27, 39, 7, 216, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_9475_9523 : Covers 9475 9523 :=
  block (lo := 9475) [7, 23, 11, 7, 120, 135, 7, 11, 27, 7, 123, 432, 7, 15, 120, 7, 83, 11, 7, 35, 15, 7, 11, 23, 7, 84, 63, 7, 167, 696, 7, 420, 11, 7, 15, 47, 7, 11, 107, 7, 228, 15, 7, 240, 159, 7, 275, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_9523_9571 : Covers 9523 9571 :=
  block (lo := 9523) [7, 87, 264, 7, 11, 35, 7, 15, 23, 7, 47, 312, 7, 72, 11, 7, 132, 324, 7, 11, 36, 7, 35, 123, 7, 27, 143, 7, 15, 11, 7, 195, 59, 7, 11, 15, 7, 84, 27, 7, 63, 23, 7, 39, 11, 7, 600, 708] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_9571_9619 : Covers 9571 9619 :=
  block (lo := 9571) [7, 11, 83, 7, 23, 215, 7, 36, 15, 7, 84, 11, 7, 59, 39, 7, 11, 255, 7, 468, 204, 7, 15, 63, 7, 35, 11, 7, 147, 15, 7, 11, 828, 7, 180, 144, 7, 23, 12, 7, 95, 11, 7, 15, 24, 7, 11, 756] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_9619_9667 : Covers 9619 9667 :=
  block (lo := 9619) [7, 143, 15, 7, 39, 36, 7, 27, 11, 7, 96, 23, 7, 11, 36, 7, 15, 132, 7, 75, 27, 7, 23, 11, 7, 216, 203, 7, 11, 47, 7, 180, 195, 7, 87, 72, 7, 15, 11, 7, 60, 279, 7, 11, 15, 7, 27, 120] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_9667_9715 : Covers 9667 9715 :=
  block (lo := 9667) [7, 123, 167, 7, 47, 11, 7, 23, 75, 7, 11, 27, 7, 39, 35, 7, 215, 15, 7, 504, 11, 7, 120, 144, 7, 11, 156, 7, 180, 23, 7, 15, 39, 7, 24, 11, 7, 27, 15, 7, 11, 168, 7, 240, 372, 7, 48, 12] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_9715_9763 : Covers 9715 9763 :=
  block (lo := 9715) [7, 12, 11, 7, 15, 24, 7, 11, 60, 7, 107, 15, 7, 156, 23, 7, 60, 11, 7, 12, 48, 7, 11, 60, 7, 15, 12, 7, 27, 12, 7, 203, 11, 7, 35, 24, 7, 11, 36, 7, 219, 27, 7, 59, 263, 7, 15, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_9763_9811 : Covers 9763 9811 :=
  block (lo := 9763) [7, 119, 48, 7, 11, 15, 7, 168, 72, 7, 23, 227, 7, 180, 11, 7, 180, 63, 7, 11, 35, 7, 360, 47, 7, 36, 15, 7, 12, 11, 7, 39, 23, 7, 11, 108, 7, 35, 120, 7, 15, 12, 7, 23, 11, 7, 47, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_9811_9859 : Covers 9811 9859 :=
  block (lo := 9811) [7, 11, 39, 7, 135, 59, 7, 147, 83, 7, 27, 11, 7, 15, 87, 7, 11, 23, 7, 204, 15, 7, 143, 27, 7, 207, 11, 7, 23, 300, 7, 11, 156, 7, 15, 95, 7, 228, 192, 7, 35, 11, 7, 252, 47, 7, 11, 36] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_9859_9907 : Covers 9859 9907 :=
  block (lo := 9859) [7, 27, 23, 7, 300, 219, 7, 15, 11, 7, 156, 39, 7, 11, 15, 7, 24, 72, 7, 47, 156, 7, 24, 11, 7, 107, 35, 7, 11, 180, 7, 263, 147, 7, 95, 15, 7, 84, 11, 7, 27, 48, 7, 11, 59, 7, 23, 432] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_9907_9955 : Covers 9907 9955 :=
  block (lo := 9907) [7, 15, 120, 7, 87, 11, 7, 159, 15, 7, 11, 167, 7, 180, 84, 7, 179, 47, 7, 312, 11, 7, 15, 84, 7, 11, 48, 7, 63, 15, 7, 23, 207, 7, 119, 11, 7, 96, 48, 7, 11, 203, 7, 15, 27, 7, 35, 87] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_9955_10003 : Covers 9955 10003 :=
  block (lo := 9955) [7, 120, 11, 7, 156, 23, 7, 11, 168, 7, 39, 63, 7, 48, 255, 7, 15, 11, 7, 60, 143, 7, 11, 15, 7, 24, 72, 7, 83, 39, 7, 24, 11, 7, 60, 27, 7, 11, 23, 7, 528, 132, 7, 36, 15, 7, 167, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_10003_10051 : Covers 10003 10051 :=
  block (lo := 10003) [7, 23, 168, 7, 11, 75, 7, 48, 60, 7, 15, 36, 7, 27, 11, 7, 59, 15, 7, 11, 36, 7, 60, 23, 7, 63, 27, 7, 84, 11, 7, 15, 48, 7, 11, 35, 7, 87, 15, 7, 107, 492, 7, 143, 11, 7, 203, 108] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_10051_10099 : Covers 10051 10099 :=
  block (lo := 10051) [7, 11, 36, 7, 15, 12, 7, 276, 23, 7, 144, 11, 7, 12, 83, 7, 11, 27, 7, 23, 72, 7, 168, 120, 7, 15, 11, 7, 39, 300, 7, 11, 15, 7, 47, 24, 7, 60, 35, 7, 120, 11, 7, 27, 123, 7, 11, 39] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_10099_10147 : Covers 10099 10147 :=
  block (lo := 10099) [7, 360, 179, 7, 23, 15, 7, 35, 11, 7, 36, 147, 7, 11, 227, 7, 108, 120, 7, 15, 75, 7, 63, 11, 7, 132, 15, 7, 11, 95, 7, 60, 47, 7, 27, 240, 7, 23, 11, 7, 15, 35, 7, 11, 276, 7, 207, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_10147_10195 : Covers 10147 10195 :=
  block (lo := 10147) [7, 96, 107, 7, 159, 11, 7, 47, 39, 7, 11, 23, 7, 15, 180, 7, 408, 59, 7, 72, 11, 7, 23, 108, 7, 11, 480, 7, 95, 12, 7, 60, 12, 7, 15, 11, 7, 72, 27, 7, 11, 15, 7, 179, 23, 7, 39, 240] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_10195_10243 : Covers 10195 10243 :=
  block (lo := 10195) [7, 132, 11, 7, 276, 47, 7, 11, 120, 7, 84, 275, 7, 35, 15, 7, 27, 11, 7, 63, 84, 7, 11, 215, 7, 84, 420, 7, 15, 23, 7, 227, 11, 7, 83, 15, 7, 11, 195, 7, 23, 119, 7, 216, 72, 7, 84, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_10243_10291 : Covers 10243 10291 :=
  block (lo := 10243) [7, 15, 63, 7, 11, 207, 7, 27, 15, 7, 276, 156, 7, 147, 11, 7, 35, 180, 7, 11, 27, 7, 15, 24, 7, 23, 39, 7, 132, 11, 7, 216, 144, 7, 11, 123, 7, 59, 84, 7, 263, 135, 7, 15, 11, 7, 27, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_10291_10339 : Covers 10291 10339 :=
  block (lo := 10291) [7, 11, 15, 7, 119, 60, 7, 87, 156, 7, 23, 11, 7, 75, 180, 7, 11, 107, 7, 35, 83, 7, 300, 15, 7, 95, 11, 7, 312, 468, 7, 11, 23, 7, 215, 39, 7, 15, 147, 7, 444, 11, 7, 23, 15, 7, 11, 47] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_10339_10387 : Covers 10339 10387 :=
  block (lo := 10339) [7, 348, 27, 7, 275, 35, 7, 300, 11, 7, 15, 255, 7, 11, 228, 7, 279, 15, 7, 348, 156, 7, 35, 11, 7, 39, 24, 7, 11, 179, 7, 15, 24, 7, 108, 216, 7, 72, 11, 7, 12, 27, 7, 11, 39, 7, 24, 132] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_10387_10435 : Covers 10387 10435 :=
  block (lo := 10387) [7, 159, 23, 7, 15, 11, 7, 36, 35, 7, 11, 15, 7, 23, 143, 7, 36, 420, 7, 27, 11, 7, 219, 95, 7, 11, 119, 7, 75, 167, 7, 135, 15, 7, 39, 11, 7, 156, 59, 7, 11, 216, 7, 47, 63, 7, 15, 83] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_10435_10483 : Covers 10435 10483 :=
  block (lo := 10435) [7, 924, 11, 7, 216, 15, 7, 11, 156, 7, 27, 35, 7, 48, 180, 7, 264, 11, 7, 15, 23, 7, 11, 27, 7, 48, 15, 7, 35, 396, 7, 23, 11, 7, 36, 87, 7, 11, 348, 7, 15, 47, 7, 39, 60, 7, 84, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_10483_10531 : Covers 10483 10531 :=
  block (lo := 10483) [7, 27, 135, 7, 11, 23, 7, 84, 252, 7, 63, 279, 7, 15, 11, 7, 23, 144, 7, 11, 15, 7, 264, 480, 7, 228, 36, 7, 12, 11, 7, 35, 144, 7, 11, 219, 7, 107, 23, 7, 27, 15, 7, 75, 11, 7, 96, 60] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_10531_10579 : Covers 10531 10579 :=
  block (lo := 10531) [7, 11, 108, 7, 39, 27, 7, 15, 215, 7, 59, 11, 7, 216, 15, 7, 11, 35, 7, 84, 95, 7, 96, 23, 7, 87, 11, 7, 15, 108, 7, 11, 75, 7, 23, 15, 7, 47, 156, 7, 84, 11, 7, 252, 27, 7, 11, 36] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_10579_10627 : Covers 10579 10627 :=
  block (lo := 10579) [7, 15, 204, 7, 123, 12, 7, 63, 11, 7, 72, 119, 7, 11, 48, 7, 84, 72, 7, 23, 35, 7, 15, 11, 7, 255, 48, 7, 11, 15, 7, 240, 39, 7, 168, 27, 7, 35, 11, 7, 135, 23, 7, 11, 108, 7, 159, 107] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_10627_10675 : Covers 10627 10675 :=
  block (lo := 10627) [7, 59, 15, 7, 23, 11, 7, 180, 179, 7, 11, 216, 7, 27, 72, 7, 15, 123, 7, 215, 11, 7, 39, 15, 7, 11, 23, 7, 203, 252, 7, 96, 72, 7, 264, 11, 7, 15, 167, 7, 11, 39, 7, 240, 15, 7, 156, 75] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_10675_10723 : Covers 10675 10723 :=
  block (lo := 10675) [7, 263, 11, 7, 27, 83, 7, 11, 47, 7, 15, 23, 7, 60, 132, 7, 324, 11, 7, 147, 144, 7, 11, 228, 7, 420, 35, 7, 60, 159, 7, 15, 11, 7, 36, 63, 7, 11, 15, 7, 59, 240, 7, 27, 23, 7, 83, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_10723_10771 : Covers 10723 10771 :=
  block (lo := 10723) [7, 179, 39, 7, 11, 87, 7, 23, 27, 7, 120, 15, 7, 219, 11, 7, 95, 168, 7, 11, 108, 7, 144, 12, 7, 15, 12, 7, 312, 11, 7, 275, 15, 7, 11, 36, 7, 204, 492, 7, 23, 12, 7, 123, 11, 7, 15, 27] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_10771_10819 : Covers 10771 10819 :=
  block (lo := 10771) [7, 11, 59, 7, 47, 15, 7, 180, 60, 7, 144, 11, 7, 12, 23, 7, 11, 96, 7, 15, 227, 7, 168, 60, 7, 23, 11, 7, 192, 24, 7, 11, 35, 7, 24, 24, 7, 60, 27, 7, 15, 11, 7, 87, 195, 7, 11, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_10819_10867 : Covers 10819 10867 :=
  block (lo := 10819) [7, 35, 47, 7, 60, 72, 7, 119, 11, 7, 23, 144, 7, 11, 95, 7, 27, 24, 7, 107, 15, 7, 72, 11, 7, 47, 219, 7, 11, 27, 7, 180, 23, 7, 15, 35, 7, 192, 11, 7, 75, 15, 7, 11, 228, 7, 63, 207] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_10867_10915 : Covers 10867 10915 :=
  block (lo := 10867) [7, 180, 180, 7, 35, 11, 7, 15, 24, 7, 11, 168, 7, 95, 15, 7, 168, 23, 7, 72, 11, 7, 59, 47, 7, 11, 60, 7, 15, 39, 7, 143, 276, 7, 204, 11, 7, 227, 35, 7, 11, 60, 7, 108, 279, 7, 27, 167] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_10915_10963 : Covers 10915 10963 :=
  block (lo := 10915) [7, 15, 11, 7, 36, 84, 7, 11, 15, 7, 168, 27, 7, 23, 120, 7, 24, 11, 7, 39, 144, 7, 11, 263, 7, 60, 159, 7, 87, 15, 7, 180, 11, 7, 123, 23, 7, 11, 39, 7, 60, 35, 7, 15, 47, 7, 23, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_10963_11011 : Covers 10963 11011 :=
  block (lo := 10963) [7, 36, 15, 7, 11, 276, 7, 75, 144, 7, 35, 95, 7, 59, 11, 7, 15, 204, 7, 11, 23, 7, 255, 15, 7, 96, 63, 7, 27, 11, 7, 23, 240, 7, 11, 396, 7, 15, 12, 7, 119, 27, 7, 240, 11, 7, 195, 39] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_11011_11059 : Covers 11011 11059 :=
  block (lo := 11011) [7, 11, 168, 7, 384, 23, 7, 216, 96, 7, 15, 11, 7, 35, 24, 7, 11, 15, 7, 27, 24, 7, 456, 59, 7, 192, 11, 7, 12, 143, 7, 11, 27, 7, 24, 132, 7, 39, 15, 7, 47, 11, 7, 36, 120, 7, 11, 35] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_11059_11107 : Covers 11059 11107 :=
  block (lo := 11059) [7, 23, 60, 7, 15, 36, 7, 120, 11, 7, 27, 15, 7, 11, 36, 7, 35, 60, 7, 48, 12, 7, 75, 11, 7, 15, 24, 7, 11, 135, 7, 83, 15, 7, 23, 36, 7, 120, 11, 7, 159, 299, 7, 11, 107, 7, 15, 195] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_11107_11155 : Covers 11107 11155 :=
  block (lo := 11107) [7, 27, 35, 7, 143, 11, 7, 72, 23, 7, 11, 75, 7, 47, 27, 7, 180, 39, 7, 15, 11, 7, 456, 227, 7, 11, 15, 7, 24, 624, 7, 168, 216, 7, 12, 11, 7, 63, 240, 7, 11, 23, 7, 59, 24, 7, 48, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_11155_11203 : Covers 11155 11203 :=
  block (lo := 11155) [7, 107, 11, 7, 23, 27, 7, 11, 167, 7, 275, 47, 7, 15, 179, 7, 72, 11, 7, 156, 15, 7, 11, 159, 7, 119, 23, 7, 120, 180, 7, 27, 11, 7, 15, 384, 7, 11, 123, 7, 48, 15, 7, 240, 27, 7, 87, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_11203_11251 : Covers 11203 11251 :=
  block (lo := 11203) [7, 132, 147, 7, 11, 59, 7, 15, 35, 7, 83, 23, 7, 84, 11, 7, 39, 504, 7, 11, 156, 7, 23, 12, 7, 35, 75, 7, 15, 11, 7, 72, 47, 7, 11, 15, 7, 348, 204, 7, 227, 87, 7, 167, 11, 7, 299, 120] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_11251_11299 : Covers 11251 11299 :=
  block (lo := 11251) [7, 11, 143, 7, 204, 95, 7, 23, 15, 7, 203, 11, 7, 27, 480, 7, 11, 63, 7, 60, 480, 7, 15, 96, 7, 39, 11, 7, 35, 15, 7, 11, 36, 7, 60, 384, 7, 215, 135, 7, 23, 11, 7, 15, 39, 7, 11, 119] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_11299_11347 : Covers 11299 11347 :=
  block (lo := 11299) [7, 195, 15, 7, 27, 47, 7, 144, 11, 7, 276, 180, 7, 11, 23, 7, 15, 27, 7, 408, 192, 7, 552, 11, 7, 23, 168, 7, 11, 279, 7, 35, 263, 7, 39, 96, 7, 15, 11, 7, 336, 75, 7, 11, 15, 7, 300, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_11347_11395 : Covers 11347 11395 :=
  block (lo := 11347) [7, 156, 60, 7, 147, 11, 7, 276, 27, 7, 11, 96, 7, 24, 63, 7, 36, 15, 7, 255, 11, 7, 60, 240, 7, 11, 47, 7, 24, 123, 7, 15, 23, 7, 27, 11, 7, 60, 15, 7, 11, 156, 7, 23, 84, 7, 36, 27] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_11395_11443 : Covers 11395 11443 :=
  block (lo := 11395) [7, 47, 11, 7, 15, 303, 7, 11, 276, 7, 84, 15, 7, 96, 39, 7, 59, 11, 7, 75, 35, 7, 11, 83, 7, 15, 107, 7, 23, 147, 7, 84, 11, 7, 180, 240, 7, 11, 27, 7, 120, 179, 7, 180, 275, 7, 15, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_11443_11491 : Covers 11443 11491 :=
  block (lo := 11443) [7, 95, 23, 7, 11, 15, 7, 48, 75, 7, 96, 63, 7, 23, 11, 7, 27, 540, 7, 11, 203, 7, 47, 35, 7, 60, 15, 7, 72, 11, 7, 107, 119, 7, 11, 23, 7, 108, 312, 7, 15, 207, 7, 72, 11, 7, 23, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_11491_11539 : Covers 11491 11539 :=
  block (lo := 11491) [7, 11, 255, 7, 167, 372, 7, 27, 219, 7, 60, 11, 7, 15, 468, 7, 11, 468, 7, 120, 15, 7, 168, 36, 7, 63, 11, 7, 36, 24, 7, 11, 39, 7, 15, 24, 7, 36, 96, 7, 120, 11, 7, 35, 60, 7, 11, 95] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_11539_11587 : Covers 11539 11587 :=
  block (lo := 11539) [7, 108, 83, 7, 48, 23, 7, 15, 11, 7, 36, 27, 7, 11, 15, 7, 23, 59, 7, 36, 123, 7, 39, 11, 7, 203, 120, 7, 11, 35, 7, 147, 180, 7, 159, 15, 7, 27, 11, 7, 120, 39, 7, 11, 720, 7, 35, 312] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_11587_11635 : Covers 11587 11635 :=
  block (lo := 11587) [7, 15, 27, 7, 195, 11, 7, 216, 15, 7, 11, 276, 7, 84, 60, 7, 47, 12, 7, 279, 11, 7, 15, 23, 7, 11, 60, 7, 27, 15, 7, 39, 35, 7, 23, 11, 7, 135, 48, 7, 11, 27, 7, 15, 87, 7, 107, 252] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_11635_11683 : Covers 11635 11683 :=
  block (lo := 11635) [7, 35, 11, 7, 180, 63, 7, 11, 23, 7, 204, 84, 7, 216, 47, 7, 15, 11, 7, 23, 84, 7, 11, 15, 7, 240, 167, 7, 420, 83, 7, 12, 11, 7, 12, 35, 7, 11, 75, 7, 39, 23, 7, 36, 15, 7, 123, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_11683_11731 : Covers 11683 11731 :=
  block (lo := 11683) [7, 72, 120, 7, 11, 195, 7, 207, 135, 7, 15, 39, 7, 299, 11, 7, 60, 15, 7, 11, 179, 7, 83, 27, 7, 96, 23, 7, 119, 11, 7, 15, 120, 7, 11, 47, 7, 23, 15, 7, 156, 263, 7, 95, 11, 7, 120, 59] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_11731_11779 : Covers 11731 11779 :=
  block (lo := 11731) [7, 11, 63, 7, 15, 204, 7, 35, 107, 7, 47, 11, 7, 167, 27, 7, 11, 456, 7, 143, 39, 7, 23, 480, 7, 15, 11, 7, 59, 87, 7, 11, 15, 7, 468, 203, 7, 180, 336, 7, 27, 11, 7, 180, 23, 7, 11, 528] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_11779_11827 : Covers 11779 11827 :=
  block (lo := 11779) [7, 24, 132, 7, 36, 15, 7, 23, 11, 7, 35, 84, 7, 11, 207, 7, 63, 324, 7, 15, 36, 7, 72, 11, 7, 420, 15, 7, 11, 23, 7, 27, 60, 7, 180, 72, 7, 432, 11, 7, 15, 95, 7, 11, 27, 7, 135, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_11827_11875 : Covers 11827 11875 :=
  block (lo := 11827) [7, 83, 119, 7, 60, 11, 7, 120, 600, 7, 11, 96, 7, 15, 23, 7, 120, 132, 7, 39, 11, 7, 27, 275, 7, 11, 303, 7, 263, 47, 7, 75, 96, 7, 15, 11, 7, 123, 39, 7, 11, 15, 7, 108, 144, 7, 120, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_11875_11923 : Covers 11875 11923 :=
  block (lo := 11875) [7, 12, 11, 7, 47, 84, 7, 11, 48, 7, 23, 12, 7, 27, 15, 7, 35, 11, 7, 240, 75, 7, 11, 107, 7, 264, 27, 7, 15, 59, 7, 24, 11, 7, 132, 15, 7, 11, 108, 7, 84, 144, 7, 23, 63, 7, 227, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_11923_11971 : Covers 11923 11971 :=
  block (lo := 11923) [7, 15, 35, 7, 11, 168, 7, 215, 15, 7, 59, 192, 7, 84, 11, 7, 132, 23, 7, 11, 60, 7, 15, 120, 7, 47, 12, 7, 23, 11, 7, 156, 24, 7, 11, 48, 7, 39, 95, 7, 143, 36, 7, 15, 11, 7, 75, 179] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_11971_12019 : Covers 11971 12019 :=
  block (lo := 11971) [7, 11, 15, 7, 87, 35, 7, 156, 27, 7, 63, 11, 7, 23, 84, 7, 11, 120, 7, 624, 59, 7, 35, 15, 7, 240, 11, 7, 207, 144, 7, 11, 180, 7, 27, 23, 7, 15, 252, 7, 420, 11, 7, 72, 15, 7, 11, 27] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_12019_12067 : Covers 12019 12067 :=
  block (lo := 12019) [7, 59, 72, 7, 279, 156, 7, 135, 11, 7, 15, 84, 7, 11, 83, 7, 324, 15, 7, 96, 23, 7, 12, 11, 7, 27, 84, 7, 11, 96, 7, 15, 12, 7, 228, 12, 7, 84, 11, 7, 179, 24, 7, 11, 47, 7, 119, 24] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_12067_12115 : Covers 12067 12115 :=
  block (lo := 12067) [7, 60, 203, 7, 15, 11, 7, 39, 60, 7, 11, 15, 7, 75, 147, 7, 23, 36, 7, 47, 11, 7, 300, 60, 7, 11, 39, 7, 35, 27, 7, 120, 15, 7, 132, 11, 7, 87, 23, 7, 11, 123, 7, 107, 180, 7, 15, 96] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_12115_12163 : Covers 12115 12163 :=
  block (lo := 12115) [7, 23, 11, 7, 420, 15, 7, 11, 156, 7, 144, 159, 7, 255, 35, 7, 39, 11, 7, 15, 27, 7, 11, 23, 7, 84, 15, 7, 299, 215, 7, 35, 11, 7, 23, 39, 7, 11, 219, 7, 15, 83, 7, 240, 167, 7, 27, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_12163_12211 : Covers 12163 12211 :=
  block (lo := 12163) [7, 252, 59, 7, 11, 216, 7, 203, 23, 7, 195, 27, 7, 15, 11, 7, 156, 35, 7, 11, 15, 7, 264, 252, 7, 39, 492, 7, 75, 11, 7, 59, 288, 7, 11, 63, 7, 27, 47, 7, 156, 15, 7, 84, 11, 7, 12, 84] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_12211_12259 : Covers 12211 12259 :=
  block (lo := 12211) [7, 11, 27, 7, 23, 107, 7, 15, 420, 7, 72, 11, 7, 47, 15, 7, 11, 75, 7, 123, 35, 7, 87, 96, 7, 60, 11, 7, 15, 504, 7, 11, 95, 7, 39, 15, 7, 23, 60, 7, 215, 11, 7, 180, 255, 7, 11, 36] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_12259_12307 : Covers 12259 12307 :=
  block (lo := 12259) [7, 15, 275, 7, 108, 39, 7, 120, 11, 7, 107, 23, 7, 11, 156, 7, 444, 87, 7, 27, 83, 7, 15, 11, 7, 159, 180, 7, 11, 15, 7, 95, 27, 7, 47, 135, 7, 84, 11, 7, 35, 147, 7, 11, 23, 7, 168, 303] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_12307_12355 : Covers 12307 12355 :=
  block (lo := 12307) [7, 207, 15, 7, 180, 11, 7, 23, 384, 7, 11, 143, 7, 83, 39, 7, 15, 315, 7, 179, 11, 7, 132, 15, 7, 11, 35, 7, 120, 23, 7, 168, 47, 7, 12, 11, 7, 15, 120, 7, 11, 360, 7, 35, 15, 7, 63, 480] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_12355_12403 : Covers 12355 12403 :=
  block (lo := 12355) [7, 27, 11, 7, 39, 119, 7, 11, 159, 7, 15, 504, 7, 59, 23, 7, 219, 11, 7, 156, 107, 7, 11, 39, 7, 23, 132, 7, 216, 35, 7, 15, 11, 7, 143, 300, 7, 11, 15, 7, 27, 60, 7, 275, 36, 7, 35, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_12403_12451 : Covers 12403 12451 :=
  block (lo := 12403) [7, 276, 87, 7, 11, 27, 7, 144, 207, 7, 23, 15, 7, 39, 11, 7, 119, 420, 7, 11, 276, 7, 84, 59, 7, 15, 756, 7, 47, 11, 7, 27, 15, 7, 11, 36, 7, 279, 299, 7, 83, 96, 7, 23, 11, 7, 15, 75] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_12451_12499 : Covers 12451 12499 :=
  block (lo := 12451) [7, 11, 60, 7, 59, 15, 7, 588, 60, 7, 312, 11, 7, 195, 215, 7, 11, 23, 7, 15, 504, 7, 27, 123, 7, 204, 11, 7, 23, 219, 7, 11, 48, 7, 300, 27, 7, 900, 72, 7, 15, 11, 7, 36, 135, 7, 11, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_12499_12547 : Covers 12499 12547 :=
  block (lo := 12499) [7, 47, 23, 7, 35, 179, 7, 192, 11, 7, 255, 263, 7, 11, 59, 7, 108, 252, 7, 48, 15, 7, 159, 11, 7, 75, 27, 7, 11, 180, 7, 39, 143, 7, 15, 23, 7, 84, 11, 7, 63, 15, 7, 11, 108, 7, 23, 47] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_12547_12595 : Covers 12547 12595 :=
  block (lo := 12547) [7, 120, 39, 7, 27, 11, 7, 15, 264, 7, 11, 60, 7, 48, 15, 7, 276, 27, 7, 83, 11, 7, 47, 63, 7, 11, 60, 7, 15, 372, 7, 23, 279, 7, 132, 11, 7, 96, 228, 7, 11, 35, 7, 27, 72, 7, 179, 36] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_12595_12643 : Covers 12595 12643 :=
  block (lo := 12595) [7, 15, 11, 7, 227, 23, 7, 11, 15, 7, 35, 39, 7, 303, 72, 7, 23, 11, 7, 132, 47, 7, 11, 180, 7, 87, 264, 7, 588, 15, 7, 180, 11, 7, 27, 144, 7, 11, 23, 7, 75, 255, 7, 15, 35, 7, 263, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_12643_12691 : Covers 12643 12691 :=
  block (lo := 12643) [7, 23, 15, 7, 11, 83, 7, 264, 84, 7, 276, 252, 7, 35, 11, 7, 15, 168, 7, 11, 39, 7, 147, 15, 7, 27, 36, 7, 180, 11, 7, 96, 203, 7, 11, 36, 7, 15, 27, 7, 120, 47, 7, 144, 11, 7, 83, 35] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_12691_12739 : Covers 12691 12739 :=
  block (lo := 12691) [7, 11, 107, 7, 48, 135, 7, 219, 23, 7, 15, 11, 7, 36, 108, 7, 11, 15, 7, 23, 204, 7, 95, 119, 7, 59, 11, 7, 96, 27, 7, 11, 276, 7, 63, 192, 7, 228, 15, 7, 432, 11, 7, 12, 48, 7, 11, 147] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_12739_12787 : Covers 12739 12787 :=
  block (lo := 12739) [7, 167, 35, 7, 15, 143, 7, 27, 11, 7, 87, 15, 7, 11, 47, 7, 195, 63, 7, 35, 27, 7, 132, 11, 7, 15, 23, 7, 11, 180, 7, 168, 15, 7, 119, 59, 7, 23, 11, 7, 123, 300, 7, 11, 75, 7, 15, 215] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_12787_12835 : Covers 12787 12835 :=
  block (lo := 12787) [7, 108, 336, 7, 120, 11, 7, 12, 315, 7, 11, 23, 7, 24, 132, 7, 59, 372, 7, 15, 11, 7, 23, 84, 7, 11, 15, 7, 39, 24, 7, 63, 36, 7, 120, 11, 7, 27, 227, 7, 11, 36, 7, 135, 23, 7, 420, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_12835_12883 : Covers 12835 12883 :=
  block (lo := 12835) [7, 264, 11, 7, 12, 123, 7, 11, 35, 7, 47, 72, 7, 15, 63, 7, 60, 11, 7, 95, 15, 7, 11, 156, 7, 35, 59, 7, 27, 23, 7, 60, 11, 7, 15, 48, 7, 11, 108, 7, 23, 15, 7, 87, 312, 7, 60, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_12883_12931 : Covers 12883 12931 :=
  block (lo := 12883) [7, 147, 24, 7, 11, 299, 7, 15, 39, 7, 215, 35, 7, 60, 11, 7, 132, 60, 7, 11, 263, 7, 107, 167, 7, 23, 372, 7, 15, 11, 7, 47, 27, 7, 11, 15, 7, 744, 87, 7, 168, 156, 7, 207, 11, 7, 39, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_12931_12979 : Covers 12931 12979 :=
  block (lo := 12931) [7, 11, 96, 7, 83, 252, 7, 227, 15, 7, 23, 11, 7, 96, 35, 7, 11, 39, 7, 119, 264, 7, 15, 27, 7, 240, 11, 7, 156, 15, 7, 11, 23, 7, 84, 60, 7, 75, 72, 7, 24, 11, 7, 15, 204, 7, 11, 203] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_12979_13027 : Covers 12979 13027 :=
  block (lo := 12979) [7, 27, 15, 7, 47, 36, 7, 39, 11, 7, 167, 264, 7, 11, 27, 7, 15, 23, 7, 108, 60, 7, 324, 11, 7, 63, 39, 7, 11, 36, 7, 180, 107, 7, 35, 60, 7, 15, 11, 7, 27, 24, 7, 11, 15, 7, 219, 24] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_13027_13075 : Covers 13027 13075 :=
  block (lo := 13027) [7, 143, 23, 7, 135, 11, 7, 263, 59, 7, 11, 179, 7, 23, 84, 7, 39, 15, 7, 195, 11, 7, 156, 87, 7, 11, 108, 7, 180, 60, 7, 15, 12, 7, 303, 11, 7, 35, 15, 7, 11, 119, 7, 600, 27, 7, 23, 159] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_13075_13123 : Covers 13075 13123 :=
  block (lo := 13075) [7, 264, 11, 7, 15, 108, 7, 11, 275, 7, 60, 15, 7, 156, 95, 7, 12, 11, 7, 12, 23, 7, 11, 35, 7, 15, 84, 7, 147, 96, 7, 23, 11, 7, 315, 27, 7, 11, 228, 7, 35, 75, 7, 96, 39, 7, 15, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_13123_13171 : Covers 13123 13171 :=
  block (lo := 13123) [7, 456, 48, 7, 11, 15, 7, 24, 312, 7, 156, 219, 7, 27, 11, 7, 23, 83, 7, 11, 195, 7, 123, 84, 7, 60, 15, 7, 59, 11, 7, 120, 167, 7, 11, 108, 7, 24, 23, 7, 15, 227, 7, 35, 11, 7, 156, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_13171_13219 : Covers 13171 13219 :=
  block (lo := 13171) [7, 11, 240, 7, 27, 39, 7, 36, 87, 7, 83, 11, 7, 15, 108, 7, 11, 27, 7, 47, 15, 7, 276, 23, 7, 72, 11, 7, 12, 35, 7, 11, 180, 7, 15, 123, 7, 60, 59, 7, 252, 11, 7, 27, 168, 7, 11, 420] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_13219_13267 : Covers 13219 13267 :=
  block (lo := 13219) [7, 275, 63, 7, 107, 156, 7, 15, 11, 7, 72, 95, 7, 11, 15, 7, 207, 47, 7, 23, 216, 7, 143, 11, 7, 132, 119, 7, 11, 180, 7, 84, 35, 7, 27, 15, 7, 24, 11, 7, 47, 23, 7, 11, 83, 7, 87, 27] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_13267_13315 : Covers 13267 13315 :=
  block (lo := 13267) [7, 15, 336, 7, 23, 11, 7, 279, 15, 7, 11, 120, 7, 144, 203, 7, 63, 327, 7, 312, 11, 7, 15, 39, 7, 11, 23, 7, 204, 15, 7, 276, 135, 7, 75, 11, 7, 23, 27, 7, 11, 87, 7, 15, 159, 7, 228, 63] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_13315_13363 : Covers 13315 13363 :=
  block (lo := 13315) [7, 72, 11, 7, 35, 204, 7, 11, 216, 7, 59, 23, 7, 39, 107, 7, 15, 11, 7, 72, 299, 7, 11, 15, 7, 108, 252, 7, 228, 27, 7, 12, 11, 7, 12, 408, 7, 11, 35, 7, 24, 552, 7, 36, 15, 7, 12, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_13363_13411 : Covers 13363 13411 :=
  block (lo := 13363) [7, 12, 384, 7, 11, 180, 7, 23, 95, 7, 15, 47, 7, 63, 11, 7, 60, 15, 7, 11, 27, 7, 39, 83, 7, 96, 123, 7, 192, 11, 7, 15, 147, 7, 11, 255, 7, 84, 15, 7, 23, 35, 7, 180, 11, 7, 27, 180] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_13411_13459 : Covers 13411 13459 :=
  block (lo := 13411) [7, 11, 279, 7, 15, 192, 7, 95, 720, 7, 35, 11, 7, 72, 23, 7, 11, 215, 7, 168, 324, 7, 135, 195, 7, 15, 11, 7, 156, 768, 7, 11, 15, 7, 180, 60, 7, 27, 75, 7, 24, 11, 7, 143, 35, 7, 11, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_13459_13507 : Covers 13459 13507 :=
  block (lo := 13459) [7, 60, 27, 7, 48, 15, 7, 47, 11, 7, 23, 59, 7, 11, 108, 7, 48, 120, 7, 15, 12, 7, 119, 11, 7, 299, 15, 7, 11, 107, 7, 60, 23, 7, 276, 275, 7, 12, 11, 7, 15, 27, 7, 11, 227, 7, 60, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_13507_13555 : Covers 13507 13555 :=
  block (lo := 13507) [7, 336, 83, 7, 123, 11, 7, 303, 168, 7, 11, 39, 7, 15, 180, 7, 35, 23, 7, 27, 11, 7, 132, 228, 7, 11, 228, 7, 23, 12, 7, 300, 27, 7, 15, 11, 7, 207, 48, 7, 11, 15, 7, 83, 60, 7, 96, 36] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_13555_13603 : Covers 13555 13603 :=
  block (lo := 13555) [7, 39, 11, 7, 95, 75, 7, 11, 36, 7, 27, 87, 7, 23, 15, 7, 132, 11, 7, 35, 39, 7, 11, 27, 7, 315, 47, 7, 15, 203, 7, 59, 11, 7, 72, 15, 7, 11, 63, 7, 264, 143, 7, 180, 119, 7, 23, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_13603_13651 : Covers 13603 13651 :=
  block (lo := 13603) [7, 15, 168, 7, 11, 35, 7, 327, 15, 7, 39, 147, 7, 227, 11, 7, 96, 348, 7, 11, 23, 7, 15, 300, 7, 195, 300, 7, 275, 11, 7, 23, 60, 7, 11, 36, 7, 84, 12, 7, 27, 59, 7, 15, 11, 7, 120, 47] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_13651_13699 : Covers 13651 13699 :=
  block (lo := 13651) [7, 11, 15, 7, 63, 23, 7, 119, 35, 7, 179, 11, 7, 636, 303, 7, 11, 456, 7, 39, 75, 7, 47, 15, 7, 35, 11, 7, 219, 300, 7, 11, 528, 7, 203, 63, 7, 15, 23, 7, 279, 11, 7, 123, 15, 7, 11, 60] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_13699_13747 : Covers 13699 13747 :=
  block (lo := 13699) [7, 23, 135, 7, 216, 300, 7, 159, 11, 7, 15, 35, 7, 11, 60, 7, 480, 15, 7, 516, 47, 7, 27, 11, 7, 780, 195, 7, 11, 60, 7, 15, 59, 7, 23, 27, 7, 167, 11, 7, 300, 144, 7, 11, 60, 7, 75, 39] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_13747_13795 : Covers 13747 13795 :=
  block (lo := 13747) [7, 63, 215, 7, 15, 11, 7, 60, 23, 7, 11, 15, 7, 27, 35, 7, 96, 576, 7, 23, 11, 7, 60, 264, 7, 11, 27, 7, 24, 119, 7, 35, 15, 7, 87, 11, 7, 39, 159, 7, 11, 23, 7, 144, 312, 7, 15, 95] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_13795_13843 : Covers 13795 13843 :=
  block (lo := 13795) [7, 83, 11, 7, 23, 15, 7, 11, 39, 7, 60, 107, 7, 180, 143, 7, 47, 11, 7, 15, 204, 7, 11, 59, 7, 263, 15, 7, 216, 87, 7, 72, 11, 7, 35, 279, 7, 11, 147, 7, 15, 264, 7, 27, 179, 7, 39, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_13843_13891 : Covers 13843 13891 :=
  block (lo := 13843) [7, 72, 324, 7, 11, 336, 7, 504, 27, 7, 207, 23, 7, 15, 11, 7, 107, 39, 7, 11, 15, 7, 23, 204, 7, 456, 312, 7, 192, 11, 7, 12, 120, 7, 11, 83, 7, 35, 24, 7, 156, 15, 7, 72, 11, 7, 12, 27] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_13891_13939 : Covers 13891 13939 :=
  block (lo := 13891) [7, 11, 75, 7, 24, 60, 7, 15, 216, 7, 24, 11, 7, 36, 15, 7, 11, 288, 7, 87, 60, 7, 36, 35, 7, 27, 11, 7, 15, 23, 7, 11, 48, 7, 48, 15, 7, 179, 27, 7, 23, 11, 7, 59, 95, 7, 11, 123] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_13939_13987 : Covers 13939 13987 :=
  block (lo := 13939) [7, 15, 120, 7, 159, 335, 7, 84, 11, 7, 47, 108, 7, 11, 23, 7, 27, 207, 7, 180, 36, 7, 15, 11, 7, 23, 35, 7, 11, 15, 7, 48, 120, 7, 336, 39, 7, 12, 11, 7, 147, 228, 7, 11, 48, 7, 167, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_13987_14035 : Covers 13987 14035 :=
  block (lo := 13987) [7, 203, 15, 7, 132, 11, 7, 27, 47, 7, 11, 300, 7, 108, 83, 7, 15, 75, 7, 219, 11, 7, 36, 15, 7, 11, 60, 7, 180, 35, 7, 47, 23, 7, 59, 11, 7, 15, 108, 7, 11, 60, 7, 23, 15, 7, 27, 252] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_14035_14083 : Covers 14035 14083 :=
  block (lo := 14035) [7, 135, 11, 7, 87, 24, 7, 11, 36, 7, 15, 27, 7, 156, 276, 7, 315, 11, 7, 156, 24, 7, 11, 63, 7, 123, 24, 7, 23, 47, 7, 15, 11, 7, 39, 215, 7, 11, 15, 7, 300, 95, 7, 75, 59, 7, 132, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_14083_14131 : Covers 14083 14131 :=
  block (lo := 14083) [7, 35, 23, 7, 11, 39, 7, 480, 264, 7, 143, 15, 7, 23, 11, 7, 327, 204, 7, 11, 135, 7, 60, 179, 7, 15, 36, 7, 27, 11, 7, 132, 15, 7, 11, 23, 7, 63, 123, 7, 95, 27, 7, 39, 11, 7, 15, 119] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_14131_14179 : Covers 14131 14179 :=
  block (lo := 14131) [7, 11, 47, 7, 35, 15, 7, 96, 156, 7, 264, 11, 7, 12, 39, 7, 11, 228, 7, 15, 23, 7, 156, 252, 7, 47, 11, 7, 336, 255, 7, 11, 27, 7, 83, 59, 7, 87, 35, 7, 15, 11, 7, 60, 264, 7, 11, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_14179_14227 : Covers 14179 14227 :=
  block (lo := 14179) [7, 159, 227, 7, 39, 23, 7, 35, 11, 7, 27, 203, 7, 11, 336, 7, 23, 84, 7, 147, 15, 7, 192, 11, 7, 120, 228, 7, 11, 315, 7, 195, 87, 7, 15, 36, 7, 252, 11, 7, 420, 15, 7, 11, 36, 7, 47, 75] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_14227_14275 : Covers 14227 14275 :=
  block (lo := 14227) [7, 23, 299, 7, 60, 11, 7, 15, 143, 7, 11, 168, 7, 39, 15, 7, 123, 63, 7, 60, 11, 7, 180, 23, 7, 11, 59, 7, 15, 204, 7, 108, 39, 7, 23, 11, 7, 95, 207, 7, 11, 456, 7, 48, 35, 7, 108, 72] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_14275_14323 : Covers 14275 14323 :=
  block (lo := 14275) [7, 15, 11, 7, 120, 27, 7, 11, 15, 7, 24, 372, 7, 35, 132, 7, 203, 11, 7, 23, 408, 7, 11, 48, 7, 75, 12, 7, 288, 15, 7, 27, 11, 7, 120, 48, 7, 11, 48, 7, 24, 23, 7, 15, 27, 7, 24, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_14323_14371 : Covers 14323 14371 :=
  block (lo := 14323) [7, 156, 15, 7, 11, 60, 7, 228, 72, 7, 219, 12, 7, 107, 11, 7, 15, 47, 7, 11, 60, 7, 27, 15, 7, 156, 23, 7, 84, 11, 7, 39, 48, 7, 11, 27, 7, 15, 120, 7, 47, 132, 7, 119, 11, 7, 59, 83] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_14371_14419 : Covers 14371 14419 :=
  block (lo := 14371) [7, 11, 35, 7, 108, 84, 7, 299, 72, 7, 15, 11, 7, 27, 84, 7, 11, 15, 7, 35, 215, 7, 23, 36, 7, 300, 11, 7, 63, 167, 7, 11, 36, 7, 95, 84, 7, 540, 15, 7, 39, 11, 7, 255, 23, 7, 11, 48] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_14419_14467 : Covers 14419 14467 :=
  block (lo := 14419) [7, 303, 72, 7, 15, 35, 7, 23, 11, 7, 216, 15, 7, 11, 60, 7, 240, 27, 7, 135, 72, 7, 35, 11, 7, 15, 335, 7, 11, 23, 7, 84, 15, 7, 275, 240, 7, 59, 11, 7, 23, 84, 7, 11, 120, 7, 15, 12] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_14467_14515 : Covers 14467 14515 :=
  block (lo := 14467) [7, 39, 87, 7, 207, 11, 7, 156, 27, 7, 11, 47, 7, 420, 23, 7, 167, 119, 7, 15, 11, 7, 372, 147, 7, 11, 15, 7, 107, 159, 7, 215, 95, 7, 27, 11, 7, 60, 135, 7, 11, 180, 7, 120, 180, 7, 156, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_14515_14563 : Covers 14515 14563 :=
  block (lo := 14515) [7, 12, 11, 7, 143, 227, 7, 11, 63, 7, 23, 35, 7, 15, 252, 7, 84, 11, 7, 83, 15, 7, 11, 288, 7, 27, 255, 7, 35, 39, 7, 95, 11, 7, 15, 84, 7, 11, 27, 7, 87, 15, 7, 23, 75, 7, 504, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_14563_14611 : Covers 14563 14611 :=
  block (lo := 14563) [7, 336, 108, 7, 11, 120, 7, 15, 303, 7, 168, 207, 7, 252, 11, 7, 27, 23, 7, 11, 288, 7, 63, 72, 7, 327, 12, 7, 15, 11, 7, 35, 24, 7, 11, 15, 7, 384, 39, 7, 348, 36, 7, 263, 11, 7, 123, 84] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_14611_14659 : Covers 14611 14659 :=
  block (lo := 14611) [7, 11, 23, 7, 168, 47, 7, 27, 15, 7, 180, 11, 7, 23, 60, 7, 11, 35, 7, 59, 27, 7, 15, 96, 7, 147, 11, 7, 39, 15, 7, 11, 36, 7, 35, 23, 7, 288, 167, 7, 552, 11, 7, 15, 120, 7, 11, 39] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_14659_14707 : Covers 14659 14707 :=
  block (lo := 14659) [7, 219, 15, 7, 348, 279, 7, 180, 11, 7, 12, 27, 7, 11, 156, 7, 15, 299, 7, 63, 23, 7, 60, 11, 7, 87, 47, 7, 11, 59, 7, 23, 72, 7, 48, 576, 7, 15, 11, 7, 72, 180, 7, 11, 15, 7, 24, 135] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_14707_14755 : Covers 14707 14755 :=
  block (lo := 14707) [7, 47, 27, 7, 24, 11, 7, 132, 39, 7, 11, 300, 7, 119, 192, 7, 23, 15, 7, 252, 11, 7, 179, 35, 7, 11, 159, 7, 27, 72, 7, 15, 83, 7, 60, 11, 7, 75, 15, 7, 11, 27, 7, 204, 327, 7, 39, 47] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_14755_14803 : Covers 14755 14803 :=
  block (lo := 14755) [7, 23, 11, 7, 15, 107, 7, 11, 180, 7, 204, 15, 7, 108, 219, 7, 63, 11, 7, 27, 59, 7, 11, 23, 7, 15, 35, 7, 168, 360, 7, 72, 11, 7, 23, 108, 7, 11, 300, 7, 255, 203, 7, 35, 252, 7, 15, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_14803_14851 : Covers 14803 14851 :=
  block (lo := 14803) [7, 59, 24, 7, 11, 15, 7, 39, 23, 7, 27, 60, 7, 132, 11, 7, 215, 60, 7, 11, 47, 7, 299, 27, 7, 95, 15, 7, 180, 11, 7, 336, 60, 7, 11, 119, 7, 135, 84, 7, 15, 23, 7, 47, 11, 7, 35, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_14851_14899 : Covers 14851 14899 :=
  block (lo := 14851) [7, 11, 123, 7, 23, 87, 7, 288, 227, 7, 300, 11, 7, 15, 27, 7, 11, 263, 7, 408, 15, 7, 303, 143, 7, 180, 11, 7, 36, 180, 7, 11, 35, 7, 15, 39, 7, 23, 195, 7, 27, 11, 7, 72, 63, 7, 11, 167] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_14899_14947 : Covers 14899 14947 :=
  block (lo := 14899) [7, 35, 552, 7, 83, 27, 7, 15, 11, 7, 60, 23, 7, 11, 15, 7, 47, 444, 7, 96, 107, 7, 23, 11, 7, 39, 180, 7, 11, 147, 7, 27, 60, 7, 300, 15, 7, 240, 11, 7, 12, 240, 7, 11, 23, 7, 143, 335] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_14947_14995 : Covers 14947 14995 :=
  block (lo := 14947) [7, 15, 59, 7, 35, 11, 7, 23, 15, 7, 11, 696, 7, 84, 47, 7, 108, 347, 7, 75, 11, 7, 15, 159, 7, 11, 636, 7, 123, 15, 7, 59, 156, 7, 39, 11, 7, 47, 35, 7, 11, 63, 7, 15, 132, 7, 315, 720] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_14995_15043 : Covers 14995 15043 :=
  block (lo := 14995) [7, 179, 11, 7, 263, 39, 7, 11, 75, 7, 288, 132, 7, 27, 23, 7, 15, 11, 7, 312, 119, 7, 11, 15, 7, 23, 27, 7, 36, 303, 7, 83, 11, 7, 636, 47, 7, 11, 215, 7, 24, 35, 7, 39, 15, 7, 135, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_15043_15091 : Covers 15043 15091 :=
  block (lo := 15043) [7, 60, 288, 7, 11, 216, 7, 63, 12, 7, 15, 12, 7, 84, 11, 7, 60, 15, 7, 11, 95, 7, 59, 300, 7, 48, 552, 7, 87, 11, 7, 15, 23, 7, 11, 107, 7, 48, 15, 7, 195, 60, 7, 23, 11, 7, 207, 84] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_15091_15139 : Covers 15091 15139 :=
  block (lo := 15091) [7, 11, 96, 7, 15, 219, 7, 168, 27, 7, 84, 11, 7, 35, 228, 7, 11, 23, 7, 95, 84, 7, 335, 39, 7, 15, 11, 7, 23, 60, 7, 11, 15, 7, 27, 84, 7, 159, 36, 7, 107, 11, 7, 132, 60, 7, 11, 27] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_15139_15187 : Covers 15139 15187 :=
  block (lo := 15139) [7, 215, 23, 7, 63, 15, 7, 180, 11, 7, 83, 315, 7, 11, 96, 7, 35, 144, 7, 15, 12, 7, 252, 11, 7, 27, 15, 7, 11, 47, 7, 144, 39, 7, 288, 23, 7, 255, 11, 7, 15, 195, 7, 11, 96, 7, 23, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_15187_15235 : Covers 15187 15235 :=
  block (lo := 15187) [7, 75, 35, 7, 47, 11, 7, 96, 168, 7, 11, 227, 7, 15, 180, 7, 27, 95, 7, 35, 11, 7, 39, 59, 7, 11, 120, 7, 84, 27, 7, 23, 123, 7, 15, 11, 7, 252, 75, 7, 11, 15, 7, 167, 83, 7, 36, 156] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_15235_15283 : Covers 15235 15283 :=
  block (lo := 15235) [7, 63, 11, 7, 59, 23, 7, 11, 87, 7, 288, 180, 7, 300, 15, 7, 23, 11, 7, 120, 27, 7, 11, 48, 7, 47, 263, 7, 15, 276, 7, 39, 11, 7, 216, 15, 7, 11, 23, 7, 275, 300, 7, 216, 132, 7, 27, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_15283_15331 : Covers 15283 15331 :=
  block (lo := 15283) [7, 15, 39, 7, 11, 48, 7, 107, 15, 7, 147, 27, 7, 204, 11, 7, 75, 143, 7, 11, 255, 7, 15, 23, 7, 35, 135, 7, 227, 11, 7, 219, 204, 7, 11, 120, 7, 27, 12, 7, 39, 12, 7, 15, 11, 7, 47, 24] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_15331_15379 : Covers 15331 15379 :=
  block (lo := 15331) [7, 11, 15, 7, 324, 75, 7, 168, 23, 7, 123, 11, 7, 192, 95, 7, 11, 120, 7, 23, 144, 7, 36, 15, 7, 444, 11, 7, 27, 63, 7, 11, 168, 7, 159, 147, 7, 15, 119, 7, 143, 11, 7, 195, 15, 7, 11, 60] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_15379_15427 : Covers 15379 15427 :=
  block (lo := 15379) [7, 39, 120, 7, 23, 59, 7, 432, 11, 7, 15, 264, 7, 11, 35, 7, 83, 15, 7, 27, 39, 7, 264, 11, 7, 540, 23, 7, 11, 120, 7, 15, 27, 7, 59, 132, 7, 23, 11, 7, 132, 24, 7, 11, 219, 7, 360, 24] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_15427_15475 : Covers 15427 15475 :=
  block (lo := 15427) [7, 119, 156, 7, 15, 11, 7, 60, 108, 7, 11, 15, 7, 384, 179, 7, 135, 35, 7, 24, 11, 7, 23, 27, 7, 11, 63, 7, 60, 39, 7, 87, 15, 7, 35, 11, 7, 315, 204, 7, 11, 156, 7, 60, 23, 7, 15, 192] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_15475_15523 : Covers 15475 15523 :=
  block (lo := 15475) [7, 27, 11, 7, 167, 15, 7, 11, 347, 7, 60, 95, 7, 168, 27, 7, 12, 11, 7, 15, 35, 7, 11, 279, 7, 59, 15, 7, 203, 23, 7, 72, 11, 7, 216, 135, 7, 11, 39, 7, 15, 192, 7, 83, 180, 7, 75, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_15523_15571 : Covers 15523 15571 :=
  block (lo := 15523) [7, 123, 420, 7, 11, 27, 7, 179, 24, 7, 95, 36, 7, 15, 11, 7, 276, 264, 7, 11, 15, 7, 240, 35, 7, 23, 275, 7, 39, 11, 7, 27, 107, 7, 11, 59, 7, 564, 84, 7, 35, 15, 7, 327, 11, 7, 120, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_15571_15619 : Covers 15571 15619 :=
  block (lo := 15571) [7, 11, 216, 7, 60, 204, 7, 15, 12, 7, 23, 11, 7, 143, 15, 7, 11, 108, 7, 60, 60, 7, 27, 12, 7, 420, 11, 7, 15, 83, 7, 11, 23, 7, 47, 15, 7, 39, 60, 7, 84, 11, 7, 23, 84, 7, 11, 156] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_15619_15667 : Covers 15619 15667 :=
  block (lo := 15619) [7, 15, 315, 7, 108, 60, 7, 60, 11, 7, 12, 87, 7, 11, 36, 7, 24, 23, 7, 396, 63, 7, 15, 11, 7, 135, 27, 7, 11, 15, 7, 227, 47, 7, 60, 263, 7, 347, 11, 7, 96, 144, 7, 11, 180, 7, 35, 12] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_15667_15715 : Covers 15667 15715 :=
  block (lo := 15667) [7, 60, 15, 7, 27, 11, 7, 47, 215, 7, 11, 180, 7, 23, 159, 7, 15, 27, 7, 275, 11, 7, 120, 15, 7, 11, 60, 7, 144, 72, 7, 120, 35, 7, 63, 11, 7, 15, 203, 7, 11, 179, 7, 27, 15, 7, 23, 107] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_15715_15763 : Covers 15715 15763 :=
  block (lo := 15715) [7, 35, 11, 7, 299, 47, 7, 11, 27, 7, 15, 143, 7, 167, 327, 7, 147, 11, 7, 492, 23, 7, 11, 240, 7, 204, 39, 7, 47, 312, 7, 15, 11, 7, 27, 35, 7, 11, 15, 7, 240, 360, 7, 240, 87, 7, 59, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_15763_15811 : Covers 15763 15811 :=
  block (lo := 15763) [7, 83, 348, 7, 11, 23, 7, 60, 312, 7, 156, 15, 7, 279, 11, 7, 23, 75, 7, 11, 180, 7, 263, 60, 7, 15, 47, 7, 72, 11, 7, 63, 15, 7, 11, 39, 7, 120, 23, 7, 456, 147, 7, 203, 11, 7, 15, 207] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_15811_15859 : Covers 15811 15859 :=
  block (lo := 15811) [7, 11, 300, 7, 95, 15, 7, 35, 59, 7, 252, 11, 7, 132, 63, 7, 11, 168, 7, 15, 540, 7, 120, 23, 7, 39, 11, 7, 159, 27, 7, 11, 60, 7, 23, 83, 7, 59, 72, 7, 15, 11, 7, 75, 39, 7, 11, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_15859_15907 : Covers 15859 15907 :=
  block (lo := 15859) [7, 240, 192, 7, 120, 372, 7, 27, 11, 7, 35, 84, 7, 11, 107, 7, 168, 227, 7, 23, 15, 7, 47, 11, 7, 252, 84, 7, 11, 87, 7, 123, 75, 7, 15, 167, 7, 144, 11, 7, 156, 15, 7, 11, 35, 7, 27, 59] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_15907_15955 : Covers 15907 15955 :=
  block (lo := 15907) [7, 48, 95, 7, 23, 11, 7, 15, 279, 7, 11, 27, 7, 35, 15, 7, 96, 372, 7, 107, 11, 7, 132, 303, 7, 11, 23, 7, 15, 300, 7, 255, 143, 7, 132, 11, 7, 23, 324, 7, 11, 335, 7, 39, 123, 7, 48, 35] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_15955_16003 : Covers 15955 16003 :=
  block (lo := 15955) [7, 15, 11, 7, 119, 275, 7, 11, 15, 7, 75, 23, 7, 219, 39, 7, 35, 11, 7, 87, 179, 7, 11, 216, 7, 63, 780, 7, 27, 15, 7, 180, 11, 7, 227, 504, 7, 11, 59, 7, 264, 27, 7, 15, 23, 7, 420, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_16003_16051 : Covers 16003 16051 :=
  block (lo := 16003) [7, 36, 15, 7, 11, 203, 7, 23, 63, 7, 36, 516, 7, 207, 11, 7, 15, 359, 7, 11, 147, 7, 48, 15, 7, 516, 336, 7, 12, 11, 7, 12, 27, 7, 11, 96, 7, 15, 384, 7, 23, 12, 7, 135, 11, 7, 72, 95] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_16051_16099 : Covers 16051 16099 :=
  block (lo := 16051) [7, 11, 195, 7, 327, 35, 7, 108, 60, 7, 15, 11, 7, 39, 23, 7, 11, 15, 7, 84, 372, 7, 35, 27, 7, 23, 11, 7, 300, 59, 7, 11, 39, 7, 107, 192, 7, 47, 15, 7, 84, 11, 7, 180, 228, 7, 11, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_16099_16147 : Covers 16099 16147 :=
  block (lo := 16099) [7, 27, 60, 7, 15, 63, 7, 144, 11, 7, 23, 15, 7, 11, 27, 7, 335, 60, 7, 48, 207, 7, 39, 11, 7, 15, 588, 7, 11, 168, 7, 48, 15, 7, 83, 47, 7, 119, 11, 7, 27, 39, 7, 11, 167, 7, 15, 87] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_16147_16195 : Covers 16147 16195 :=
  block (lo := 16147) [7, 228, 96, 7, 240, 11, 7, 12, 159, 7, 11, 35, 7, 24, 132, 7, 228, 23, 7, 15, 11, 7, 147, 84, 7, 11, 15, 7, 23, 324, 7, 27, 36, 7, 204, 11, 7, 132, 228, 7, 11, 36, 7, 120, 27, 7, 279, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_16195_16243 : Covers 16195 16243 :=
  block (lo := 16195) [7, 59, 11, 7, 359, 48, 7, 11, 47, 7, 84, 72, 7, 15, 35, 7, 120, 11, 7, 120, 15, 7, 11, 327, 7, 60, 84, 7, 143, 75, 7, 35, 11, 7, 15, 23, 7, 11, 108, 7, 39, 15, 7, 95, 156, 7, 23, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_16243_16291 : Covers 16243 16291 :=
  block (lo := 16243) [7, 107, 24, 7, 11, 240, 7, 15, 12, 7, 408, 39, 7, 27, 11, 7, 63, 35, 7, 11, 23, 7, 204, 132, 7, 216, 27, 7, 15, 11, 7, 23, 87, 7, 11, 15, 7, 240, 60, 7, 59, 72, 7, 132, 11, 7, 276, 63] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_16291_16339 : Covers 16291 16339 :=
  block (lo := 16291) [7, 11, 108, 7, 27, 23, 7, 75, 15, 7, 192, 11, 7, 72, 48, 7, 11, 27, 7, 84, 35, 7, 15, 135, 7, 24, 11, 7, 255, 15, 7, 11, 156, 7, 207, 84, 7, 35, 23, 7, 179, 11, 7, 15, 75, 7, 11, 83] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_16339_16387 : Covers 16339 16387 :=
  block (lo := 16339) [7, 23, 15, 7, 108, 195, 7, 120, 11, 7, 39, 107, 7, 11, 120, 7, 15, 300, 7, 276, 12, 7, 87, 11, 7, 47, 143, 7, 11, 39, 7, 59, 275, 7, 23, 372, 7, 15, 11, 7, 35, 363, 7, 11, 15, 7, 168, 27] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_16387_16435 : Covers 16387 16435 :=
  block (lo := 16387) [7, 147, 60, 7, 180, 11, 7, 360, 23, 7, 11, 300, 7, 168, 192, 7, 107, 15, 7, 23, 11, 7, 75, 47, 7, 11, 35, 7, 60, 492, 7, 15, 120, 7, 312, 11, 7, 215, 15, 7, 11, 23, 7, 35, 119, 7, 47, 72] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_16435_16483 : Covers 16435 16483 :=
  block (lo := 16435) [7, 143, 11, 7, 15, 263, 7, 11, 108, 7, 63, 15, 7, 135, 335, 7, 27, 11, 7, 216, 264, 7, 11, 168, 7, 15, 23, 7, 39, 27, 7, 300, 11, 7, 336, 108, 7, 11, 95, 7, 167, 63, 7, 48, 47, 7, 15, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_16483_16531 : Covers 16483 16531 :=
  block (lo := 16483) [7, 60, 60, 7, 11, 15, 7, 27, 144, 7, 156, 23, 7, 300, 11, 7, 12, 123, 7, 11, 27, 7, 23, 144, 7, 275, 15, 7, 180, 11, 7, 60, 35, 7, 11, 240, 7, 39, 347, 7, 15, 132, 7, 60, 11, 7, 27, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_16531_16579 : Covers 16531 16579 :=
  block (lo := 16531) [7, 11, 87, 7, 84, 204, 7, 23, 39, 7, 60, 11, 7, 15, 108, 7, 11, 47, 7, 159, 15, 7, 108, 227, 7, 60, 11, 7, 12, 23, 7, 11, 315, 7, 15, 35, 7, 27, 63, 7, 23, 11, 7, 156, 564, 7, 11, 143] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_16579_16627 : Covers 16579 16627 :=
  block (lo := 16579) [7, 108, 27, 7, 35, 83, 7, 15, 11, 7, 60, 264, 7, 11, 15, 7, 84, 39, 7, 179, 216, 7, 24, 11, 7, 23, 60, 7, 11, 119, 7, 279, 24, 7, 299, 15, 7, 335, 11, 7, 87, 27, 7, 11, 48, 7, 83, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_16627_16675 : Covers 16627 16675 :=
  block (lo := 16627) [7, 15, 159, 7, 59, 11, 7, 35, 15, 7, 11, 215, 7, 47, 167, 7, 168, 216, 7, 27, 11, 7, 15, 504, 7, 11, 39, 7, 240, 15, 7, 408, 23, 7, 95, 11, 7, 276, 84, 7, 11, 35, 7, 15, 192, 7, 36, 276] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_16675_16723 : Covers 16675 16723 :=
  block (lo := 16675) [7, 300, 11, 7, 12, 147, 7, 11, 123, 7, 27, 47, 7, 48, 59, 7, 15, 11, 7, 347, 180, 7, 11, 15, 7, 255, 204, 7, 23, 120, 7, 252, 11, 7, 47, 39, 7, 11, 36, 7, 203, 135, 7, 59, 15, 7, 107, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_16723_16771 : Covers 16723 16771 :=
  block (lo := 16723) [7, 27, 23, 7, 11, 108, 7, 300, 219, 7, 15, 120, 7, 23, 11, 7, 132, 15, 7, 11, 60, 7, 215, 204, 7, 39, 279, 7, 300, 11, 7, 15, 47, 7, 11, 23, 7, 408, 15, 7, 27, 72, 7, 372, 11, 7, 23, 35] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_16771_16819 : Covers 16771 16819 :=
  block (lo := 16771) [7, 11, 120, 7, 15, 27, 7, 47, 75, 7, 60, 11, 7, 216, 119, 7, 11, 168, 7, 120, 23, 7, 108, 120, 7, 15, 11, 7, 36, 24, 7, 11, 15, 7, 39, 24, 7, 36, 420, 7, 120, 11, 7, 12, 27, 7, 11, 36] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_16819_16867 : Covers 16819 16867 :=
  block (lo := 16819) [7, 24, 35, 7, 48, 15, 7, 147, 11, 7, 195, 83, 7, 11, 263, 7, 23, 303, 7, 15, 132, 7, 27, 11, 7, 119, 15, 7, 11, 63, 7, 135, 312, 7, 75, 27, 7, 132, 11, 7, 15, 84, 7, 11, 59, 7, 179, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_16867_16915 : Covers 16867 16915 :=
  block (lo := 16867) [7, 23, 36, 7, 83, 11, 7, 216, 264, 7, 11, 36, 7, 15, 39, 7, 288, 132, 7, 252, 11, 7, 35, 23, 7, 11, 27, 7, 288, 95, 7, 48, 147, 7, 15, 11, 7, 36, 108, 7, 11, 15, 7, 63, 299, 7, 36, 216] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_16915_16963 : Covers 16915 16963 :=
  block (lo := 16915) [7, 47, 11, 7, 27, 87, 7, 11, 23, 7, 84, 195, 7, 60, 15, 7, 12, 11, 7, 23, 120, 7, 11, 39, 7, 35, 63, 7, 15, 120, 7, 84, 11, 7, 219, 15, 7, 11, 83, 7, 120, 23, 7, 27, 215, 7, 60, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_16963_17011 : Covers 16963 17011 :=
  block (lo := 16963) [7, 15, 120, 7, 11, 216, 7, 168, 15, 7, 167, 35, 7, 39, 11, 7, 59, 384, 7, 11, 156, 7, 15, 107, 7, 123, 23, 7, 35, 11, 7, 83, 39, 7, 11, 60, 7, 23, 75, 7, 63, 143, 7, 15, 11, 7, 156, 27] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_17011_17059 : Covers 17011 17059 :=
  block (lo := 17011) [7, 11, 15, 7, 180, 72, 7, 203, 300, 7, 119, 11, 7, 159, 35, 7, 11, 120, 7, 420, 47, 7, 23, 15, 7, 27, 11, 7, 107, 347, 7, 11, 179, 7, 147, 207, 7, 15, 27, 7, 135, 11, 7, 47, 15, 7, 11, 219] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_17059_17107 : Covers 17059 17107 :=
  block (lo := 17059) [7, 299, 252, 7, 216, 192, 7, 23, 11, 7, 15, 204, 7, 11, 180, 7, 27, 15, 7, 528, 36, 7, 255, 11, 7, 95, 24, 7, 11, 23, 7, 15, 24, 7, 35, 359, 7, 63, 11, 7, 23, 47, 7, 11, 159, 7, 300, 84] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_17107_17155 : Covers 17107 17155 :=
  block (lo := 17107) [7, 588, 39, 7, 15, 11, 7, 27, 528, 7, 11, 15, 7, 195, 23, 7, 47, 59, 7, 192, 11, 7, 396, 204, 7, 11, 108, 7, 87, 12, 7, 303, 15, 7, 252, 11, 7, 35, 107, 7, 11, 168, 7, 84, 72, 7, 15, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_17155_17203 : Covers 17155 17203 :=
  block (lo := 17155) [7, 60, 11, 7, 36, 15, 7, 11, 60, 7, 23, 27, 7, 36, 47, 7, 123, 11, 7, 15, 48, 7, 11, 35, 7, 48, 15, 7, 108, 312, 7, 75, 11, 7, 63, 108, 7, 11, 275, 7, 15, 327, 7, 23, 83, 7, 84, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_17203_17251 : Covers 17203 17251 :=
  block (lo := 17203) [7, 39, 27, 7, 11, 255, 7, 108, 59, 7, 347, 156, 7, 15, 11, 7, 36, 23, 7, 11, 15, 7, 95, 263, 7, 36, 35, 7, 23, 11, 7, 132, 204, 7, 11, 47, 7, 59, 312, 7, 168, 15, 7, 35, 11, 7, 60, 240] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_17251_17299 : Covers 17251 17299 :=
  block (lo := 17251) [7, 11, 23, 7, 24, 84, 7, 15, 36, 7, 39, 11, 7, 23, 15, 7, 11, 36, 7, 27, 60, 7, 359, 12, 7, 219, 11, 7, 15, 35, 7, 11, 27, 7, 363, 15, 7, 143, 303, 7, 144, 11, 7, 336, 108, 7, 11, 59] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_17299_17347 : Covers 17299 17347 :=
  block (lo := 17299) [7, 15, 120, 7, 240, 107, 7, 252, 11, 7, 27, 179, 7, 11, 63, 7, 48, 119, 7, 39, 23, 7, 15, 11, 7, 36, 300, 7, 11, 15, 7, 23, 35, 7, 36, 75, 7, 84, 11, 7, 12, 159, 7, 11, 168, 7, 227, 180] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_17347_17395 : Covers 17347 17395 :=
  block (lo := 17347) [7, 27, 15, 7, 72, 11, 7, 123, 207, 7, 11, 299, 7, 108, 27, 7, 15, 360, 7, 95, 11, 7, 36, 15, 7, 11, 396, 7, 39, 47, 7, 36, 216, 7, 84, 11, 7, 15, 23, 7, 11, 167, 7, 564, 15, 7, 87, 39] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_17395_17443 : Covers 17395 17443 :=
  block (lo := 17395) [7, 23, 11, 7, 35, 27, 7, 11, 120, 7, 15, 63, 7, 75, 336, 7, 195, 11, 7, 59, 123, 7, 11, 23, 7, 120, 192, 7, 168, 312, 7, 15, 11, 7, 23, 143, 7, 11, 15, 7, 264, 87, 7, 228, 27, 7, 12, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_17443_17491 : Covers 17443 17491 :=
  block (lo := 17443) [7, 279, 47, 7, 11, 756, 7, 35, 23, 7, 135, 15, 7, 72, 11, 7, 72, 95, 7, 11, 107, 7, 27, 363, 7, 15, 180, 7, 167, 11, 7, 72, 15, 7, 11, 27, 7, 84, 312, 7, 147, 23, 7, 83, 11, 7, 15, 84] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_17491_17539 : Covers 17491 17539 :=
  block (lo := 17491) [7, 11, 119, 7, 23, 15, 7, 159, 63, 7, 35, 11, 7, 27, 315, 7, 11, 39, 7, 15, 84, 7, 156, 47, 7, 107, 11, 7, 75, 135, 7, 11, 203, 7, 180, 924, 7, 23, 240, 7, 15, 11, 7, 312, 35, 7, 11, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_17539_17587 : Covers 17539 17587 :=
  block (lo := 17539) [7, 240, 60, 7, 27, 540, 7, 39, 11, 7, 360, 23, 7, 11, 48, 7, 60, 27, 7, 36, 15, 7, 23, 11, 7, 60, 39, 7, 11, 83, 7, 24, 227, 7, 15, 252, 7, 24, 11, 7, 60, 15, 7, 11, 23, 7, 60, 35] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_17587_17635 : Covers 17587 17635 :=
  block (lo := 17587) [7, 59, 255, 7, 303, 11, 7, 15, 27, 7, 11, 123, 7, 60, 15, 7, 35, 275, 7, 47, 11, 7, 83, 324, 7, 11, 288, 7, 15, 23, 7, 335, 263, 7, 27, 11, 7, 203, 288, 7, 11, 408, 7, 75, 359, 7, 216, 27] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_17635_17683 : Covers 17635 17683 :=
  block (lo := 17635) [7, 15, 11, 7, 252, 60, 7, 11, 15, 7, 24, 59, 7, 95, 23, 7, 87, 11, 7, 35, 60, 7, 11, 336, 7, 23, 12, 7, 456, 15, 7, 179, 11, 7, 420, 119, 7, 11, 27, 7, 47, 72, 7, 15, 39, 7, 72, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_17683_17731 : Covers 17683 17731 :=
  block (lo := 17683) [7, 227, 15, 7, 11, 35, 7, 180, 83, 7, 23, 87, 7, 252, 11, 7, 15, 180, 7, 11, 180, 7, 35, 15, 7, 215, 192, 7, 60, 11, 7, 143, 23, 7, 11, 36, 7, 15, 47, 7, 108, 96, 7, 23, 11, 7, 119, 24] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_17731_17779 : Covers 17731 17779 :=
  block (lo := 17731) [7, 11, 59, 7, 159, 39, 7, 27, 35, 7, 15, 11, 7, 47, 84, 7, 11, 15, 7, 263, 27, 7, 168, 456, 7, 35, 11, 7, 23, 60, 7, 11, 36, 7, 168, 12, 7, 396, 15, 7, 12, 11, 7, 39, 147, 7, 11, 63] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_17779_17827 : Covers 17779 17827 :=
  block (lo := 17779) [7, 87, 23, 7, 15, 120, 7, 420, 11, 7, 95, 15, 7, 11, 39, 7, 168, 132, 7, 468, 195, 7, 12, 11, 7, 15, 299, 7, 11, 48, 7, 359, 15, 7, 47, 23, 7, 27, 11, 7, 315, 59, 7, 11, 87, 7, 15, 203] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_17827_17875 : Covers 17827 17875 :=
  block (lo := 17827) [7, 363, 27, 7, 39, 11, 7, 107, 360, 7, 11, 168, 7, 63, 35, 7, 255, 179, 7, 15, 11, 7, 59, 39, 7, 11, 15, 7, 27, 143, 7, 23, 47, 7, 279, 11, 7, 612, 324, 7, 11, 27, 7, 207, 63, 7, 300, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_17875_17923 : Covers 17875 17923 :=
  block (lo := 17875) [7, 360, 11, 7, 12, 23, 7, 11, 95, 7, 24, 167, 7, 15, 75, 7, 23, 11, 7, 27, 15, 7, 11, 360, 7, 408, 552, 7, 123, 12, 7, 119, 11, 7, 15, 227, 7, 11, 23, 7, 60, 15, 7, 888, 612, 7, 147, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_17923_17971 : Covers 17923 17971 :=
  block (lo := 17923) [7, 23, 360, 7, 11, 47, 7, 15, 24, 7, 27, 60, 7, 59, 11, 7, 552, 107, 7, 11, 35, 7, 39, 23, 7, 300, 60, 7, 15, 11, 7, 299, 588, 7, 11, 15, 7, 35, 24, 7, 75, 39, 7, 204, 11, 7, 167, 255] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_17971_18019 : Covers 17971 18019 :=
  block (lo := 17971) [7, 11, 207, 7, 360, 315, 7, 83, 15, 7, 132, 11, 7, 36, 27, 7, 11, 108, 7, 23, 120, 7, 15, 35, 7, 60, 11, 7, 240, 15, 7, 11, 168, 7, 264, 204, 7, 48, 363, 7, 27, 11, 7, 15, 275, 7, 11, 60] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_18019_18067 : Covers 18019 18067 :=
  block (lo := 18019) [7, 47, 15, 7, 23, 27, 7, 63, 11, 7, 215, 48, 7, 11, 60, 7, 15, 12, 7, 87, 219, 7, 132, 11, 7, 303, 23, 7, 11, 60, 7, 27, 159, 7, 228, 72, 7, 15, 11, 7, 39, 83, 7, 11, 15, 7, 48, 47] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_18067_18115 : Covers 18067 18115 :=
  block (lo := 18067) [7, 240, 143, 7, 95, 11, 7, 75, 84, 7, 11, 23, 7, 324, 59, 7, 119, 15, 7, 123, 11, 7, 23, 195, 7, 11, 180, 7, 60, 35, 7, 15, 107, 7, 83, 11, 7, 480, 15, 7, 11, 240, 7, 59, 23, 7, 35, 156] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_18115_18163 : Covers 18115 18163 :=
  block (lo := 18115) [7, 39, 11, 7, 15, 24, 7, 11, 135, 7, 120, 15, 7, 27, 203, 7, 252, 11, 7, 276, 39, 7, 11, 180, 7, 15, 27, 7, 263, 23, 7, 84, 11, 7, 216, 63, 7, 11, 156, 7, 23, 72, 7, 47, 12, 7, 15, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_18163_18211 : Covers 18163 18211 :=
  block (lo := 18163) [7, 35, 95, 7, 11, 15, 7, 180, 492, 7, 39, 327, 7, 384, 11, 7, 207, 27, 7, 11, 83, 7, 75, 60, 7, 23, 15, 7, 84, 11, 7, 96, 303, 7, 11, 35, 7, 179, 119, 7, 15, 47, 7, 27, 11, 7, 159, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_18211_18259 : Covers 18211 18259 :=
  block (lo := 18211) [7, 11, 147, 7, 35, 120, 7, 167, 27, 7, 23, 11, 7, 15, 264, 7, 11, 228, 7, 39, 15, 7, 168, 36, 7, 180, 11, 7, 12, 383, 7, 11, 23, 7, 15, 120, 7, 228, 35, 7, 347, 11, 7, 23, 59, 7, 11, 27] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_18259_18307 : Covers 18259 18307 :=
  block (lo := 18259) [7, 119, 180, 7, 60, 72, 7, 15, 11, 7, 123, 168, 7, 11, 15, 7, 168, 23, 7, 279, 36, 7, 180, 11, 7, 27, 228, 7, 11, 159, 7, 315, 24, 7, 120, 15, 7, 47, 11, 7, 72, 35, 7, 11, 48, 7, 63, 39] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_18307_18355 : Covers 18307 18355 :=
  block (lo := 18307) [7, 15, 23, 7, 107, 11, 7, 132, 15, 7, 11, 108, 7, 23, 72, 7, 27, 135, 7, 180, 11, 7, 15, 123, 7, 11, 75, 7, 84, 15, 7, 48, 87, 7, 12, 11, 7, 39, 108, 7, 11, 228, 7, 15, 35, 7, 23, 252] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_18355_18403 : Covers 18355 18403 :=
  block (lo := 18355) [7, 60, 11, 7, 147, 24, 7, 11, 39, 7, 47, 219, 7, 35, 96, 7, 15, 11, 7, 72, 23, 7, 11, 15, 7, 264, 195, 7, 168, 167, 7, 23, 11, 7, 192, 84, 7, 11, 96, 7, 24, 12, 7, 63, 15, 7, 27, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_18403_18451 : Covers 18403 18451 :=
  block (lo := 18403) [7, 60, 263, 7, 11, 23, 7, 60, 47, 7, 15, 27, 7, 24, 11, 7, 23, 15, 7, 11, 108, 7, 87, 275, 7, 48, 59, 7, 383, 11, 7, 15, 180, 7, 11, 168, 7, 27, 15, 7, 108, 75, 7, 159, 11, 7, 132, 108] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_18451_18499 : Covers 18451 18499 :=
  block (lo := 18451) [7, 11, 27, 7, 15, 132, 7, 39, 276, 7, 132, 11, 7, 216, 60, 7, 11, 87, 7, 35, 24, 7, 48, 23, 7, 15, 11, 7, 27, 47, 7, 11, 15, 7, 23, 60, 7, 207, 132, 7, 63, 11, 7, 95, 143, 7, 11, 300] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_18499_18547 : Covers 18499 18547 :=
  block (lo := 18499) [7, 327, 60, 7, 47, 15, 7, 180, 11, 7, 240, 48, 7, 11, 123, 7, 39, 59, 7, 15, 36, 7, 35, 11, 7, 240, 15, 7, 11, 36, 7, 228, 27, 7, 203, 39, 7, 263, 11, 7, 15, 23, 7, 11, 168, 7, 59, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_18547_18595 : Covers 18547 18595 :=
  block (lo := 18547) [7, 168, 47, 7, 23, 11, 7, 87, 35, 7, 11, 60, 7, 15, 204, 7, 275, 215, 7, 143, 11, 7, 240, 27, 7, 11, 23, 7, 195, 107, 7, 147, 72, 7, 15, 11, 7, 23, 168, 7, 11, 15, 7, 84, 39, 7, 83, 132] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_18595_18643 : Covers 18595 18643 :=
  block (lo := 18595) [7, 27, 11, 7, 276, 84, 7, 11, 59, 7, 255, 23, 7, 36, 15, 7, 84, 11, 7, 119, 63, 7, 11, 47, 7, 335, 84, 7, 15, 387, 7, 72, 11, 7, 39, 15, 7, 11, 167, 7, 27, 300, 7, 456, 23, 7, 47, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_18643_18691 : Covers 18643 18691 :=
  block (lo := 18643) [7, 15, 179, 7, 11, 27, 7, 23, 15, 7, 108, 612, 7, 264, 11, 7, 135, 264, 7, 11, 327, 7, 15, 75, 7, 60, 300, 7, 215, 11, 7, 27, 83, 7, 11, 36, 7, 48, 240, 7, 23, 12, 7, 15, 11, 7, 360, 59] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_18691_18739 : Covers 18691 18739 :=
  block (lo := 18691) [7, 11, 15, 7, 279, 123, 7, 36, 299, 7, 227, 11, 7, 96, 23, 7, 11, 35, 7, 47, 300, 7, 27, 15, 7, 23, 11, 7, 59, 168, 7, 11, 276, 7, 35, 27, 7, 15, 95, 7, 564, 11, 7, 179, 15, 7, 11, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_18739_18787 : Covers 18739 18787 :=
  block (lo := 18739) [7, 75, 120, 7, 39, 132, 7, 312, 11, 7, 15, 384, 7, 11, 168, 7, 204, 15, 7, 108, 35, 7, 315, 11, 7, 36, 27, 7, 11, 96, 7, 15, 23, 7, 36, 360, 7, 35, 11, 7, 47, 24, 7, 11, 60, 7, 108, 12] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_18787_18835 : Covers 18787 18835 :=
  block (lo := 18787) [7, 107, 12, 7, 15, 11, 7, 192, 24, 7, 11, 15, 7, 39, 63, 7, 36, 23, 7, 59, 11, 7, 312, 35, 7, 11, 383, 7, 23, 84, 7, 123, 15, 7, 72, 11, 7, 60, 47, 7, 11, 156, 7, 27, 180, 7, 15, 279] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_18835_18883 : Covers 18835 18883 :=
  block (lo := 18835) [7, 203, 11, 7, 83, 15, 7, 11, 27, 7, 84, 60, 7, 23, 132, 7, 75, 11, 7, 15, 87, 7, 11, 168, 7, 135, 15, 7, 63, 59, 7, 195, 11, 7, 27, 23, 7, 11, 168, 7, 15, 39, 7, 35, 123, 7, 23, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_18883_18931 : Covers 18883 18931 :=
  block (lo := 18883) [7, 359, 215, 7, 11, 75, 7, 264, 300, 7, 59, 47, 7, 15, 11, 7, 420, 207, 7, 11, 15, 7, 240, 240, 7, 27, 119, 7, 219, 11, 7, 23, 168, 7, 11, 315, 7, 159, 27, 7, 708, 15, 7, 324, 11, 7, 35, 228] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_18931_18979 : Covers 18931 18979 :=
  block (lo := 18931) [7, 11, 39, 7, 180, 23, 7, 15, 96, 7, 87, 11, 7, 36, 15, 7, 11, 36, 7, 303, 59, 7, 36, 335, 7, 63, 11, 7, 15, 27, 7, 11, 35, 7, 167, 15, 7, 119, 23, 7, 39, 11, 7, 275, 468, 7, 11, 420] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_18979_19027 : Covers 18979 19027 :=
  block (lo := 18979) [7, 15, 12, 7, 120, 87, 7, 27, 11, 7, 327, 39, 7, 11, 408, 7, 384, 360, 7, 216, 27, 7, 15, 11, 7, 383, 48, 7, 11, 15, 7, 387, 95, 7, 23, 35, 7, 147, 11, 7, 840, 219, 7, 11, 168, 7, 27, 192] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_19027_19075 : Covers 19027 19075 :=
  block (lo := 19027) [7, 39, 15, 7, 35, 11, 7, 540, 23, 7, 11, 27, 7, 227, 72, 7, 15, 83, 7, 23, 11, 7, 63, 15, 7, 11, 107, 7, 47, 60, 7, 95, 72, 7, 135, 11, 7, 15, 35, 7, 11, 23, 7, 87, 15, 7, 75, 192] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_19075_19123 : Covers 19075 19123 :=
  block (lo := 19075) [7, 372, 11, 7, 23, 63, 7, 11, 420, 7, 15, 119, 7, 648, 147, 7, 372, 11, 7, 12, 363, 7, 11, 300, 7, 24, 23, 7, 27, 39, 7, 15, 11, 7, 36, 75, 7, 11, 15, 7, 324, 27, 7, 36, 252, 7, 335, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_19123_19171 : Covers 19123 19171 :=
  block (lo := 19123) [7, 47, 59, 7, 11, 135, 7, 60, 167, 7, 35, 15, 7, 72, 11, 7, 203, 84, 7, 11, 240, 7, 23, 299, 7, 15, 876, 7, 84, 11, 7, 59, 15, 7, 11, 36, 7, 120, 39, 7, 108, 180, 7, 12, 11, 7, 15, 47] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_19171_19219 : Covers 19171 19219 :=
  block (lo := 19171) [7, 11, 63, 7, 48, 15, 7, 23, 179, 7, 27, 11, 7, 35, 84, 7, 11, 96, 7, 15, 263, 7, 47, 27, 7, 120, 11, 7, 39, 23, 7, 11, 387, 7, 143, 215, 7, 83, 207, 7, 15, 11, 7, 167, 264, 7, 11, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_19219_19267 : Covers 19219 19267 :=
  block (lo := 19219) [7, 27, 75, 7, 228, 300, 7, 120, 11, 7, 12, 180, 7, 11, 23, 7, 35, 159, 7, 219, 15, 7, 59, 11, 7, 23, 123, 7, 11, 275, 7, 108, 279, 7, 15, 195, 7, 39, 11, 7, 27, 15, 7, 11, 119, 7, 107, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_19267_19315 : Covers 19267 19315 :=
  block (lo := 19267) [7, 179, 35, 7, 84, 11, 7, 15, 39, 7, 11, 360, 7, 228, 15, 7, 216, 240, 7, 35, 11, 7, 347, 83, 7, 11, 95, 7, 15, 264, 7, 27, 23, 7, 300, 11, 7, 216, 324, 7, 11, 47, 7, 23, 27, 7, 39, 36] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_19315_19363 : Covers 19315 19363 :=
  block (lo := 19315) [7, 15, 11, 7, 72, 35, 7, 11, 15, 7, 84, 84, 7, 59, 135, 7, 47, 11, 7, 60, 588, 7, 11, 48, 7, 95, 203, 7, 23, 15, 7, 84, 11, 7, 60, 27, 7, 11, 276, 7, 144, 84, 7, 15, 63, 7, 24, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_19363_19411 : Covers 19363 19411 :=
  block (lo := 19363) [7, 36, 15, 7, 11, 60, 7, 39, 35, 7, 36, 72, 7, 23, 11, 7, 15, 167, 7, 11, 60, 7, 275, 15, 7, 35, 27, 7, 72, 11, 7, 159, 84, 7, 11, 23, 7, 15, 132, 7, 303, 395, 7, 75, 11, 7, 23, 108] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_19411_19459 : Covers 19411 19459 :=
  block (lo := 19411) [7, 11, 83, 7, 27, 84, 7, 143, 36, 7, 15, 11, 7, 107, 60, 7, 11, 15, 7, 300, 23, 7, 168, 95, 7, 12, 11, 7, 35, 119, 7, 11, 75, 7, 288, 39, 7, 195, 15, 7, 360, 11, 7, 27, 335, 7, 11, 168] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_19459_19507 : Covers 19459 19507 :=
  block (lo := 19459) [7, 60, 312, 7, 15, 23, 7, 60, 11, 7, 47, 15, 7, 11, 35, 7, 23, 204, 7, 327, 252, 7, 95, 11, 7, 15, 264, 7, 11, 348, 7, 35, 15, 7, 27, 255, 7, 120, 11, 7, 119, 87, 7, 11, 39, 7, 15, 27] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_19507_19555 : Covers 19507 19555 :=
  block (lo := 19507) [7, 23, 96, 7, 240, 11, 7, 63, 47, 7, 11, 207, 7, 348, 240, 7, 348, 35, 7, 15, 11, 7, 279, 23, 7, 11, 15, 7, 179, 83, 7, 47, 120, 7, 23, 11, 7, 96, 27, 7, 11, 276, 7, 123, 252, 7, 408, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_19555_19603 : Covers 19555 19603 :=
  block (lo := 19555) [7, 180, 11, 7, 12, 39, 7, 11, 23, 7, 219, 180, 7, 15, 120, 7, 27, 11, 7, 23, 15, 7, 11, 408, 7, 228, 60, 7, 107, 27, 7, 87, 11, 7, 15, 48, 7, 11, 299, 7, 144, 15, 7, 39, 36, 7, 395, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_19603_19651 : Covers 19603 19651 :=
  block (lo := 19603) [7, 96, 227, 7, 11, 36, 7, 15, 123, 7, 36, 96, 7, 144, 11, 7, 12, 24, 7, 11, 27, 7, 24, 35, 7, 75, 23, 7, 15, 11, 7, 215, 347, 7, 11, 15, 7, 23, 327, 7, 35, 203, 7, 84, 11, 7, 27, 120] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_19651_19699 : Covers 19651 19699 :=
  block (lo := 19651) [7, 11, 47, 7, 39, 360, 7, 156, 15, 7, 420, 11, 7, 135, 75, 7, 11, 279, 7, 48, 204, 7, 15, 39, 7, 47, 11, 7, 36, 15, 7, 11, 408, 7, 264, 60, 7, 27, 107, 7, 24, 11, 7, 15, 23, 7, 11, 168] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_19699_19747 : Covers 19699 19747 :=
  block (lo := 19699) [7, 63, 15, 7, 315, 192, 7, 23, 11, 7, 96, 159, 7, 11, 179, 7, 15, 95, 7, 227, 276, 7, 120, 11, 7, 207, 84, 7, 11, 23, 7, 420, 39, 7, 123, 59, 7, 15, 11, 7, 23, 27, 7, 11, 15, 7, 35, 147] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_19747_19795 : Covers 19747 19795 :=
  block (lo := 19747) [7, 255, 396, 7, 84, 11, 7, 276, 144, 7, 11, 87, 7, 204, 23, 7, 59, 15, 7, 27, 11, 7, 39, 624, 7, 11, 143, 7, 180, 75, 7, 15, 27, 7, 120, 11, 7, 252, 15, 7, 11, 39, 7, 60, 47, 7, 63, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_19795_19843 : Covers 19795 19843 :=
  block (lo := 19795) [7, 35, 11, 7, 15, 399, 7, 11, 468, 7, 23, 15, 7, 347, 420, 7, 120, 11, 7, 47, 24, 7, 11, 27, 7, 15, 59, 7, 83, 63, 7, 39, 11, 7, 156, 35, 7, 11, 588, 7, 300, 195, 7, 23, 336, 7, 15, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_19843_19891 : Covers 19843 19891 :=
  block (lo := 19843) [7, 27, 39, 7, 11, 15, 7, 59, 72, 7, 119, 336, 7, 303, 11, 7, 96, 23, 7, 11, 48, 7, 135, 780, 7, 159, 15, 7, 23, 11, 7, 180, 255, 7, 11, 167, 7, 180, 35, 7, 15, 456, 7, 63, 11, 7, 60, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_19891_19939 : Covers 19891 19939 :=
  block (lo := 19891) [7, 11, 23, 7, 240, 27, 7, 35, 132, 7, 107, 11, 7, 15, 83, 7, 11, 59, 7, 60, 15, 7, 156, 60, 7, 123, 11, 7, 120, 444, 7, 11, 228, 7, 15, 23, 7, 36, 47, 7, 72, 11, 7, 12, 27, 7, 11, 336] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_19939_19987 : Covers 19939 19987 :=
  block (lo := 19939) [7, 39, 84, 7, 48, 227, 7, 15, 11, 7, 35, 588, 7, 11, 15, 7, 215, 335, 7, 359, 23, 7, 27, 11, 7, 180, 147, 7, 11, 108, 7, 23, 119, 7, 87, 15, 7, 132, 11, 7, 63, 179, 7, 11, 35, 7, 84, 143] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_19987_20035 : Covers 19987 20035 :=
  block (lo := 19987) [7, 15, 276, 7, 192, 11, 7, 36, 15, 7, 11, 47, 7, 27, 219, 7, 23, 600, 7, 60, 11, 7, 15, 63, 7, 11, 27, 7, 204, 15, 7, 48, 60, 7, 47, 11, 7, 59, 23, 7, 11, 83, 7, 15, 360, 7, 207, 35] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_20035_20083 : Covers 20035 20083 :=
  block (lo := 20035) [7, 23, 11, 7, 27, 299, 7, 11, 48, 7, 95, 384, 7, 203, 12, 7, 15, 11, 7, 39, 24, 7, 11, 15, 7, 107, 24, 7, 288, 36, 7, 135, 11, 7, 23, 275, 7, 11, 39, 7, 324, 60, 7, 27, 15, 7, 300, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_20083_20131 : Covers 20083 20131 :=
  block (lo := 20083) [7, 312, 35, 7, 11, 48, 7, 47, 23, 7, 15, 180, 7, 324, 11, 7, 123, 15, 7, 11, 63, 7, 159, 120, 7, 263, 75, 7, 39, 11, 7, 15, 108, 7, 11, 48, 7, 228, 15, 7, 335, 23, 7, 432, 11, 7, 255, 27] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_20131_20179 : Covers 20131 20179 :=
  block (lo := 20131) [7, 11, 135, 7, 15, 35, 7, 528, 95, 7, 312, 11, 7, 12, 87, 7, 11, 119, 7, 383, 83, 7, 35, 347, 7, 15, 11, 7, 47, 123, 7, 11, 15, 7, 63, 107, 7, 23, 27, 7, 180, 11, 7, 315, 228, 7, 11, 456] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_20179_20227 : Covers 20179 20227 :=
  block (lo := 20179) [7, 168, 363, 7, 75, 15, 7, 95, 11, 7, 299, 23, 7, 11, 300, 7, 27, 63, 7, 15, 143, 7, 23, 11, 7, 35, 15, 7, 11, 27, 7, 167, 72, 7, 276, 552, 7, 144, 11, 7, 15, 75, 7, 11, 23, 7, 39, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_20227_20275 : Covers 20227 20275 :=
  block (lo := 20227) [7, 47, 72, 7, 87, 11, 7, 23, 84, 7, 11, 35, 7, 15, 24, 7, 648, 39, 7, 132, 11, 7, 12, 203, 7, 11, 48, 7, 35, 23, 7, 63, 96, 7, 15, 11, 7, 336, 24, 7, 11, 15, 7, 143, 24, 7, 27, 47] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_20275_20323 : Covers 20275 20323 :=
  block (lo := 20275) [7, 215, 11, 7, 60, 95, 7, 11, 227, 7, 59, 27, 7, 288, 15, 7, 300, 11, 7, 75, 120, 7, 11, 420, 7, 23, 39, 7, 15, 180, 7, 35, 11, 7, 303, 15, 7, 11, 36, 7, 83, 359, 7, 108, 96, 7, 195, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_20323_20371 : Covers 20323 20371 :=
  block (lo := 20323) [7, 15, 27, 7, 11, 219, 7, 147, 15, 7, 23, 135, 7, 179, 11, 7, 39, 35, 7, 11, 47, 7, 15, 540, 7, 120, 180, 7, 27, 11, 7, 420, 23, 7, 11, 39, 7, 87, 387, 7, 279, 27, 7, 15, 11, 7, 312, 263] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_20371_20419 : Covers 20371 20419 :=
  block (lo := 20371) [7, 11, 15, 7, 780, 167, 7, 107, 120, 7, 24, 11, 7, 119, 144, 7, 11, 23, 7, 27, 35, 7, 48, 15, 7, 39, 11, 7, 23, 204, 7, 11, 27, 7, 75, 660, 7, 15, 120, 7, 72, 11, 7, 132, 15, 7, 11, 195] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_20419_20467 : Covers 20419 20467 :=
  block (lo := 20419) [7, 204, 23, 7, 420, 156, 7, 12, 11, 7, 15, 59, 7, 11, 96, 7, 47, 15, 7, 83, 60, 7, 60, 11, 7, 63, 207, 7, 11, 96, 7, 15, 204, 7, 39, 23, 7, 327, 11, 7, 35, 303, 7, 11, 48, 7, 23, 132] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_20467_20515 : Covers 20467 20515 :=
  block (lo := 20467) [7, 27, 12, 7, 15, 11, 7, 240, 63, 7, 11, 15, 7, 264, 27, 7, 143, 107, 7, 24, 11, 7, 87, 215, 7, 11, 35, 7, 359, 180, 7, 23, 15, 7, 263, 11, 7, 47, 144, 7, 11, 168, 7, 35, 12, 7, 15, 179] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_20515_20563 : Covers 20515 20563 :=
  block (lo := 20515) [7, 75, 11, 7, 156, 15, 7, 11, 108, 7, 204, 123, 7, 216, 39, 7, 23, 11, 7, 15, 135, 7, 11, 60, 7, 240, 15, 7, 363, 35, 7, 27, 11, 7, 147, 47, 7, 11, 23, 7, 15, 180, 7, 156, 27, 7, 35, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_20563_20611 : Covers 20563 20611 :=
  block (lo := 20563) [7, 23, 108, 7, 11, 63, 7, 168, 132, 7, 47, 36, 7, 15, 11, 7, 159, 168, 7, 11, 15, 7, 27, 23, 7, 120, 36, 7, 132, 11, 7, 12, 35, 7, 11, 27, 7, 24, 180, 7, 179, 15, 7, 24, 11, 7, 95, 144] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_20611_20659 : Covers 20611 20659 :=
  block (lo := 20611) [7, 11, 48, 7, 180, 12, 7, 15, 23, 7, 60, 11, 7, 27, 15, 7, 11, 108, 7, 23, 60, 7, 59, 12, 7, 299, 11, 7, 15, 24, 7, 11, 39, 7, 315, 15, 7, 123, 36, 7, 207, 11, 7, 203, 219, 7, 11, 159] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_20659_20707 : Covers 20659 20707 :=
  block (lo := 20659) [7, 15, 63, 7, 23, 75, 7, 384, 11, 7, 135, 84, 7, 11, 347, 7, 300, 27, 7, 1068, 119, 7, 15, 11, 7, 83, 23, 7, 11, 15, 7, 48, 59, 7, 348, 240, 7, 23, 11, 7, 516, 39, 7, 11, 95, 7, 24, 144] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_20707_20755 : Covers 20707 20755 :=
  block (lo := 20707) [7, 167, 15, 7, 47, 11, 7, 35, 27, 7, 11, 23, 7, 59, 420, 7, 15, 363, 7, 240, 11, 7, 23, 15, 7, 11, 336, 7, 227, 135, 7, 39, 180, 7, 27, 11, 7, 15, 24, 7, 11, 35, 7, 95, 15, 7, 108, 27] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_20755_20803 : Covers 20755 20803 :=
  block (lo := 20755) [7, 312, 11, 7, 12, 108, 7, 11, 263, 7, 15, 83, 7, 147, 96, 7, 312, 11, 7, 192, 75, 7, 11, 59, 7, 27, 179, 7, 395, 23, 7, 15, 11, 7, 60, 87, 7, 11, 15, 7, 23, 204, 7, 396, 35, 7, 192, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_20803_20851 : Covers 20803 20851 :=
  block (lo := 20803) [7, 12, 144, 7, 11, 276, 7, 24, 215, 7, 48, 15, 7, 35, 11, 7, 27, 48, 7, 11, 108, 7, 48, 47, 7, 15, 360, 7, 123, 11, 7, 120, 15, 7, 11, 143, 7, 60, 147, 7, 36, 95, 7, 347, 11, 7, 15, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_20851_20899 : Covers 20851 20899 :=
  block (lo := 20851) [7, 11, 359, 7, 107, 15, 7, 27, 252, 7, 23, 11, 7, 120, 59, 7, 11, 396, 7, 15, 27, 7, 219, 167, 7, 87, 11, 7, 156, 240, 7, 11, 23, 7, 84, 75, 7, 96, 83, 7, 15, 11, 7, 23, 47, 7, 11, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_20899_20947 : Covers 20899 20947 :=
  block (lo := 20899) [7, 348, 35, 7, 195, 396, 7, 84, 11, 7, 39, 27, 7, 11, 303, 7, 119, 23, 7, 35, 15, 7, 84, 11, 7, 72, 384, 7, 11, 39, 7, 83, 204, 7, 15, 299, 7, 27, 11, 7, 300, 15, 7, 11, 588, 7, 327, 84] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_20947_20995 : Covers 20947 20995 :=
  block (lo := 20947) [7, 96, 23, 7, 252, 11, 7, 15, 48, 7, 11, 335, 7, 23, 15, 7, 48, 47, 7, 39, 11, 7, 35, 180, 7, 11, 456, 7, 15, 12, 7, 60, 12, 7, 59, 11, 7, 240, 39, 7, 11, 27, 7, 24, 72, 7, 23, 399] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_20995_21043 : Covers 20995 21043 :=
  block (lo := 20995) [7, 15, 11, 7, 240, 195, 7, 11, 15, 7, 87, 60, 7, 36, 72, 7, 252, 11, 7, 27, 23, 7, 11, 255, 7, 35, 60, 7, 39, 15, 7, 23, 11, 7, 275, 300, 7, 11, 47, 7, 144, 60, 7, 15, 59, 7, 204, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_21043_21091 : Covers 21043 21091 :=
  block (lo := 21043) [7, 132, 15, 7, 11, 23, 7, 204, 143, 7, 27, 35, 7, 47, 11, 7, 15, 147, 7, 11, 207, 7, 60, 15, 7, 59, 156, 7, 35, 11, 7, 227, 123, 7, 11, 348, 7, 15, 23, 7, 299, 216, 7, 363, 11, 7, 96, 24] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_21091_21139 : Covers 21091 21139 :=
  block (lo := 21091) [7, 11, 228, 7, 63, 12, 7, 216, 39, 7, 15, 11, 7, 240, 27, 7, 11, 15, 7, 24, 84, 7, 96, 23, 7, 315, 11, 7, 60, 107, 7, 11, 167, 7, 23, 59, 7, 36, 15, 7, 27, 11, 7, 87, 83, 7, 11, 135] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_21139_21187 : Covers 21139 21187 :=
  block (lo := 21139) [7, 84, 420, 7, 15, 27, 7, 72, 11, 7, 120, 15, 7, 11, 168, 7, 59, 35, 7, 23, 203, 7, 84, 11, 7, 15, 48, 7, 11, 396, 7, 27, 15, 7, 35, 336, 7, 83, 11, 7, 120, 23, 7, 11, 27, 7, 15, 180] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_21187_21235 : Covers 21187 21235 :=
  block (lo := 21187) [7, 63, 96, 7, 23, 11, 7, 39, 84, 7, 11, 48, 7, 219, 12, 7, 168, 12, 7, 15, 11, 7, 27, 119, 7, 11, 15, 7, 303, 60, 7, 156, 63, 7, 372, 11, 7, 23, 120, 7, 11, 48, 7, 204, 12, 7, 60, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_21235_21283 : Covers 21235 21283 :=
  block (lo := 21235) [7, 12, 11, 7, 215, 47, 7, 11, 108, 7, 48, 23, 7, 15, 96, 7, 39, 11, 7, 36, 15, 7, 11, 35, 7, 203, 27, 7, 47, 143, 7, 252, 11, 7, 15, 39, 7, 11, 315, 7, 35, 15, 7, 48, 23, 7, 63, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_21283_21331 : Covers 21283 21331 :=
  block (lo := 21283) [7, 552, 168, 7, 11, 180, 7, 15, 195, 7, 75, 180, 7, 383, 11, 7, 83, 27, 7, 11, 275, 7, 204, 87, 7, 39, 35, 7, 15, 11, 7, 95, 179, 7, 11, 15, 7, 168, 144, 7, 23, 300, 7, 27, 11, 7, 59, 75] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_21331_21379 : Covers 21331 21379 :=
  block (lo := 21331) [7, 11, 180, 7, 143, 279, 7, 216, 15, 7, 384, 11, 7, 12, 23, 7, 11, 108, 7, 24, 252, 7, 15, 12, 7, 23, 11, 7, 36, 15, 7, 11, 60, 7, 27, 303, 7, 36, 159, 7, 132, 11, 7, 15, 48, 7, 11, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_21379_21427 : Covers 21379 21427 :=
  block (lo := 21379) [7, 123, 15, 7, 48, 39, 7, 72, 11, 7, 23, 359, 7, 11, 120, 7, 15, 84, 7, 60, 255, 7, 47, 11, 7, 27, 63, 7, 11, 95, 7, 48, 23, 7, 227, 240, 7, 15, 11, 7, 396, 264, 7, 11, 15, 7, 147, 24] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_21427_21475 : Covers 21427 21475 :=
  block (lo := 21427) [7, 35, 132, 7, 180, 11, 7, 327, 87, 7, 11, 107, 7, 275, 39, 7, 27, 15, 7, 119, 11, 7, 156, 468, 7, 11, 215, 7, 23, 27, 7, 15, 335, 7, 204, 11, 7, 132, 15, 7, 11, 288, 7, 47, 84, 7, 135, 59] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_21475_21523 : Covers 21475 21523 :=
  block (lo := 21475) [7, 180, 11, 7, 15, 120, 7, 11, 216, 7, 195, 15, 7, 23, 36, 7, 107, 11, 7, 252, 27, 7, 11, 39, 7, 15, 300, 7, 59, 83, 7, 480, 11, 7, 180, 23, 7, 11, 35, 7, 75, 47, 7, 48, 387, 7, 15, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_21523_21571 : Covers 21523 21571 :=
  block (lo := 21523) [7, 60, 300, 7, 11, 15, 7, 35, 120, 7, 228, 27, 7, 39, 11, 7, 47, 135, 7, 11, 23, 7, 83, 252, 7, 143, 15, 7, 180, 11, 7, 23, 39, 7, 11, 276, 7, 27, 59, 7, 15, 35, 7, 360, 11, 7, 359, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_21571_21619 : Covers 21571 21619 :=
  block (lo := 21571) [7, 11, 27, 7, 228, 23, 7, 207, 192, 7, 35, 11, 7, 15, 47, 7, 11, 348, 7, 59, 15, 7, 39, 252, 7, 95, 11, 7, 27, 24, 7, 11, 228, 7, 15, 159, 7, 47, 23, 7, 540, 11, 7, 279, 35, 7, 11, 60] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_21619_21667 : Covers 21619 21667 :=
  block (lo := 21619) [7, 23, 167, 7, 119, 123, 7, 15, 11, 7, 363, 144, 7, 11, 15, 7, 408, 219, 7, 27, 227, 7, 264, 11, 7, 147, 228, 7, 11, 59, 7, 39, 27, 7, 23, 15, 7, 180, 11, 7, 96, 60, 7, 11, 75, 7, 564, 35] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_21667_21715 : Covers 21667 21715 :=
  block (lo := 21667) [7, 15, 39, 7, 179, 11, 7, 135, 15, 7, 11, 383, 7, 263, 207, 7, 35, 63, 7, 23, 11, 7, 15, 27, 7, 11, 87, 7, 120, 15, 7, 348, 396, 7, 12, 11, 7, 167, 348, 7, 11, 23, 7, 15, 347, 7, 408, 275] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_21715_21763 : Covers 21715 21763 :=
  block (lo := 21715) [7, 27, 11, 7, 23, 240, 7, 11, 47, 7, 48, 39, 7, 60, 27, 7, 15, 11, 7, 35, 59, 7, 11, 15, 7, 168, 23, 7, 60, 315, 7, 47, 11, 7, 96, 83, 7, 11, 279, 7, 27, 107, 7, 36, 15, 7, 143, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_21763_21811 : Covers 21763 21811 :=
  block (lo := 21763) [7, 39, 203, 7, 11, 27, 7, 84, 564, 7, 15, 23, 7, 195, 11, 7, 87, 15, 7, 11, 39, 7, 23, 672, 7, 120, 516, 7, 83, 11, 7, 15, 300, 7, 11, 396, 7, 119, 15, 7, 180, 36, 7, 72, 11, 7, 107, 363] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_21811_21859 : Covers 21811 21859 :=
  block (lo := 21811) [7, 11, 36, 7, 15, 444, 7, 23, 35, 7, 39, 11, 7, 72, 108, 7, 11, 299, 7, 348, 95, 7, 27, 36, 7, 15, 11, 7, 63, 23, 7, 11, 15, 7, 84, 27, 7, 75, 179, 7, 23, 11, 7, 219, 84, 7, 11, 276] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_21859_21907 : Covers 21859 21907 :=
  block (lo := 21859) [7, 60, 47, 7, 147, 15, 7, 203, 11, 7, 383, 35, 7, 11, 23, 7, 135, 84, 7, 15, 180, 7, 215, 11, 7, 23, 15, 7, 11, 336, 7, 120, 132, 7, 360, 12, 7, 12, 11, 7, 15, 24, 7, 11, 143, 7, 387, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_21907_21955 : Covers 21907 21955 :=
  block (lo := 21907) [7, 87, 59, 7, 27, 11, 7, 83, 107, 7, 11, 119, 7, 15, 35, 7, 327, 27, 7, 132, 11, 7, 123, 47, 7, 11, 156, 7, 39, 147, 7, 35, 23, 7, 15, 11, 7, 876, 180, 7, 11, 15, 7, 23, 87, 7, 47, 39] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_21955_22003 : Covers 21955 22003 :=
  block (lo := 21955) [7, 120, 11, 7, 75, 335, 7, 11, 27, 7, 395, 132, 7, 107, 15, 7, 444, 11, 7, 143, 168, 7, 11, 227, 7, 348, 372, 7, 15, 36, 7, 60, 11, 7, 27, 15, 7, 11, 36, 7, 204, 59, 7, 108, 47, 7, 159, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_22003_22051 : Covers 22003 22051 :=
  block (lo := 22003) [7, 15, 23, 7, 11, 300, 7, 48, 15, 7, 756, 276, 7, 23, 11, 7, 95, 24, 7, 11, 35, 7, 15, 24, 7, 27, 192, 7, 279, 11, 7, 255, 84, 7, 11, 23, 7, 35, 27, 7, 396, 36, 7, 15, 11, 7, 23, 60] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_22051_22099 : Covers 22051 22099 :=
  block (lo := 22051) [7, 11, 15, 7, 168, 63, 7, 315, 60, 7, 672, 11, 7, 216, 60, 7, 11, 39, 7, 75, 23, 7, 263, 15, 7, 135, 11, 7, 72, 27, 7, 11, 59, 7, 84, 327, 7, 15, 120, 7, 35, 11, 7, 60, 15, 7, 11, 387] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_22099_22147 : Covers 22099 22147 :=
  block (lo := 22099) [7, 180, 144, 7, 36, 23, 7, 27, 11, 7, 15, 180, 7, 11, 95, 7, 23, 15, 7, 63, 27, 7, 303, 11, 7, 120, 35, 7, 11, 156, 7, 15, 84, 7, 156, 12, 7, 144, 11, 7, 12, 24, 7, 11, 135, 7, 27, 24] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_22147_22195 : Covers 22147 22195 :=
  block (lo := 22147) [7, 23, 63, 7, 15, 11, 7, 119, 147, 7, 11, 15, 7, 47, 255, 7, 39, 195, 7, 87, 11, 7, 203, 23, 7, 11, 123, 7, 144, 35, 7, 156, 15, 7, 23, 11, 7, 27, 300, 7, 11, 399, 7, 360, 180, 7, 15, 336] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_22195_22243 : Covers 22195 22243 :=
  block (lo := 22195) [7, 207, 11, 7, 59, 15, 7, 11, 23, 7, 179, 47, 7, 288, 87, 7, 63, 11, 7, 15, 315, 7, 11, 75, 7, 39, 15, 7, 27, 156, 7, 72, 11, 7, 47, 347, 7, 11, 107, 7, 15, 23, 7, 159, 39, 7, 132, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_22243_22291 : Covers 22243 22291 :=
  block (lo := 22243) [7, 35, 420, 7, 11, 216, 7, 300, 383, 7, 300, 95, 7, 15, 11, 7, 36, 423, 7, 11, 15, 7, 24, 84, 7, 36, 23, 7, 12, 11, 7, 12, 27, 7, 11, 35, 7, 23, 360, 7, 83, 15, 7, 59, 11, 7, 60, 219] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_22291_22339 : Covers 22291 22339 :=
  block (lo := 22291) [7, 11, 408, 7, 35, 39, 7, 15, 207, 7, 27, 11, 7, 63, 15, 7, 11, 168, 7, 84, 252, 7, 23, 27, 7, 180, 11, 7, 15, 108, 7, 11, 60, 7, 144, 15, 7, 156, 35, 7, 119, 11, 7, 39, 23, 7, 11, 87] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_22339_22387 : Covers 22339 22387 :=
  block (lo := 22339) [7, 15, 120, 7, 108, 47, 7, 23, 11, 7, 156, 168, 7, 11, 27, 7, 24, 123, 7, 195, 395, 7, 15, 11, 7, 192, 83, 7, 11, 15, 7, 84, 203, 7, 59, 147, 7, 24, 11, 7, 23, 35, 7, 11, 179, 7, 60, 480] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_22387_22435 : Covers 22387 22435 :=
  block (lo := 22387) [7, 48, 15, 7, 39, 11, 7, 36, 95, 7, 11, 300, 7, 143, 23, 7, 15, 552, 7, 83, 11, 7, 132, 15, 7, 11, 47, 7, 255, 215, 7, 27, 276, 7, 132, 11, 7, 15, 468, 7, 11, 63, 7, 227, 15, 7, 48, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_22435_22483 : Covers 22435 22483 :=
  block (lo := 22435) [7, 47, 11, 7, 180, 75, 7, 11, 708, 7, 15, 84, 7, 35, 119, 7, 167, 11, 7, 132, 195, 7, 11, 216, 7, 59, 335, 7, 216, 359, 7, 15, 11, 7, 60, 27, 7, 11, 15, 7, 159, 312, 7, 23, 372, 7, 192, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_22483_22531 : Covers 22483 22531 :=
  block (lo := 22483) [7, 387, 324, 7, 11, 83, 7, 63, 24, 7, 48, 15, 7, 27, 11, 7, 35, 23, 7, 11, 48, 7, 39, 60, 7, 15, 27, 7, 23, 11, 7, 75, 15, 7, 11, 59, 7, 147, 63, 7, 215, 39, 7, 420, 11, 7, 15, 108] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_22531_22579 : Covers 22531 22579 :=
  block (lo := 22531) [7, 11, 23, 7, 27, 15, 7, 300, 123, 7, 240, 11, 7, 23, 135, 7, 11, 27, 7, 15, 47, 7, 87, 159, 7, 395, 11, 7, 132, 228, 7, 11, 240, 7, 288, 23, 7, 348, 156, 7, 15, 11, 7, 27, 327, 7, 11, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_22579_22627 : Covers 22579 22627 :=
  block (lo := 22579) [7, 84, 39, 7, 63, 35, 7, 399, 11, 7, 96, 120, 7, 11, 147, 7, 60, 87, 7, 36, 15, 7, 35, 11, 7, 107, 59, 7, 11, 207, 7, 23, 83, 7, 15, 63, 7, 72, 11, 7, 39, 15, 7, 11, 240, 7, 75, 27] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_22627_22675 : Covers 22627 22675 :=
  block (lo := 22627) [7, 335, 276, 7, 132, 11, 7, 15, 35, 7, 11, 39, 7, 204, 15, 7, 23, 336, 7, 60, 11, 7, 195, 179, 7, 11, 336, 7, 15, 227, 7, 240, 60, 7, 123, 11, 7, 96, 23, 7, 11, 156, 7, 24, 660, 7, 275, 203] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_22675_22723 : Covers 22675 22723 :=
  block (lo := 22675) [7, 15, 11, 7, 135, 444, 7, 11, 15, 7, 119, 35, 7, 96, 47, 7, 27, 11, 7, 96, 39, 7, 11, 23, 7, 167, 84, 7, 35, 15, 7, 72, 11, 7, 23, 107, 7, 11, 168, 7, 363, 144, 7, 15, 12, 7, 59, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_22723_22771 : Covers 22723 22771 :=
  block (lo := 22723) [7, 95, 15, 7, 11, 263, 7, 27, 23, 7, 39, 83, 7, 75, 11, 7, 15, 468, 7, 11, 27, 7, 228, 15, 7, 168, 347, 7, 12, 11, 7, 35, 143, 7, 11, 47, 7, 15, 84, 7, 107, 23, 7, 240, 11, 7, 27, 204] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_22771_22819 : Covers 22771 22819 :=
  block (lo := 22771) [7, 11, 75, 7, 23, 432, 7, 360, 59, 7, 15, 11, 7, 72, 399, 7, 11, 15, 7, 39, 159, 7, 396, 300, 7, 255, 11, 7, 420, 63, 7, 11, 119, 7, 35, 180, 7, 23, 15, 7, 87, 11, 7, 207, 384, 7, 11, 95] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_22819_22867 : Covers 22819 22867 :=
  block (lo := 22819) [7, 84, 27, 7, 15, 383, 7, 143, 11, 7, 540, 15, 7, 11, 228, 7, 219, 84, 7, 36, 35, 7, 23, 11, 7, 15, 708, 7, 11, 216, 7, 47, 15, 7, 216, 87, 7, 35, 11, 7, 263, 27, 7, 11, 23, 7, 15, 39] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_22867_22915 : Covers 22867 22915 :=
  block (lo := 22867) [7, 60, 107, 7, 299, 11, 7, 23, 120, 7, 11, 168, 7, 135, 12, 7, 60, 75, 7, 15, 11, 7, 276, 35, 7, 11, 15, 7, 59, 23, 7, 83, 27, 7, 327, 11, 7, 39, 123, 7, 11, 120, 7, 84, 132, 7, 120, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_22915_22963 : Covers 22915 22963 :=
  block (lo := 22915) [7, 12, 11, 7, 47, 168, 7, 11, 39, 7, 27, 180, 7, 15, 23, 7, 84, 11, 7, 456, 15, 7, 11, 27, 7, 23, 35, 7, 108, 219, 7, 60, 11, 7, 15, 395, 7, 11, 59, 7, 63, 15, 7, 35, 95, 7, 39, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_22963_23011 : Covers 22963 23011 :=
  block (lo := 22963) [7, 27, 47, 7, 11, 143, 7, 15, 180, 7, 23, 192, 7, 120, 11, 7, 132, 39, 7, 11, 87, 7, 204, 63, 7, 47, 312, 7, 15, 11, 7, 36, 23, 7, 11, 15, 7, 315, 359, 7, 27, 279, 7, 23, 11, 7, 35, 408] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_23011_23059 : Covers 23011 23059 :=
  block (lo := 23011) [7, 11, 708, 7, 383, 27, 7, 39, 15, 7, 83, 11, 7, 156, 420, 7, 11, 23, 7, 384, 147, 7, 15, 47, 7, 24, 11, 7, 23, 15, 7, 11, 35, 7, 204, 144, 7, 63, 156, 7, 924, 11, 7, 15, 27, 7, 11, 215] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_23059_23107 : Covers 23059 23107 :=
  block (lo := 23059) [7, 35, 15, 7, 387, 327, 7, 60, 11, 7, 59, 324, 7, 11, 96, 7, 15, 12, 7, 203, 63, 7, 27, 11, 7, 275, 144, 7, 11, 123, 7, 444, 84, 7, 228, 23, 7, 15, 11, 7, 420, 95, 7, 11, 15, 7, 23, 75] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_23107_23155 : Covers 23107 23155 :=
  block (lo := 23107) [7, 227, 72, 7, 35, 11, 7, 96, 167, 7, 11, 288, 7, 27, 263, 7, 207, 15, 7, 47, 11, 7, 335, 240, 7, 11, 27, 7, 84, 180, 7, 15, 252, 7, 63, 11, 7, 83, 15, 7, 11, 135, 7, 228, 39, 7, 216, 72] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_23155_23203 : Covers 23155 23203 :=
  block (lo := 23155) [7, 59, 11, 7, 15, 23, 7, 11, 108, 7, 215, 15, 7, 276, 299, 7, 23, 11, 7, 300, 180, 7, 11, 303, 7, 15, 143, 7, 399, 179, 7, 159, 11, 7, 39, 108, 7, 11, 23, 7, 47, 35, 7, 27, 180, 7, 15, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_23203_23251 : Covers 23203 23251 :=
  block (lo := 23203) [7, 23, 60, 7, 11, 15, 7, 123, 27, 7, 35, 59, 7, 119, 11, 7, 336, 60, 7, 11, 96, 7, 360, 23, 7, 816, 15, 7, 195, 11, 7, 63, 60, 7, 11, 336, 7, 107, 47, 7, 15, 180, 7, 39, 11, 7, 300, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_23251_23299 : Covers 23251 23299 :=
  block (lo := 23251) [7, 11, 36, 7, 324, 387, 7, 363, 23, 7, 24, 11, 7, 15, 39, 7, 11, 347, 7, 23, 15, 7, 179, 276, 7, 27, 11, 7, 120, 203, 7, 11, 120, 7, 15, 132, 7, 95, 27, 7, 75, 11, 7, 132, 84, 7, 11, 35] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_23299_23347 : Covers 23299 23347 :=
  block (lo := 23299) [7, 300, 59, 7, 23, 255, 7, 15, 11, 7, 60, 47, 7, 11, 15, 7, 27, 84, 7, 299, 132, 7, 84, 11, 7, 60, 23, 7, 11, 27, 7, 59, 192, 7, 47, 15, 7, 23, 11, 7, 60, 408, 7, 11, 48, 7, 180, 107] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_23347_23395 : Covers 23347 23395 :=
  block (lo := 23347) [7, 15, 35, 7, 24, 11, 7, 27, 15, 7, 11, 23, 7, 39, 84, 7, 48, 167, 7, 35, 11, 7, 15, 87, 7, 11, 348, 7, 48, 15, 7, 108, 39, 7, 203, 11, 7, 180, 48, 7, 11, 59, 7, 15, 23, 7, 27, 143] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_23395_23443 : Covers 23395 23443 :=
  block (lo := 23395) [7, 147, 11, 7, 107, 35, 7, 11, 120, 7, 84, 27, 7, 228, 96, 7, 15, 11, 7, 372, 24, 7, 11, 15, 7, 63, 279, 7, 159, 23, 7, 84, 11, 7, 95, 180, 7, 11, 96, 7, 23, 39, 7, 48, 15, 7, 347, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_23443_23491 : Covers 23443 23491 :=
  block (lo := 23443) [7, 72, 27, 7, 11, 47, 7, 24, 35, 7, 15, 123, 7, 87, 11, 7, 216, 15, 7, 11, 335, 7, 143, 252, 7, 23, 147, 7, 27, 11, 7, 15, 59, 7, 11, 276, 7, 303, 15, 7, 135, 27, 7, 215, 11, 7, 219, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_23491_23539 : Covers 23491 23539 :=
  block (lo := 23491) [7, 11, 39, 7, 15, 444, 7, 240, 87, 7, 23, 11, 7, 59, 107, 7, 11, 540, 7, 27, 119, 7, 63, 263, 7, 15, 11, 7, 35, 48, 7, 11, 15, 7, 300, 423, 7, 408, 252, 7, 39, 11, 7, 23, 207, 7, 11, 359] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_23539_23587 : Covers 23539 23587 :=
  block (lo := 23539) [7, 47, 395, 7, 336, 15, 7, 192, 11, 7, 27, 39, 7, 11, 35, 7, 384, 23, 7, 15, 252, 7, 72, 11, 7, 36, 15, 7, 11, 660, 7, 35, 372, 7, 36, 12, 7, 123, 11, 7, 15, 24, 7, 11, 203, 7, 87, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_23587_23635 : Covers 23587 23635 :=
  block (lo := 23587) [7, 27, 23, 7, 59, 11, 7, 132, 83, 7, 11, 219, 7, 15, 27, 7, 120, 35, 7, 63, 11, 7, 47, 204, 7, 11, 167, 7, 147, 299, 7, 180, 195, 7, 15, 11, 7, 75, 384, 7, 11, 15, 7, 335, 303, 7, 23, 252] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_23635_23683 : Covers 23635 23683 :=
  block (lo := 23635) [7, 83, 11, 7, 720, 27, 7, 11, 36, 7, 39, 144, 7, 300, 15, 7, 192, 11, 7, 12, 23, 7, 11, 48, 7, 159, 75, 7, 15, 39, 7, 23, 11, 7, 60, 15, 7, 11, 227, 7, 144, 132, 7, 47, 27, 7, 24, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_23683_23731 : Covers 23683 23731 :=
  block (lo := 23683) [7, 15, 255, 7, 11, 23, 7, 84, 15, 7, 48, 72, 7, 167, 11, 7, 23, 215, 7, 11, 540, 7, 15, 35, 7, 108, 132, 7, 95, 11, 7, 87, 24, 7, 11, 27, 7, 204, 23, 7, 35, 47, 7, 15, 11, 7, 156, 63] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_23731_23779 : Covers 23731 23779 :=
  block (lo := 23731) [7, 11, 15, 7, 75, 59, 7, 395, 159, 7, 207, 11, 7, 27, 204, 7, 11, 180, 7, 84, 135, 7, 396, 15, 7, 12, 11, 7, 39, 204, 7, 11, 240, 7, 23, 12, 7, 15, 275, 7, 84, 11, 7, 35, 15, 7, 11, 39] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_23779_23827 : Covers 23779 23827 :=
  block (lo := 23779) [7, 399, 72, 7, 27, 72, 7, 227, 11, 7, 15, 588, 7, 11, 47, 7, 480, 15, 7, 23, 36, 7, 363, 11, 7, 192, 95, 7, 11, 35, 7, 15, 192, 7, 195, 60, 7, 39, 11, 7, 96, 23, 7, 11, 59, 7, 35, 264] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_23827_23875 : Covers 23827 23875 :=
  block (lo := 23827) [7, 756, 60, 7, 15, 11, 7, 147, 27, 7, 11, 15, 7, 180, 83, 7, 87, 207, 7, 75, 11, 7, 312, 204, 7, 11, 23, 7, 204, 180, 7, 36, 15, 7, 27, 11, 7, 23, 119, 7, 11, 156, 7, 60, 84, 7, 15, 27] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_23875_23923 : Covers 23875 23923 :=
  block (lo := 23875) [7, 35, 11, 7, 327, 15, 7, 11, 75, 7, 47, 23, 7, 120, 156, 7, 143, 11, 7, 15, 264, 7, 11, 168, 7, 27, 15, 7, 216, 312, 7, 275, 11, 7, 276, 35, 7, 11, 27, 7, 15, 63, 7, 60, 23, 7, 132, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_23923_23971 : Covers 23923 23971 :=
  block (lo := 23923) [7, 119, 219, 7, 11, 120, 7, 23, 47, 7, 303, 156, 7, 15, 11, 7, 27, 24, 7, 11, 15, 7, 167, 95, 7, 423, 39, 7, 192, 11, 7, 47, 348, 7, 11, 120, 7, 347, 35, 7, 23, 15, 7, 192, 11, 7, 240, 383] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_23971_24019 : Covers 23971 24019 :=
  block (lo := 23971) [7, 11, 156, 7, 588, 159, 7, 15, 399, 7, 24, 11, 7, 36, 15, 7, 11, 60, 7, 324, 27, 7, 95, 75, 7, 23, 11, 7, 15, 47, 7, 11, 123, 7, 83, 15, 7, 360, 63, 7, 84, 11, 7, 12, 87, 7, 11, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_24019_24067 : Covers 24019 24067 :=
  block (lo := 24019) [7, 15, 215, 7, 47, 336, 7, 59, 11, 7, 23, 27, 7, 11, 143, 7, 107, 192, 7, 263, 336, 7, 15, 11, 7, 39, 348, 7, 11, 15, 7, 207, 23, 7, 147, 36, 7, 27, 11, 7, 180, 144, 7, 11, 35, 7, 228, 255] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_24067_24115 : Covers 24067 24115 :=
  block (lo := 24067) [7, 75, 15, 7, 63, 11, 7, 179, 359, 7, 11, 360, 7, 35, 84, 7, 15, 23, 7, 135, 11, 7, 480, 15, 7, 11, 276, 7, 23, 72, 7, 360, 315, 7, 39, 11, 7, 15, 75, 7, 11, 27, 7, 204, 15, 7, 59, 35] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_24115_24163 : Covers 24115 24163 :=
  block (lo := 24115) [7, 279, 11, 7, 120, 39, 7, 11, 168, 7, 15, 147, 7, 23, 696, 7, 35, 11, 7, 27, 24, 7, 11, 47, 7, 84, 107, 7, 219, 87, 7, 15, 11, 7, 120, 23, 7, 11, 15, 7, 180, 240, 7, 39, 423, 7, 23, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_24163_24211 : Covers 24163 24211 :=
  block (lo := 24163) [7, 63, 35, 7, 11, 180, 7, 60, 59, 7, 27, 15, 7, 672, 11, 7, 75, 275, 7, 11, 23, 7, 60, 27, 7, 15, 203, 7, 84, 11, 7, 23, 15, 7, 11, 276, 7, 59, 195, 7, 108, 300, 7, 60, 11, 7, 15, 83] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_24211_24259 : Covers 24211 24259 :=
  block (lo := 24211) [7, 11, 159, 7, 39, 15, 7, 828, 119, 7, 387, 11, 7, 420, 27, 7, 11, 95, 7, 15, 300, 7, 35, 39, 7, 120, 11, 7, 360, 144, 7, 11, 300, 7, 84, 143, 7, 48, 23, 7, 15, 11, 7, 359, 279, 7, 11, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_24259_24307 : Covers 24259 24307 :=
  block (lo := 24259) [7, 23, 252, 7, 156, 27, 7, 84, 11, 7, 12, 564, 7, 11, 87, 7, 95, 47, 7, 119, 15, 7, 72, 11, 7, 35, 324, 7, 11, 63, 7, 27, 39, 7, 15, 252, 7, 60, 11, 7, 47, 15, 7, 11, 27, 7, 228, 347] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_24307_24355 : Covers 24307 24355 :=
  block (lo := 24307) [7, 123, 96, 7, 60, 11, 7, 15, 23, 7, 11, 35, 7, 255, 15, 7, 108, 60, 7, 23, 11, 7, 27, 180, 7, 11, 83, 7, 15, 24, 7, 228, 60, 7, 179, 11, 7, 363, 47, 7, 11, 23, 7, 63, 227, 7, 107, 135] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_24355_24403 : Covers 24355 24403 :=
  block (lo := 24355) [7, 15, 11, 7, 23, 167, 7, 11, 15, 7, 108, 144, 7, 27, 35, 7, 159, 11, 7, 59, 180, 7, 11, 168, 7, 168, 23, 7, 240, 15, 7, 35, 11, 7, 372, 48, 7, 11, 108, 7, 195, 119, 7, 15, 276, 7, 75, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_24403_24451 : Covers 24403 24451 :=
  block (lo := 24403) [7, 372, 15, 7, 11, 36, 7, 288, 72, 7, 315, 23, 7, 95, 11, 7, 15, 27, 7, 11, 48, 7, 23, 15, 7, 96, 72, 7, 263, 11, 7, 276, 24, 7, 11, 75, 7, 15, 24, 7, 39, 132, 7, 27, 11, 7, 215, 159] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_24451_24499 : Covers 24451 24499 :=
  block (lo := 24451) [7, 11, 36, 7, 119, 83, 7, 23, 27, 7, 15, 11, 7, 227, 335, 7, 11, 15, 7, 219, 35, 7, 180, 63, 7, 192, 11, 7, 347, 23, 7, 11, 47, 7, 27, 300, 7, 35, 15, 7, 23, 11, 7, 456, 168, 7, 11, 27] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_24499_24547 : Covers 24499 24547 :=
  block (lo := 24499) [7, 39, 432, 7, 15, 36, 7, 47, 11, 7, 396, 15, 7, 11, 23, 7, 84, 60, 7, 168, 39, 7, 12, 11, 7, 15, 363, 7, 11, 48, 7, 143, 15, 7, 279, 396, 7, 63, 11, 7, 35, 24, 7, 11, 383, 7, 15, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_24547_24595 : Covers 24547 24595 :=
  block (lo := 24547) [7, 59, 75, 7, 492, 11, 7, 156, 135, 7, 11, 228, 7, 168, 132, 7, 27, 147, 7, 15, 11, 7, 36, 315, 7, 11, 15, 7, 47, 27, 7, 36, 23, 7, 423, 11, 7, 60, 180, 7, 11, 108, 7, 23, 275, 7, 203, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_24595_24643 : Covers 24595 24643 :=
  block (lo := 24595) [7, 72, 11, 7, 60, 168, 7, 11, 300, 7, 108, 59, 7, 15, 167, 7, 24, 11, 7, 39, 15, 7, 11, 107, 7, 83, 47, 7, 23, 35, 7, 60, 11, 7, 15, 180, 7, 11, 39, 7, 59, 15, 7, 108, 156, 7, 27, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_24643_24691 : Covers 24643 24691 :=
  block (lo := 24643) [7, 47, 23, 7, 11, 36, 7, 15, 95, 7, 108, 27, 7, 23, 11, 7, 299, 63, 7, 11, 215, 7, 108, 72, 7, 207, 336, 7, 15, 11, 7, 123, 35, 7, 11, 15, 7, 27, 372, 7, 228, 72, 7, 195, 11, 7, 23, 39] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_24691_24739 : Covers 24691 24739 :=
  block (lo := 24691) [7, 11, 27, 7, 168, 60, 7, 95, 15, 7, 255, 11, 7, 156, 408, 7, 11, 48, 7, 147, 23, 7, 15, 36, 7, 312, 11, 7, 27, 15, 7, 11, 395, 7, 84, 35, 7, 39, 96, 7, 264, 11, 7, 15, 123, 7, 11, 216] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_24739_24787 : Covers 24739 24787 :=
  block (lo := 24739) [7, 228, 15, 7, 35, 23, 7, 87, 11, 7, 36, 119, 7, 11, 63, 7, 15, 135, 7, 27, 47, 7, 312, 11, 7, 96, 324, 7, 11, 120, 7, 215, 27, 7, 48, 180, 7, 15, 11, 7, 60, 59, 7, 11, 15, 7, 39, 179] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_24787_24835 : Covers 24787 24835 :=
  block (lo := 24787) [7, 23, 87, 7, 359, 11, 7, 35, 203, 7, 11, 120, 7, 387, 144, 7, 227, 15, 7, 132, 11, 7, 59, 23, 7, 11, 420, 7, 63, 204, 7, 15, 12, 7, 23, 11, 7, 263, 15, 7, 11, 35, 7, 107, 60, 7, 108, 72] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_24835_24883 : Covers 24835 24883 :=
  block (lo := 24835) [7, 27, 11, 7, 15, 84, 7, 11, 23, 7, 35, 15, 7, 168, 27, 7, 47, 11, 7, 23, 84, 7, 11, 167, 7, 15, 39, 7, 60, 447, 7, 83, 11, 7, 432, 60, 7, 11, 216, 7, 27, 23, 7, 60, 35, 7, 15, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_24883_24931 : Covers 24883 24931 :=
  block (lo := 24883) [7, 315, 143, 7, 11, 15, 7, 135, 72, 7, 60, 156, 7, 35, 11, 7, 39, 120, 7, 11, 276, 7, 144, 219, 7, 63, 15, 7, 600, 11, 7, 27, 48, 7, 11, 39, 7, 23, 204, 7, 15, 159, 7, 372, 11, 7, 147, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_24931_24979 : Covers 24931 24979 :=
  block (lo := 24931) [7, 11, 95, 7, 348, 107, 7, 180, 63, 7, 167, 11, 7, 15, 180, 7, 11, 83, 7, 279, 15, 7, 23, 59, 7, 39, 11, 7, 96, 180, 7, 11, 288, 7, 15, 27, 7, 780, 96, 7, 132, 11, 7, 399, 23, 7, 11, 36] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_24979_25027 : Covers 24979 25027 :=
  block (lo := 24979) [7, 95, 35, 7, 59, 215, 7, 15, 11, 7, 47, 303, 7, 11, 15, 7, 468, 72, 7, 35, 156, 7, 63, 11, 7, 87, 27, 7, 11, 23, 7, 168, 132, 7, 39, 15, 7, 180, 11, 7, 23, 327, 7, 11, 48, 7, 60, 60] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_25027_25075 : Covers 25027 25075 :=
  block (lo := 25027) [7, 15, 227, 7, 27, 11, 7, 36, 15, 7, 11, 156, 7, 123, 23, 7, 36, 27, 7, 480, 11, 7, 15, 48, 7, 11, 179, 7, 120, 15, 7, 47, 192, 7, 72, 11, 7, 36, 108, 7, 11, 363, 7, 15, 83, 7, 36, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_25075_25123 : Covers 25075 25123 :=
  block (lo := 25075) [7, 60, 11, 7, 12, 207, 7, 11, 27, 7, 23, 263, 7, 48, 39, 7, 15, 11, 7, 63, 107, 7, 11, 15, 7, 35, 123, 7, 60, 47, 7, 299, 11, 7, 27, 588, 7, 11, 300, 7, 108, 383, 7, 23, 15, 7, 95, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_25123_25171 : Covers 25123 25171 :=
  block (lo := 25123) [7, 219, 63, 7, 11, 59, 7, 108, 264, 7, 15, 35, 7, 240, 11, 7, 275, 15, 7, 11, 480, 7, 60, 39, 7, 27, 359, 7, 23, 11, 7, 15, 48, 7, 11, 135, 7, 60, 15, 7, 119, 660, 7, 204, 11, 7, 143, 240] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_25171_25219 : Covers 25171 25219 :=
  block (lo := 25171) [7, 11, 23, 7, 15, 87, 7, 75, 96, 7, 204, 11, 7, 23, 35, 7, 11, 36, 7, 167, 672, 7, 228, 83, 7, 15, 11, 7, 203, 27, 7, 11, 15, 7, 48, 23, 7, 288, 255, 7, 12, 11, 7, 423, 59, 7, 11, 63] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_25219_25267 : Covers 25219 25267 :=
  block (lo := 25219) [7, 108, 147, 7, 123, 15, 7, 27, 11, 7, 36, 240, 7, 11, 219, 7, 83, 35, 7, 15, 23, 7, 39, 11, 7, 59, 15, 7, 11, 276, 7, 23, 240, 7, 35, 107, 7, 180, 11, 7, 15, 39, 7, 11, 300, 7, 27, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_25267_25315 : Covers 25267 25315 :=
  block (lo := 25267) [7, 195, 156, 7, 252, 11, 7, 216, 24, 7, 11, 27, 7, 15, 119, 7, 23, 123, 7, 207, 11, 7, 75, 84, 7, 11, 456, 7, 300, 12, 7, 39, 12, 7, 15, 11, 7, 27, 23, 7, 11, 15, 7, 447, 47, 7, 168, 395] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_25315_25363 : Covers 25315 25363 :=
  block (lo := 25315) [7, 23, 11, 7, 159, 179, 7, 11, 96, 7, 420, 75, 7, 359, 15, 7, 59, 11, 7, 47, 144, 7, 11, 23, 7, 119, 180, 7, 15, 347, 7, 327, 11, 7, 23, 15, 7, 11, 120, 7, 35, 27, 7, 83, 135, 7, 264, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_25363_25411 : Covers 25363 25411 :=
  block (lo := 25363) [7, 15, 195, 7, 11, 227, 7, 228, 15, 7, 63, 39, 7, 204, 11, 7, 387, 47, 7, 11, 120, 7, 15, 180, 7, 456, 35, 7, 87, 11, 7, 276, 27, 7, 11, 159, 7, 75, 203, 7, 47, 23, 7, 15, 11, 7, 179, 228] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_25411_25459 : Covers 25411 25459 :=
  block (lo := 25411) [7, 11, 15, 7, 23, 252, 7, 59, 132, 7, 27, 11, 7, 516, 423, 7, 11, 36, 7, 363, 39, 7, 480, 15, 7, 720, 11, 7, 167, 35, 7, 11, 303, 7, 300, 72, 7, 15, 47, 7, 219, 11, 7, 36, 15, 7, 11, 119] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_25459_25507 : Covers 25459 25507 :=
  block (lo := 25459) [7, 27, 660, 7, 255, 72, 7, 63, 11, 7, 15, 23, 7, 11, 27, 7, 84, 15, 7, 168, 263, 7, 23, 11, 7, 120, 264, 7, 11, 39, 7, 15, 35, 7, 135, 132, 7, 84, 11, 7, 27, 144, 7, 11, 23, 7, 59, 279] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_25507_25555 : Covers 25507 25555 :=
  block (lo := 25507) [7, 35, 327, 7, 15, 11, 7, 23, 60, 7, 11, 15, 7, 87, 372, 7, 156, 143, 7, 39, 11, 7, 336, 60, 7, 11, 447, 7, 24, 23, 7, 27, 15, 7, 47, 11, 7, 95, 39, 7, 11, 75, 7, 275, 27, 7, 15, 216] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_25555_25603 : Covers 25555 25603 :=
  block (lo := 25555) [7, 159, 11, 7, 35, 15, 7, 11, 59, 7, 480, 144, 7, 180, 23, 7, 399, 11, 7, 15, 180, 7, 11, 48, 7, 23, 15, 7, 39, 36, 7, 147, 11, 7, 123, 27, 7, 11, 35, 7, 15, 84, 7, 408, 276, 7, 132, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_25603_25651 : Covers 25603 25651 :=
  block (lo := 25603) [7, 83, 167, 7, 11, 48, 7, 35, 363, 7, 23, 60, 7, 15, 11, 7, 696, 24, 7, 11, 15, 7, 107, 215, 7, 120, 27, 7, 132, 11, 7, 335, 23, 7, 11, 95, 7, 39, 84, 7, 48, 15, 7, 23, 11, 7, 87, 59] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_25651_25699 : Covers 25651 25699 :=
  block (lo := 25651) [7, 11, 156, 7, 27, 47, 7, 15, 39, 7, 35, 11, 7, 132, 15, 7, 11, 23, 7, 204, 300, 7, 216, 132, 7, 179, 11, 7, 15, 504, 7, 11, 63, 7, 95, 15, 7, 167, 383, 7, 252, 11, 7, 27, 35, 7, 11, 207] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_25699_25747 : Covers 25699 25747 :=
  block (lo := 25699) [7, 15, 23, 7, 120, 203, 7, 420, 11, 7, 12, 228, 7, 11, 396, 7, 24, 39, 7, 108, 156, 7, 15, 11, 7, 36, 47, 7, 11, 15, 7, 24, 107, 7, 27, 23, 7, 24, 11, 7, 60, 120, 7, 11, 288, 7, 23, 27] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_25747_25795 : Covers 25747 25795 :=
  block (lo := 25747) [7, 47, 15, 7, 84, 11, 7, 39, 168, 7, 11, 156, 7, 84, 135, 7, 15, 455, 7, 59, 11, 7, 36, 15, 7, 11, 39, 7, 144, 63, 7, 23, 95, 7, 24, 11, 7, 15, 27, 7, 11, 468, 7, 60, 15, 7, 159, 47] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_25795_25843 : Covers 25795 25843 :=
  block (lo := 25795) [7, 144, 11, 7, 36, 23, 7, 11, 180, 7, 15, 192, 7, 143, 83, 7, 23, 11, 7, 35, 288, 7, 11, 60, 7, 227, 87, 7, 96, 27, 7, 15, 11, 7, 120, 39, 7, 11, 15, 7, 327, 192, 7, 63, 336, 7, 180, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_25843_25891 : Covers 25843 25891 :=
  block (lo := 25843) [7, 23, 348, 7, 11, 35, 7, 27, 299, 7, 59, 15, 7, 132, 11, 7, 72, 84, 7, 11, 27, 7, 35, 23, 7, 15, 63, 7, 119, 11, 7, 300, 15, 7, 11, 147, 7, 383, 75, 7, 108, 96, 7, 47, 11, 7, 15, 107] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_25891_25939 : Covers 25891 25939 :=
  block (lo := 25891) [7, 11, 300, 7, 135, 15, 7, 276, 23, 7, 240, 11, 7, 207, 395, 7, 11, 96, 7, 15, 59, 7, 60, 216, 7, 35, 11, 7, 72, 95, 7, 11, 279, 7, 39, 132, 7, 27, 180, 7, 15, 11, 7, 420, 84, 7, 11, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_25939_25987 : Covers 25939 25987 :=
  block (lo := 25939) [7, 59, 27, 7, 23, 39, 7, 180, 11, 7, 60, 35, 7, 11, 276, 7, 47, 84, 7, 387, 15, 7, 275, 11, 7, 60, 23, 7, 11, 335, 7, 144, 255, 7, 15, 180, 7, 23, 11, 7, 447, 15, 7, 11, 315, 7, 144, 120] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_25987_26035 : Covers 25987 26035 :=
  block (lo := 25987) [7, 456, 119, 7, 455, 11, 7, 15, 84, 7, 11, 23, 7, 299, 15, 7, 263, 36, 7, 27, 11, 7, 23, 300, 7, 11, 36, 7, 15, 123, 7, 35, 27, 7, 143, 11, 7, 47, 60, 7, 11, 288, 7, 159, 23, 7, 348, 96] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_26035_26083 : Covers 26035 26083 :=
  block (lo := 26035) [7, 15, 11, 7, 39, 24, 7, 11, 15, 7, 27, 227, 7, 119, 107, 7, 264, 11, 7, 215, 63, 7, 11, 27, 7, 648, 95, 7, 300, 15, 7, 75, 11, 7, 35, 47, 7, 11, 156, 7, 23, 144, 7, 15, 87, 7, 192, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_26083_26131 : Covers 26083 26131 :=
  block (lo := 26083) [7, 27, 15, 7, 11, 408, 7, 708, 312, 7, 47, 12, 7, 39, 11, 7, 15, 24, 7, 11, 35, 7, 219, 15, 7, 23, 159, 7, 120, 11, 7, 59, 39, 7, 11, 168, 7, 15, 179, 7, 27, 96, 7, 912, 11, 7, 156, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_26131_26179 : Covers 26131 26179 :=
  block (lo := 26131) [7, 11, 240, 7, 335, 27, 7, 123, 47, 7, 15, 11, 7, 696, 108, 7, 11, 15, 7, 360, 387, 7, 39, 35, 7, 24, 11, 7, 227, 144, 7, 11, 23, 7, 87, 119, 7, 399, 15, 7, 35, 11, 7, 23, 27, 7, 11, 83] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_26179_26227 : Covers 26179 26227 :=
  block (lo := 26179) [7, 468, 372, 7, 15, 360, 7, 167, 11, 7, 156, 15, 7, 11, 240, 7, 264, 23, 7, 303, 123, 7, 27, 11, 7, 15, 35, 7, 11, 47, 7, 39, 15, 7, 207, 27, 7, 144, 11, 7, 83, 459, 7, 11, 359, 7, 15, 132] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_26227_26275 : Covers 26227 26275 :=
  block (lo := 26227) [7, 156, 23, 7, 47, 11, 7, 143, 275, 7, 11, 195, 7, 23, 63, 7, 147, 240, 7, 15, 11, 7, 95, 264, 7, 11, 15, 7, 444, 35, 7, 588, 59, 7, 107, 11, 7, 276, 263, 7, 11, 215, 7, 24, 180, 7, 23, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_26275_26323 : Covers 26275 26323 :=
  block (lo := 26275) [7, 24, 11, 7, 27, 384, 7, 11, 660, 7, 60, 39, 7, 15, 36, 7, 924, 11, 7, 87, 15, 7, 11, 299, 7, 47, 83, 7, 63, 240, 7, 23, 11, 7, 15, 203, 7, 11, 480, 7, 120, 15, 7, 27, 60, 7, 123, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_26323_26371 : Covers 26323 26371 :=
  block (lo := 26323) [7, 35, 75, 7, 11, 23, 7, 15, 27, 7, 276, 63, 7, 240, 11, 7, 23, 279, 7, 11, 39, 7, 120, 47, 7, 336, 303, 7, 15, 11, 7, 36, 144, 7, 11, 15, 7, 24, 23, 7, 36, 135, 7, 12, 11, 7, 47, 27] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_26371_26419 : Covers 26371 26419 :=
  block (lo := 26371) [7, 11, 360, 7, 35, 143, 7, 48, 15, 7, 39, 11, 7, 72, 227, 7, 11, 179, 7, 95, 72, 7, 15, 23, 7, 27, 11, 7, 75, 15, 7, 11, 1116, 7, 23, 204, 7, 96, 27, 7, 203, 11, 7, 15, 47, 7, 11, 516] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_26419_26467 : Covers 26419 26467 :=
  block (lo := 26419) [7, 107, 15, 7, 87, 83, 7, 35, 11, 7, 276, 48, 7, 11, 59, 7, 15, 75, 7, 23, 132, 7, 252, 11, 7, 336, 455, 7, 11, 27, 7, 84, 192, 7, 383, 315, 7, 15, 11, 7, 36, 23, 7, 11, 15, 7, 83, 87] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_26467_26515 : Covers 26467 26515 :=
  block (lo := 26467) [7, 36, 335, 7, 23, 11, 7, 27, 144, 7, 11, 348, 7, 423, 12, 7, 300, 15, 7, 72, 11, 7, 63, 744, 7, 11, 23, 7, 39, 395, 7, 15, 36, 7, 372, 11, 7, 23, 15, 7, 11, 36, 7, 75, 35, 7, 27, 39] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_26515_26563 : Covers 26515 26563 :=
  block (lo := 26515) [7, 363, 11, 7, 15, 59, 7, 11, 96, 7, 168, 15, 7, 35, 195, 7, 95, 11, 7, 132, 147, 7, 11, 60, 7, 15, 219, 7, 36, 252, 7, 384, 11, 7, 59, 24, 7, 11, 47, 7, 347, 24, 7, 48, 23, 7, 15, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_26563_26611 : Covers 26563 26611 :=
  block (lo := 26563) [7, 156, 27, 7, 11, 15, 7, 23, 39, 7, 60, 72, 7, 47, 11, 7, 35, 144, 7, 11, 159, 7, 84, 24, 7, 83, 15, 7, 27, 11, 7, 120, 87, 7, 11, 48, 7, 108, 167, 7, 15, 27, 7, 255, 11, 7, 39, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_26611_26659 : Covers 26611 26659 :=
  block (lo := 26611) [7, 11, 35, 7, 60, 72, 7, 279, 276, 7, 75, 11, 7, 15, 23, 7, 11, 39, 7, 27, 15, 7, 300, 72, 7, 23, 11, 7, 420, 84, 7, 11, 27, 7, 15, 275, 7, 447, 60, 7, 303, 11, 7, 216, 179, 7, 11, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_26659_26707 : Covers 26659 26707 :=
  block (lo := 26659) [7, 143, 84, 7, 96, 35, 7, 15, 11, 7, 23, 83, 7, 11, 15, 7, 63, 240, 7, 459, 120, 7, 35, 11, 7, 167, 39, 7, 11, 108, 7, 624, 23, 7, 395, 15, 7, 215, 11, 7, 135, 48, 7, 11, 108, 7, 264, 63] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_26707_26755 : Covers 26707 26755 :=
  block (lo := 26707) [7, 15, 120, 7, 83, 11, 7, 47, 15, 7, 11, 36, 7, 60, 27, 7, 39, 23, 7, 144, 11, 7, 15, 387, 7, 11, 255, 7, 23, 15, 7, 107, 120, 7, 159, 11, 7, 179, 299, 7, 11, 123, 7, 15, 204, 7, 360, 147] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_26755_26803 : Covers 26755 26803 :=
  block (lo := 26755) [7, 119, 11, 7, 219, 27, 7, 11, 48, 7, 399, 35, 7, 23, 75, 7, 15, 11, 7, 480, 48, 7, 11, 15, 7, 39, 59, 7, 35, 132, 7, 27, 11, 7, 263, 23, 7, 11, 83, 7, 84, 312, 7, 288, 15, 7, 23, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_26803_26851 : Covers 26803 26851 :=
  block (lo := 26803) [7, 840, 84, 7, 11, 48, 7, 59, 12, 7, 15, 12, 7, 84, 11, 7, 372, 15, 7, 11, 23, 7, 27, 60, 7, 48, 47, 7, 207, 11, 7, 15, 383, 7, 11, 27, 7, 48, 15, 7, 75, 107, 7, 504, 11, 7, 780, 167] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_26851_26899 : Covers 26851 26899 :=
  block (lo := 26851) [7, 11, 87, 7, 15, 23, 7, 36, 192, 7, 63, 11, 7, 27, 204, 7, 11, 35, 7, 123, 447, 7, 143, 119, 7, 15, 11, 7, 120, 75, 7, 11, 15, 7, 35, 492, 7, 120, 23, 7, 372, 11, 7, 39, 744, 7, 11, 47] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_26899_26947 : Covers 26899 26947 :=
  block (lo := 26899) [7, 23, 347, 7, 27, 15, 7, 264, 11, 7, 120, 215, 7, 11, 39, 7, 564, 27, 7, 15, 35, 7, 47, 11, 7, 36, 15, 7, 11, 456, 7, 84, 123, 7, 23, 207, 7, 35, 11, 7, 15, 504, 7, 11, 336, 7, 60, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_26947_26995 : Covers 26947 26995 :=
  block (lo := 26947) [7, 240, 492, 7, 39, 11, 7, 63, 23, 7, 11, 36, 7, 15, 132, 7, 228, 399, 7, 23, 11, 7, 156, 35, 7, 11, 147, 7, 24, 327, 7, 159, 72, 7, 15, 11, 7, 59, 63, 7, 11, 15, 7, 47, 75, 7, 96, 27] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_26995_27043 : Covers 26995 27043 :=
  block (lo := 26995) [7, 132, 11, 7, 23, 84, 7, 11, 107, 7, 120, 444, 7, 39, 15, 7, 179, 11, 7, 195, 143, 7, 11, 156, 7, 27, 23, 7, 15, 852, 7, 383, 11, 7, 132, 15, 7, 11, 27, 7, 279, 47, 7, 35, 83, 7, 144, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_27043_27091 : Covers 27043 27091 :=
  block (lo := 27043) [7, 15, 468, 7, 11, 95, 7, 324, 15, 7, 123, 23, 7, 107, 11, 7, 27, 240, 7, 11, 227, 7, 15, 84, 7, 87, 180, 7, 59, 11, 7, 347, 60, 7, 11, 63, 7, 83, 24, 7, 216, 39, 7, 15, 11, 7, 35, 60] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_27091_27139 : Covers 27091 27139 :=
  block (lo := 27091) [7, 11, 15, 7, 95, 60, 7, 23, 167, 7, 135, 11, 7, 303, 47, 7, 11, 168, 7, 119, 27, 7, 423, 15, 7, 387, 11, 7, 147, 23, 7, 11, 35, 7, 168, 455, 7, 15, 59, 7, 23, 11, 7, 372, 15, 7, 11, 228] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_27139_27187 : Covers 27139 27187 :=
  block (lo := 27139) [7, 35, 39, 7, 36, 467, 7, 600, 11, 7, 15, 27, 7, 11, 23, 7, 420, 15, 7, 59, 360, 7, 72, 11, 7, 23, 828, 7, 11, 135, 7, 15, 63, 7, 360, 35, 7, 27, 11, 7, 39, 84, 7, 11, 408, 7, 48, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_27187_27235 : Covers 27187 27235 :=
  block (lo := 27187) [7, 108, 27, 7, 15, 11, 7, 275, 219, 7, 11, 15, 7, 108, 72, 7, 83, 492, 7, 804, 11, 7, 96, 204, 7, 11, 75, 7, 27, 59, 7, 36, 15, 7, 132, 11, 7, 12, 35, 7, 11, 27, 7, 23, 215, 7, 15, 276] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_27235_27283 : Covers 27235 27283 :=
  block (lo := 27235) [7, 39, 11, 7, 315, 15, 7, 11, 47, 7, 59, 720, 7, 96, 180, 7, 132, 11, 7, 15, 39, 7, 11, 48, 7, 144, 15, 7, 23, 63, 7, 47, 11, 7, 36, 48, 7, 11, 456, 7, 15, 35, 7, 179, 396, 7, 120, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_27283_27331 : Covers 27283 27331 :=
  block (lo := 27283) [7, 395, 23, 7, 11, 36, 7, 84, 84, 7, 27, 159, 7, 15, 11, 7, 143, 84, 7, 11, 15, 7, 195, 27, 7, 240, 387, 7, 84, 11, 7, 12, 228, 7, 11, 23, 7, 203, 107, 7, 300, 15, 7, 63, 11, 7, 23, 95] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_27331_27379 : Covers 27331 27379 :=
  block (lo := 27331) [7, 11, 168, 7, 47, 180, 7, 15, 12, 7, 299, 11, 7, 35, 15, 7, 11, 167, 7, 39, 23, 7, 455, 216, 7, 132, 11, 7, 15, 180, 7, 11, 96, 7, 459, 15, 7, 255, 39, 7, 27, 11, 7, 107, 84, 7, 11, 35] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_27379_27427 : Covers 27379 27427 :=
  block (lo := 27379) [7, 15, 47, 7, 456, 23, 7, 252, 11, 7, 12, 59, 7, 11, 120, 7, 23, 315, 7, 75, 240, 7, 15, 11, 7, 47, 119, 7, 11, 15, 7, 27, 147, 7, 219, 156, 7, 120, 11, 7, 59, 347, 7, 11, 27, 7, 408, 39] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_27427_27475 : Covers 27427 27475 :=
  block (lo := 27427) [7, 23, 15, 7, 167, 11, 7, 36, 75, 7, 11, 156, 7, 468, 143, 7, 15, 263, 7, 35, 11, 7, 27, 15, 7, 11, 156, 7, 87, 179, 7, 288, 240, 7, 23, 11, 7, 15, 327, 7, 11, 275, 7, 324, 15, 7, 47, 240] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_27475_27523 : Covers 27475 27523 :=
  block (lo := 27475) [7, 359, 11, 7, 180, 35, 7, 11, 23, 7, 15, 372, 7, 27, 60, 7, 132, 11, 7, 23, 255, 7, 11, 87, 7, 84, 27, 7, 135, 60, 7, 15, 11, 7, 75, 144, 7, 11, 15, 7, 227, 23, 7, 95, 47, 7, 39, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_27523_27571 : Covers 27523 27571 :=
  block (lo := 27523) [7, 132, 144, 7, 11, 456, 7, 120, 35, 7, 107, 15, 7, 24, 11, 7, 456, 27, 7, 11, 63, 7, 179, 75, 7, 15, 23, 7, 324, 11, 7, 60, 15, 7, 11, 288, 7, 23, 399, 7, 48, 59, 7, 27, 11, 7, 15, 135] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_27571_27619 : Covers 27571 27619 :=
  block (lo := 27571) [7, 11, 348, 7, 263, 15, 7, 39, 27, 7, 180, 11, 7, 87, 384, 7, 11, 47, 7, 15, 279, 7, 23, 459, 7, 195, 11, 7, 35, 984, 7, 11, 300, 7, 27, 12, 7, 108, 12, 7, 15, 11, 7, 312, 23, 7, 11, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_27619_27667 : Covers 27619 27667 :=
  block (lo := 27619) [7, 75, 72, 7, 203, 540, 7, 23, 11, 7, 300, 147, 7, 11, 35, 7, 39, 63, 7, 335, 15, 7, 119, 11, 7, 27, 84, 7, 11, 23, 7, 35, 59, 7, 15, 39, 7, 372, 11, 7, 23, 15, 7, 11, 123, 7, 204, 84] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_27667_27715 : Covers 27667 27715 :=
  block (lo := 27667) [7, 420, 96, 7, 12, 11, 7, 15, 204, 7, 11, 395, 7, 47, 15, 7, 27, 35, 7, 60, 11, 7, 159, 180, 7, 11, 195, 7, 15, 27, 7, 63, 840, 7, 35, 11, 7, 135, 60, 7, 11, 303, 7, 315, 39, 7, 87, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_27715_27763 : Covers 27715 27763 :=
  block (lo := 27715) [7, 15, 11, 7, 360, 60, 7, 11, 15, 7, 23, 47, 7, 228, 63, 7, 75, 11, 7, 252, 27, 7, 11, 59, 7, 219, 227, 7, 228, 15, 7, 423, 11, 7, 39, 120, 7, 11, 95, 7, 348, 87, 7, 15, 119, 7, 27, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_27763_27811 : Covers 27763 27811 :=
  block (lo := 27763) [7, 312, 15, 7, 11, 39, 7, 168, 135, 7, 36, 27, 7, 147, 11, 7, 15, 23, 7, 11, 363, 7, 123, 15, 7, 299, 336, 7, 23, 11, 7, 120, 47, 7, 11, 107, 7, 15, 204, 7, 35, 396, 7, 39, 11, 7, 180, 240] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_27811_27859 : Covers 27811 27859 :=
  block (lo := 27811) [7, 11, 23, 7, 84, 24, 7, 47, 36, 7, 15, 11, 7, 23, 39, 7, 11, 15, 7, 348, 60, 7, 156, 359, 7, 12, 11, 7, 27, 480, 7, 11, 467, 7, 60, 23, 7, 156, 15, 7, 107, 11, 7, 35, 420, 7, 11, 108] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_27859_27907 : Covers 27859 27907 :=
  block (lo := 27859) [7, 48, 207, 7, 15, 47, 7, 72, 11, 7, 279, 15, 7, 11, 215, 7, 395, 255, 7, 27, 23, 7, 132, 11, 7, 15, 87, 7, 11, 35, 7, 23, 15, 7, 240, 95, 7, 60, 11, 7, 12, 83, 7, 11, 396, 7, 15, 192] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_27907_27955 : Covers 27907 27955 :=
  block (lo := 27907) [7, 288, 12, 7, 60, 11, 7, 12, 63, 7, 11, 396, 7, 39, 264, 7, 23, 12, 7, 15, 11, 7, 167, 27, 7, 11, 15, 7, 84, 119, 7, 143, 35, 7, 59, 11, 7, 192, 23, 7, 11, 180, 7, 168, 192, 7, 75, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_27955_28003 : Covers 27955 28003 :=
  block (lo := 27955) [7, 23, 11, 7, 399, 204, 7, 11, 216, 7, 60, 12, 7, 15, 27, 7, 87, 11, 7, 120, 15, 7, 11, 23, 7, 215, 383, 7, 36, 195, 7, 447, 11, 7, 15, 35, 7, 11, 168, 7, 27, 15, 7, 96, 59, 7, 72, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_28003_28051 : Covers 28003 28051 :=
  block (lo := 28003) [7, 12, 159, 7, 11, 27, 7, 15, 23, 7, 359, 87, 7, 275, 11, 7, 72, 108, 7, 11, 83, 7, 47, 132, 7, 59, 123, 7, 15, 11, 7, 27, 95, 7, 11, 15, 7, 84, 35, 7, 156, 23, 7, 12, 11, 7, 12, 768] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_28051_28099 : Covers 28051 28099 :=
  block (lo := 28051) [7, 11, 39, 7, 23, 432, 7, 35, 15, 7, 84, 11, 7, 75, 288, 7, 11, 147, 7, 63, 47, 7, 15, 36, 7, 467, 11, 7, 179, 15, 7, 11, 36, 7, 168, 27, 7, 23, 252, 7, 39, 11, 7, 15, 167, 7, 11, 96] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_28099_28147 : Covers 28099 28147 :=
  block (lo := 28099) [7, 87, 15, 7, 168, 60, 7, 135, 11, 7, 35, 23, 7, 11, 119, 7, 15, 107, 7, 228, 60, 7, 23, 11, 7, 156, 27, 7, 11, 203, 7, 255, 132, 7, 60, 60, 7, 15, 11, 7, 335, 47, 7, 11, 15, 7, 363, 83] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_28147_28195 : Covers 28147 28195 :=
  block (lo := 28147) [7, 39, 60, 7, 27, 11, 7, 23, 144, 7, 11, 399, 7, 35, 303, 7, 47, 15, 7, 252, 11, 7, 107, 207, 7, 11, 59, 7, 75, 23, 7, 15, 96, 7, 315, 11, 7, 540, 15, 7, 11, 228, 7, 27, 144, 7, 227, 35] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_28195_28243 : Covers 28195 28243 :=
  block (lo := 28195) [7, 312, 11, 7, 15, 204, 7, 11, 27, 7, 39, 15, 7, 48, 23, 7, 35, 11, 7, 147, 264, 7, 11, 336, 7, 15, 12, 7, 95, 39, 7, 120, 11, 7, 27, 263, 7, 11, 168, 7, 299, 72, 7, 480, 12, 7, 15, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_28243_28291 : Covers 28243 28291 :=
  block (lo := 28243) [7, 72, 35, 7, 11, 15, 7, 24, 60, 7, 23, 72, 7, 63, 11, 7, 252, 59, 7, 11, 48, 7, 324, 60, 7, 27, 15, 7, 24, 11, 7, 387, 23, 7, 11, 47, 7, 327, 27, 7, 15, 132, 7, 23, 11, 7, 59, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_28291_28339 : Covers 28291 28339 :=
  block (lo := 28291) [7, 11, 143, 7, 768, 35, 7, 108, 132, 7, 47, 11, 7, 15, 84, 7, 11, 23, 7, 83, 15, 7, 35, 60, 7, 180, 11, 7, 23, 27, 7, 11, 75, 7, 15, 363, 7, 107, 60, 7, 132, 11, 7, 123, 144, 7, 11, 39] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_28339_28387 : Covers 28339 28387 :=
  block (lo := 28339) [7, 180, 23, 7, 420, 167, 7, 15, 11, 7, 63, 264, 7, 11, 15, 7, 48, 84, 7, 87, 27, 7, 263, 11, 7, 35, 60, 7, 11, 336, 7, 47, 359, 7, 228, 15, 7, 39, 11, 7, 423, 63, 7, 11, 108, 7, 23, 72] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_28387_28435 : Covers 28387 28435 :=
  block (lo := 28387) [7, 15, 12, 7, 72, 11, 7, 219, 15, 7, 11, 27, 7, 159, 87, 7, 120, 72, 7, 132, 11, 7, 15, 84, 7, 11, 96, 7, 35, 15, 7, 23, 227, 7, 60, 11, 7, 27, 279, 7, 11, 156, 7, 15, 203, 7, 39, 59] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_28435_28483 : Covers 28435 28483 :=
  block (lo := 28435) [7, 60, 11, 7, 47, 23, 7, 11, 327, 7, 360, 72, 7, 300, 35, 7, 15, 11, 7, 36, 180, 7, 11, 15, 7, 24, 192, 7, 27, 36, 7, 35, 11, 7, 195, 168, 7, 11, 23, 7, 60, 27, 7, 540, 15, 7, 12, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_28483_28531 : Covers 28483 28531 :=
  block (lo := 28483) [7, 23, 47, 7, 11, 455, 7, 39, 252, 7, 15, 96, 7, 72, 11, 7, 156, 15, 7, 11, 219, 7, 95, 23, 7, 47, 39, 7, 255, 11, 7, 15, 27, 7, 11, 96, 7, 84, 15, 7, 96, 179, 7, 119, 11, 7, 216, 87] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_28531_28579 : Covers 28531 28579 :=
  block (lo := 28531) [7, 11, 299, 7, 15, 180, 7, 36, 23, 7, 27, 11, 7, 96, 75, 7, 11, 660, 7, 23, 35, 7, 60, 27, 7, 15, 11, 7, 60, 479, 7, 11, 15, 7, 24, 39, 7, 35, 312, 7, 24, 11, 7, 60, 135, 7, 11, 123] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_28579_28627 : Covers 28579 28627 :=
  block (lo := 28579) [7, 27, 180, 7, 23, 15, 7, 84, 11, 7, 60, 423, 7, 11, 27, 7, 84, 420, 7, 15, 95, 7, 24, 11, 7, 39, 15, 7, 11, 59, 7, 144, 60, 7, 179, 303, 7, 23, 11, 7, 15, 204, 7, 11, 39, 7, 60, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_28627_28675 : Covers 28627 28675 :=
  block (lo := 28627) [7, 63, 36, 7, 347, 11, 7, 96, 348, 7, 11, 23, 7, 15, 24, 7, 36, 119, 7, 47, 11, 7, 23, 60, 7, 11, 35, 7, 447, 75, 7, 27, 63, 7, 15, 11, 7, 156, 60, 7, 11, 15, 7, 35, 23, 7, 156, 156] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_28675_28723 : Covers 28675 28723 :=
  block (lo := 28675) [7, 167, 11, 7, 83, 39, 7, 11, 36, 7, 207, 180, 7, 363, 15, 7, 192, 11, 7, 120, 59, 7, 11, 48, 7, 123, 275, 7, 15, 23, 7, 324, 11, 7, 135, 15, 7, 11, 60, 7, 23, 159, 7, 39, 143, 7, 35, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_28723_28771 : Covers 28723 28771 :=
  block (lo := 28723) [7, 15, 147, 7, 11, 60, 7, 75, 15, 7, 276, 203, 7, 27, 11, 7, 459, 95, 7, 11, 60, 7, 15, 192, 7, 23, 27, 7, 312, 11, 7, 263, 35, 7, 11, 227, 7, 195, 47, 7, 276, 72, 7, 15, 11, 7, 327, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_28771_28819 : Covers 28771 28819 :=
  block (lo := 28771) [7, 11, 15, 7, 27, 135, 7, 288, 132, 7, 23, 11, 7, 47, 84, 7, 11, 27, 7, 143, 179, 7, 60, 15, 7, 180, 11, 7, 479, 144, 7, 11, 23, 7, 107, 35, 7, 15, 315, 7, 59, 11, 7, 23, 15, 7, 11, 288] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_28819_28867 : Covers 28819 28867 :=
  block (lo := 28819) [7, 228, 119, 7, 35, 156, 7, 480, 11, 7, 15, 47, 7, 11, 888, 7, 203, 15, 7, 275, 696, 7, 75, 11, 7, 96, 63, 7, 11, 60, 7, 15, 39, 7, 27, 60, 7, 120, 11, 7, 132, 395, 7, 11, 60, 7, 348, 27] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_28867_28915 : Covers 28867 28915 :=
  block (lo := 28867) [7, 48, 23, 7, 15, 11, 7, 35, 84, 7, 11, 15, 7, 23, 95, 7, 123, 83, 7, 84, 11, 7, 39, 144, 7, 11, 120, 7, 204, 12, 7, 59, 15, 7, 300, 11, 7, 36, 27, 7, 11, 35, 7, 135, 107, 7, 15, 300] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_28915_28963 : Covers 28915 28963 :=
  block (lo := 28915) [7, 303, 11, 7, 252, 15, 7, 11, 120, 7, 35, 144, 7, 95, 12, 7, 27, 11, 7, 15, 23, 7, 11, 63, 7, 144, 15, 7, 215, 27, 7, 23, 11, 7, 180, 108, 7, 11, 159, 7, 15, 59, 7, 36, 35, 7, 84, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_28963_29011 : Covers 28963 29011 :=
  block (lo := 28963) [7, 107, 39, 7, 11, 23, 7, 27, 84, 7, 48, 335, 7, 15, 11, 7, 23, 299, 7, 11, 15, 7, 59, 144, 7, 60, 75, 7, 47, 11, 7, 207, 264, 7, 11, 119, 7, 63, 23, 7, 39, 15, 7, 132, 11, 7, 27, 35] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_29011_29059 : Covers 29011 29059 :=
  block (lo := 29011) [7, 11, 168, 7, 108, 263, 7, 15, 255, 7, 240, 11, 7, 36, 15, 7, 11, 228, 7, 288, 63, 7, 36, 23, 7, 12, 11, 7, 15, 483, 7, 11, 59, 7, 23, 15, 7, 27, 252, 7, 195, 11, 7, 96, 168, 7, 11, 179] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_29059_29107 : Covers 29059 29107 :=
  block (lo := 29059) [7, 15, 27, 7, 75, 276, 7, 123, 11, 7, 95, 107, 7, 11, 36, 7, 84, 252, 7, 23, 39, 7, 15, 11, 7, 120, 144, 7, 11, 15, 7, 147, 167, 7, 63, 36, 7, 84, 11, 7, 252, 23, 7, 11, 36, 7, 288, 47] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_29107_29155 : Covers 29107 29155 :=
  block (lo := 29107) [7, 48, 15, 7, 23, 11, 7, 36, 84, 7, 11, 180, 7, 279, 12, 7, 15, 63, 7, 27, 11, 7, 35, 15, 7, 11, 23, 7, 120, 39, 7, 203, 27, 7, 335, 11, 7, 15, 143, 7, 11, 195, 7, 347, 15, 7, 399, 156] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_29155_29203 : Covers 29155 29203 :=
  block (lo := 29155) [7, 84, 11, 7, 59, 168, 7, 11, 35, 7, 15, 23, 7, 276, 455, 7, 83, 11, 7, 39, 47, 7, 11, 27, 7, 35, 252, 7, 300, 396, 7, 15, 11, 7, 336, 159, 7, 11, 15, 7, 24, 492, 7, 47, 23, 7, 24, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_29203_29251 : Covers 29203 29251 :=
  block (lo := 29203) [7, 27, 180, 7, 11, 48, 7, 23, 75, 7, 48, 15, 7, 143, 11, 7, 72, 48, 7, 11, 423, 7, 24, 84, 7, 15, 107, 7, 35, 11, 7, 119, 15, 7, 11, 168, 7, 288, 467, 7, 23, 47, 7, 59, 11, 7, 15, 39] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_29251_29299 : Covers 29251 29299 :=
  block (lo := 29251) [7, 11, 83, 7, 60, 15, 7, 327, 279, 7, 87, 11, 7, 215, 23, 7, 11, 120, 7, 15, 132, 7, 255, 12, 7, 23, 11, 7, 63, 315, 7, 11, 396, 7, 75, 264, 7, 39, 12, 7, 15, 11, 7, 83, 27, 7, 11, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_29299_29347 : Covers 29299 29347 :=
  block (lo := 29299) [7, 528, 60, 7, 207, 59, 7, 420, 11, 7, 23, 63, 7, 11, 47, 7, 240, 35, 7, 383, 15, 7, 27, 11, 7, 447, 179, 7, 11, 108, 7, 60, 23, 7, 15, 27, 7, 47, 11, 7, 480, 15, 7, 11, 276, 7, 39, 240] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_29347_29395 : Covers 29347 29395 :=
  block (lo := 29347) [7, 159, 12, 7, 95, 11, 7, 15, 24, 7, 11, 143, 7, 27, 15, 7, 96, 23, 7, 504, 11, 7, 303, 84, 7, 11, 27, 7, 15, 83, 7, 156, 135, 7, 324, 11, 7, 35, 60, 7, 11, 107, 7, 87, 59, 7, 60, 96] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_29395_29443 : Covers 29395 29443 :=
  block (lo := 29395) [7, 15, 11, 7, 27, 255, 7, 11, 15, 7, 47, 207, 7, 23, 263, 7, 119, 11, 7, 179, 120, 7, 11, 35, 7, 59, 39, 7, 167, 15, 7, 459, 11, 7, 143, 23, 7, 11, 75, 7, 35, 227, 7, 15, 195, 7, 23, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_29443_29491 : Covers 29443 29491 :=
  block (lo := 29443) [7, 552, 15, 7, 11, 420, 7, 288, 27, 7, 456, 336, 7, 12, 11, 7, 15, 24, 7, 11, 23, 7, 63, 15, 7, 48, 35, 7, 312, 11, 7, 23, 335, 7, 11, 39, 7, 15, 132, 7, 60, 219, 7, 35, 11, 7, 72, 27] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_29491_29539 : Covers 29491 29539 :=
  block (lo := 29491) [7, 11, 123, 7, 24, 23, 7, 60, 83, 7, 15, 11, 7, 696, 180, 7, 11, 15, 7, 24, 252, 7, 135, 132, 7, 27, 11, 7, 87, 35, 7, 11, 275, 7, 60, 264, 7, 147, 15, 7, 84, 11, 7, 156, 39, 7, 11, 48] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_29539_29587 : Covers 29539 29587 :=
  block (lo := 29539) [7, 23, 60, 7, 15, 75, 7, 84, 11, 7, 227, 15, 7, 11, 396, 7, 27, 60, 7, 63, 12, 7, 60, 11, 7, 15, 59, 7, 11, 27, 7, 144, 15, 7, 23, 72, 7, 299, 11, 7, 36, 135, 7, 11, 756, 7, 15, 95] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_29587_29635 : Covers 29587 29635 :=
  block (lo := 29587) [7, 35, 47, 7, 120, 11, 7, 27, 23, 7, 11, 168, 7, 107, 147, 7, 48, 180, 7, 15, 11, 7, 156, 24, 7, 11, 15, 7, 123, 24, 7, 75, 552, 7, 120, 11, 7, 359, 387, 7, 11, 23, 7, 39, 300, 7, 27, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_29635_29683 : Covers 29635 29683 :=
  block (lo := 29635) [7, 132, 11, 7, 23, 84, 7, 11, 203, 7, 423, 27, 7, 15, 39, 7, 63, 11, 7, 255, 15, 7, 11, 47, 7, 275, 23, 7, 83, 159, 7, 420, 11, 7, 15, 120, 7, 11, 35, 7, 288, 15, 7, 348, 192, 7, 47, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_29683_29731 : Covers 29683 29731 :=
  block (lo := 29683) [7, 36, 27, 7, 11, 36, 7, 15, 87, 7, 36, 23, 7, 120, 11, 7, 12, 383, 7, 11, 288, 7, 23, 39, 7, 48, 156, 7, 15, 11, 7, 135, 207, 7, 11, 15, 7, 48, 204, 7, 60, 27, 7, 12, 11, 7, 75, 195] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_29731_29779 : Covers 29731 29779 :=
  block (lo := 29731) [7, 11, 48, 7, 228, 132, 7, 23, 15, 7, 35, 11, 7, 39, 83, 7, 11, 156, 7, 27, 315, 7, 15, 132, 7, 120, 11, 7, 107, 15, 7, 11, 27, 7, 119, 75, 7, 59, 132, 7, 23, 11, 7, 15, 35, 7, 11, 180] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_29779_29827 : Covers 29779 29827 :=
  block (lo := 29779) [7, 228, 15, 7, 348, 143, 7, 83, 11, 7, 27, 84, 7, 11, 23, 7, 15, 47, 7, 123, 215, 7, 39, 11, 7, 23, 144, 7, 11, 120, 7, 108, 219, 7, 228, 420, 7, 15, 11, 7, 47, 39, 7, 11, 15, 7, 180, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_29827_29875 : Covers 29827 29875 :=
  block (lo := 29827) [7, 27, 240, 7, 192, 11, 7, 216, 228, 7, 11, 167, 7, 75, 27, 7, 35, 15, 7, 132, 11, 7, 72, 455, 7, 11, 96, 7, 59, 423, 7, 15, 23, 7, 60, 11, 7, 60, 15, 7, 11, 63, 7, 23, 72, 7, 48, 299] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_29875_29923 : Covers 29875 29923 :=
  block (lo := 29875) [7, 60, 11, 7, 15, 27, 7, 11, 119, 7, 48, 15, 7, 47, 72, 7, 383, 11, 7, 35, 324, 7, 11, 180, 7, 15, 159, 7, 23, 300, 7, 27, 11, 7, 83, 327, 7, 11, 59, 7, 39, 252, 7, 107, 27, 7, 15, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_29923_29971 : Covers 29923 29971 :=
  block (lo := 29923) [7, 195, 23, 7, 11, 15, 7, 63, 504, 7, 263, 39, 7, 23, 11, 7, 216, 467, 7, 11, 108, 7, 27, 203, 7, 179, 15, 7, 75, 11, 7, 279, 363, 7, 11, 23, 7, 300, 63, 7, 15, 132, 7, 147, 11, 7, 23, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_29971_30019 : Covers 29971 30019 :=
  block (lo := 29971) [7, 11, 303, 7, 504, 335, 7, 516, 35, 7, 123, 11, 7, 15, 84, 7, 11, 75, 7, 60, 15, 7, 447, 479, 7, 35, 11, 7, 552, 59, 7, 11, 47, 7, 15, 84, 7, 36, 95, 7, 387, 11, 7, 300, 347, 7, 11, 408] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_30019_30067 : Covers 30019 30067 :=
  block (lo := 30019) [7, 24, 195, 7, 27, 23, 7, 15, 11, 7, 39, 35, 7, 11, 15, 7, 23, 27, 7, 96, 147, 7, 84, 11, 7, 12, 624, 7, 11, 39, 7, 24, 132, 7, 156, 15, 7, 95, 11, 7, 159, 119, 7, 11, 588, 7, 315, 324] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_30067_30115 : Covers 30067 30115 :=
  block (lo := 30067) [7, 15, 12, 7, 275, 11, 7, 120, 15, 7, 11, 87, 7, 120, 35, 7, 168, 132, 7, 39, 11, 7, 15, 23, 7, 11, 279, 7, 47, 15, 7, 35, 75, 7, 23, 11, 7, 120, 39, 7, 11, 180, 7, 15, 780, 7, 459, 27] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_30115_30163 : Covers 30115 30163 :=
  block (lo := 30115) [7, 59, 11, 7, 119, 215, 7, 11, 23, 7, 84, 179, 7, 96, 792, 7, 15, 11, 7, 23, 600, 7, 11, 15, 7, 27, 47, 7, 39, 912, 7, 84, 11, 7, 35, 95, 7, 11, 27, 7, 83, 23, 7, 216, 15, 7, 359, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_30163_30211 : Covers 30163 30211 :=
  block (lo := 30163) [7, 47, 228, 7, 11, 408, 7, 167, 12, 7, 15, 59, 7, 192, 11, 7, 27, 15, 7, 11, 35, 7, 147, 84, 7, 347, 23, 7, 132, 11, 7, 15, 263, 7, 11, 108, 7, 23, 15, 7, 59, 387, 7, 60, 11, 7, 63, 47] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_30211_30259 : Covers 30211 30259 :=
  block (lo := 30211) [7, 11, 168, 7, 15, 447, 7, 27, 39, 7, 60, 11, 7, 132, 123, 7, 11, 60, 7, 207, 27, 7, 23, 35, 7, 15, 11, 7, 395, 63, 7, 11, 15, 7, 483, 324, 7, 288, 203, 7, 35, 11, 7, 192, 23, 7, 11, 147] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_30259_30307 : Covers 30259 30307 :=
  block (lo := 30259) [7, 24, 59, 7, 420, 15, 7, 23, 11, 7, 372, 27, 7, 11, 383, 7, 303, 39, 7, 15, 47, 7, 143, 11, 7, 75, 15, 7, 11, 23, 7, 59, 95, 7, 87, 192, 7, 27, 11, 7, 15, 768, 7, 11, 468, 7, 168, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_30307_30355 : Covers 30307 30355 :=
  block (lo := 30307) [7, 408, 27, 7, 12, 11, 7, 39, 408, 7, 11, 420, 7, 15, 23, 7, 396, 312, 7, 263, 11, 7, 276, 24, 7, 11, 39, 7, 27, 35, 7, 95, 816, 7, 15, 11, 7, 336, 275, 7, 11, 15, 7, 203, 612, 7, 35, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_30355_30403 : Covers 30355 30403 :=
  block (lo := 30355) [7, 219, 11, 7, 60, 83, 7, 11, 48, 7, 23, 144, 7, 228, 15, 7, 39, 11, 7, 27, 159, 7, 11, 108, 7, 144, 60, 7, 15, 135, 7, 252, 11, 7, 120, 15, 7, 11, 179, 7, 63, 60, 7, 23, 327, 7, 83, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_30403_30451 : Covers 30403 30451 :=
  block (lo := 30403) [7, 15, 108, 7, 11, 123, 7, 84, 15, 7, 27, 119, 7, 255, 11, 7, 167, 23, 7, 11, 143, 7, 15, 27, 7, 39, 96, 7, 23, 11, 7, 96, 59, 7, 11, 35, 7, 47, 215, 7, 228, 156, 7, 15, 11, 7, 240, 444] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_30451_30499 : Covers 30451 30499 :=
  block (lo := 30451) [7, 11, 15, 7, 35, 24, 7, 96, 60, 7, 204, 11, 7, 23, 27, 7, 11, 36, 7, 299, 84, 7, 119, 15, 7, 132, 11, 7, 95, 48, 7, 11, 83, 7, 39, 23, 7, 15, 35, 7, 27, 11, 7, 143, 15, 7, 11, 363] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_30499_30547 : Covers 30499 30547 :=
  block (lo := 30499) [7, 228, 107, 7, 108, 27, 7, 35, 11, 7, 15, 279, 7, 11, 168, 7, 420, 15, 7, 135, 23, 7, 792, 11, 7, 83, 324, 7, 11, 396, 7, 15, 455, 7, 159, 347, 7, 315, 11, 7, 207, 35, 7, 11, 27, 7, 168, 399] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_30547_30595 : Covers 30547 30595 :=
  block (lo := 30547) [7, 215, 372, 7, 15, 11, 7, 107, 47, 7, 11, 15, 7, 504, 39, 7, 23, 336, 7, 227, 11, 7, 27, 84, 7, 11, 95, 7, 60, 24, 7, 47, 15, 7, 63, 11, 7, 252, 23, 7, 11, 263, 7, 387, 35, 7, 15, 87] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_30595_30643 : Covers 30595 30643 :=
  block (lo := 30595) [7, 23, 11, 7, 39, 15, 7, 11, 195, 7, 120, 83, 7, 27, 59, 7, 444, 11, 7, 15, 180, 7, 11, 23, 7, 95, 15, 7, 147, 47, 7, 84, 11, 7, 23, 324, 7, 11, 395, 7, 15, 143, 7, 59, 467, 7, 60, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_30643_30691 : Covers 30643 30691 :=
  block (lo := 30643) [7, 335, 60, 7, 11, 336, 7, 119, 23, 7, 203, 75, 7, 15, 11, 7, 35, 27, 7, 11, 15, 7, 240, 72, 7, 167, 396, 7, 120, 11, 7, 63, 39, 7, 11, 456, 7, 87, 132, 7, 219, 15, 7, 27, 11, 7, 96, 48] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_30691_30739 : Covers 30691 30739 :=
  block (lo := 30691) [7, 11, 35, 7, 23, 59, 7, 15, 27, 7, 120, 11, 7, 156, 15, 7, 11, 120, 7, 35, 479, 7, 39, 95, 7, 47, 11, 7, 15, 288, 7, 11, 87, 7, 27, 15, 7, 23, 83, 7, 120, 11, 7, 516, 108, 7, 11, 27] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_30739_30787 : Covers 30739 30787 :=
  block (lo := 30739) [7, 15, 252, 7, 156, 35, 7, 324, 11, 7, 179, 23, 7, 11, 900, 7, 48, 275, 7, 455, 156, 7, 15, 11, 7, 27, 75, 7, 11, 15, 7, 39, 72, 7, 168, 123, 7, 84, 11, 7, 12, 180, 7, 11, 23, 7, 47, 135] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_30787_30835 : Covers 30787 30835 :=
  block (lo := 30787) [7, 279, 15, 7, 72, 11, 7, 23, 35, 7, 11, 63, 7, 459, 84, 7, 15, 252, 7, 60, 11, 7, 87, 15, 7, 11, 288, 7, 144, 23, 7, 168, 107, 7, 12, 11, 7, 15, 48, 7, 11, 96, 7, 395, 15, 7, 108, 167] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_30835_30883 : Covers 30835 30883 :=
  block (lo := 30835) [7, 60, 11, 7, 75, 240, 7, 11, 60, 7, 15, 35, 7, 207, 23, 7, 60, 11, 7, 47, 27, 7, 11, 60, 7, 23, 72, 7, 35, 12, 7, 15, 11, 7, 215, 59, 7, 11, 15, 7, 168, 75, 7, 288, 303, 7, 27, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_30883_30931 : Covers 30883 30931 :=
  block (lo := 30883) [7, 39, 447, 7, 11, 327, 7, 228, 63, 7, 23, 15, 7, 123, 11, 7, 59, 47, 7, 11, 39, 7, 227, 252, 7, 15, 192, 7, 423, 11, 7, 35, 15, 7, 11, 228, 7, 27, 240, 7, 47, 255, 7, 23, 11, 7, 15, 48] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_30931_30979 : Covers 30931 30979 :=
  block (lo := 30931) [7, 11, 27, 7, 228, 15, 7, 87, 36, 7, 39, 11, 7, 399, 119, 7, 11, 23, 7, 15, 207, 7, 63, 96, 7, 203, 11, 7, 23, 39, 7, 11, 408, 7, 35, 492, 7, 483, 47, 7, 15, 11, 7, 336, 83, 7, 11, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_30979_31027 : Covers 30979 31027 :=
  block (lo := 30979) [7, 180, 23, 7, 420, 63, 7, 59, 11, 7, 396, 144, 7, 11, 108, 7, 24, 95, 7, 27, 15, 7, 24, 11, 7, 119, 168, 7, 11, 180, 7, 219, 27, 7, 15, 23, 7, 35, 11, 7, 72, 15, 7, 11, 60, 7, 23, 72] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_31027_31075 : Covers 31027 31075 :=
  block (lo := 31027) [7, 108, 459, 7, 107, 11, 7, 15, 384, 7, 11, 47, 7, 828, 15, 7, 95, 59, 7, 63, 11, 7, 120, 27, 7, 11, 347, 7, 15, 359, 7, 23, 132, 7, 47, 11, 7, 180, 120, 7, 11, 300, 7, 84, 12, 7, 59, 39] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_31075_31123 : Covers 31075 31123 :=
  block (lo := 31075) [7, 15, 11, 7, 123, 23, 7, 11, 15, 7, 180, 159, 7, 195, 27, 7, 23, 11, 7, 636, 120, 7, 11, 75, 7, 60, 35, 7, 36, 15, 7, 12, 11, 7, 12, 87, 7, 11, 23, 7, 27, 180, 7, 15, 219, 7, 135, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_31123_31171 : Covers 31123 31171 :=
  block (lo := 31123) [7, 23, 15, 7, 11, 27, 7, 47, 39, 7, 143, 147, 7, 132, 11, 7, 15, 123, 7, 11, 399, 7, 335, 15, 7, 156, 312, 7, 204, 11, 7, 27, 240, 7, 11, 203, 7, 15, 24, 7, 108, 315, 7, 167, 11, 7, 35, 63] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_31171_31219 : Covers 31171 31219 :=
  block (lo := 31171) [7, 11, 48, 7, 48, 47, 7, 255, 23, 7, 15, 11, 7, 95, 195, 7, 11, 15, 7, 23, 72, 7, 27, 179, 7, 87, 11, 7, 47, 420, 7, 11, 35, 7, 279, 27, 7, 228, 15, 7, 252, 11, 7, 327, 299, 7, 11, 59] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_31219_31267 : Covers 31219 31267 :=
  block (lo := 31219) [7, 35, 83, 7, 15, 395, 7, 39, 11, 7, 480, 15, 7, 11, 168, 7, 359, 564, 7, 348, 87, 7, 132, 11, 7, 15, 23, 7, 11, 888, 7, 84, 15, 7, 48, 35, 7, 23, 11, 7, 203, 207, 7, 11, 63, 7, 15, 132] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_31267_31315 : Covers 31267 31315 :=
  block (lo := 31267) [7, 47, 612, 7, 27, 11, 7, 132, 143, 7, 11, 23, 7, 147, 180, 7, 39, 27, 7, 15, 11, 7, 23, 84, 7, 11, 15, 7, 84, 107, 7, 96, 119, 7, 12, 11, 7, 275, 35, 7, 11, 636, 7, 27, 23, 7, 300, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_31315_31363 : Covers 31315 31363 :=
  block (lo := 31315) [7, 84, 11, 7, 12, 75, 7, 11, 27, 7, 63, 72, 7, 15, 192, 7, 447, 11, 7, 59, 15, 7, 11, 467, 7, 39, 300, 7, 96, 23, 7, 143, 11, 7, 15, 84, 7, 11, 147, 7, 23, 15, 7, 119, 39, 7, 240, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_31363_31411 : Covers 31363 31411 :=
  block (lo := 31363) [7, 299, 384, 7, 11, 87, 7, 15, 84, 7, 35, 263, 7, 252, 11, 7, 195, 60, 7, 11, 47, 7, 83, 240, 7, 23, 135, 7, 15, 11, 7, 75, 60, 7, 11, 15, 7, 324, 27, 7, 363, 215, 7, 47, 11, 7, 132, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_31411_31459 : Covers 31411 31459 :=
  block (lo := 31411) [7, 11, 168, 7, 167, 39, 7, 63, 15, 7, 23, 11, 7, 35, 120, 7, 11, 479, 7, 444, 75, 7, 15, 216, 7, 240, 11, 7, 455, 15, 7, 11, 23, 7, 123, 219, 7, 348, 63, 7, 84, 11, 7, 15, 107, 7, 11, 35] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_31459_31507 : Covers 31459 31507 :=
  block (lo := 31459) [7, 48, 15, 7, 108, 156, 7, 27, 11, 7, 36, 227, 7, 11, 39, 7, 15, 23, 7, 315, 27, 7, 159, 11, 7, 96, 240, 7, 11, 143, 7, 84, 420, 7, 168, 120, 7, 15, 11, 7, 147, 503, 7, 11, 15, 7, 27, 123] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_31507_31555 : Covers 31507 31555 :=
  block (lo := 31507) [7, 59, 23, 7, 39, 11, 7, 552, 204, 7, 11, 27, 7, 23, 47, 7, 135, 15, 7, 35, 11, 7, 156, 39, 7, 11, 276, 7, 119, 84, 7, 15, 12, 7, 399, 11, 7, 27, 15, 7, 11, 228, 7, 179, 72, 7, 23, 447] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_31555_31603 : Covers 31555 31603 :=
  block (lo := 31555) [7, 252, 11, 7, 15, 35, 7, 11, 48, 7, 144, 15, 7, 39, 207, 7, 467, 11, 7, 36, 23, 7, 11, 275, 7, 15, 167, 7, 27, 363, 7, 23, 11, 7, 240, 47, 7, 11, 359, 7, 59, 27, 7, 168, 456, 7, 15, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_31603_31651 : Covers 31603 31651 :=
  block (lo := 31603) [7, 63, 228, 7, 11, 15, 7, 383, 35, 7, 47, 107, 7, 75, 11, 7, 23, 540, 7, 11, 516, 7, 39, 87, 7, 35, 15, 7, 83, 11, 7, 303, 27, 7, 11, 348, 7, 168, 23, 7, 15, 39, 7, 335, 11, 7, 240, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_31651_31699 : Covers 31651 31699 :=
  block (lo := 31651) [7, 11, 59, 7, 324, 72, 7, 36, 47, 7, 27, 11, 7, 15, 264, 7, 11, 468, 7, 195, 15, 7, 720, 23, 7, 72, 11, 7, 35, 48, 7, 11, 240, 7, 15, 255, 7, 60, 123, 7, 483, 11, 7, 72, 60, 7, 11, 60] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_31699_31747 : Covers 31699 31747 :=
  block (lo := 31699) [7, 27, 39, 7, 327, 96, 7, 15, 11, 7, 240, 24, 7, 11, 15, 7, 275, 459, 7, 23, 456, 7, 132, 11, 7, 135, 215, 7, 11, 47, 7, 35, 132, 7, 48, 15, 7, 192, 11, 7, 27, 23, 7, 11, 48, 7, 347, 252] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_31747_31795 : Covers 31747 31795 :=
  block (lo := 31747) [7, 15, 12, 7, 23, 11, 7, 83, 15, 7, 11, 39, 7, 204, 279, 7, 108, 35, 7, 12, 11, 7, 15, 204, 7, 11, 23, 7, 207, 15, 7, 27, 120, 7, 35, 11, 7, 23, 303, 7, 11, 36, 7, 15, 27, 7, 120, 96] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_31795_31843 : Covers 31795 31843 :=
  block (lo := 31795) [7, 39, 11, 7, 132, 24, 7, 11, 216, 7, 24, 23, 7, 300, 227, 7, 15, 11, 7, 312, 35, 7, 11, 15, 7, 47, 63, 7, 36, 312, 7, 107, 11, 7, 60, 27, 7, 11, 180, 7, 24, 83, 7, 75, 15, 7, 87, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_31843_31891 : Covers 31843 31891 :=
  block (lo := 31843) [7, 60, 84, 7, 11, 96, 7, 23, 12, 7, 15, 12, 7, 27, 11, 7, 60, 15, 7, 11, 36, 7, 203, 35, 7, 216, 27, 7, 144, 11, 7, 15, 75, 7, 11, 207, 7, 144, 15, 7, 23, 87, 7, 252, 11, 7, 47, 180] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_31891_31939 : Covers 31891 31939 :=
  block (lo := 31891) [7, 11, 455, 7, 15, 192, 7, 263, 192, 7, 60, 11, 7, 72, 23, 7, 11, 27, 7, 39, 264, 7, 167, 59, 7, 15, 11, 7, 192, 264, 7, 11, 15, 7, 135, 60, 7, 96, 39, 7, 120, 11, 7, 27, 47, 7, 11, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_31939_31987 : Covers 31939 31987 :=
  block (lo := 31939) [7, 255, 387, 7, 59, 15, 7, 363, 11, 7, 23, 120, 7, 11, 108, 7, 159, 12, 7, 15, 83, 7, 195, 11, 7, 240, 15, 7, 11, 35, 7, 87, 23, 7, 27, 96, 7, 63, 11, 7, 15, 335, 7, 11, 95, 7, 35, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_31987_32035 : Covers 31987 32035 :=
  block (lo := 31987) [7, 240, 275, 7, 219, 11, 7, 123, 179, 7, 11, 96, 7, 15, 59, 7, 288, 23, 7, 480, 11, 7, 12, 147, 7, 11, 87, 7, 23, 240, 7, 60, 35, 7, 15, 11, 7, 39, 27, 7, 11, 15, 7, 59, 564, 7, 60, 159] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_32035_32083 : Covers 32035 32083 :=
  block (lo := 32035) [7, 35, 11, 7, 279, 168, 7, 11, 39, 7, 228, 215, 7, 23, 15, 7, 27, 11, 7, 180, 123, 7, 11, 195, 7, 75, 420, 7, 15, 27, 7, 119, 11, 7, 63, 15, 7, 11, 47, 7, 84, 240, 7, 180, 167, 7, 23, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_32083_32131 : Covers 32083 32131 :=
  block (lo := 32083) [7, 15, 348, 7, 11, 59, 7, 27, 15, 7, 348, 36, 7, 47, 11, 7, 87, 39, 7, 11, 23, 7, 15, 315, 7, 60, 299, 7, 72, 11, 7, 23, 564, 7, 11, 648, 7, 455, 35, 7, 83, 95, 7, 15, 11, 7, 27, 359] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_32131_32179 : Covers 32131 32179 :=
  block (lo := 32131) [7, 11, 15, 7, 408, 23, 7, 35, 216, 7, 132, 11, 7, 107, 479, 7, 11, 227, 7, 288, 132, 7, 215, 15, 7, 147, 11, 7, 36, 263, 7, 11, 48, 7, 47, 420, 7, 15, 23, 7, 75, 11, 7, 459, 15, 7, 11, 279] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_32179_32227 : Covers 32179 32227 :=
  block (lo := 32179) [7, 23, 27, 7, 383, 119, 7, 444, 11, 7, 15, 300, 7, 11, 63, 7, 39, 15, 7, 143, 336, 7, 732, 11, 7, 59, 83, 7, 11, 75, 7, 15, 47, 7, 23, 39, 7, 60, 11, 7, 432, 27, 7, 11, 35, 7, 264, 300] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_32227_32275 : Covers 32227 32275 :=
  block (lo := 32227) [7, 87, 147, 7, 15, 11, 7, 47, 23, 7, 11, 15, 7, 35, 204, 7, 119, 636, 7, 23, 11, 7, 96, 107, 7, 11, 503, 7, 63, 60, 7, 299, 15, 7, 227, 11, 7, 347, 95, 7, 11, 23, 7, 467, 39, 7, 15, 35] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_32275_32323 : Covers 32275 32323 :=
  block (lo := 32275) [7, 540, 11, 7, 23, 15, 7, 11, 168, 7, 27, 63, 7, 276, 180, 7, 35, 11, 7, 15, 24, 7, 11, 27, 7, 48, 15, 7, 47, 420, 7, 684, 11, 7, 39, 108, 7, 11, 36, 7, 15, 12, 7, 219, 75, 7, 255, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_32323_32371 : Covers 32323 32371 :=
  block (lo := 32323) [7, 27, 35, 7, 11, 39, 7, 444, 72, 7, 228, 23, 7, 15, 11, 7, 360, 143, 7, 11, 15, 7, 23, 60, 7, 63, 47, 7, 179, 11, 7, 96, 327, 7, 11, 108, 7, 123, 119, 7, 27, 15, 7, 39, 11, 7, 83, 203] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_32371_32419 : Covers 32371 32419 :=
  block (lo := 32371) [7, 11, 168, 7, 147, 27, 7, 15, 63, 7, 324, 11, 7, 479, 15, 7, 11, 423, 7, 204, 300, 7, 35, 135, 7, 360, 11, 7, 15, 23, 7, 11, 459, 7, 624, 15, 7, 108, 107, 7, 23, 11, 7, 483, 27, 7, 11, 47] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_32419_32467 : Covers 32419 32467 :=
  block (lo := 32419) [7, 15, 123, 7, 39, 132, 7, 72, 11, 7, 159, 75, 7, 11, 23, 7, 108, 59, 7, 168, 576, 7, 15, 11, 7, 23, 564, 7, 11, 15, 7, 48, 83, 7, 95, 27, 7, 279, 11, 7, 252, 408, 7, 11, 360, 7, 59, 23] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_32467_32515 : Covers 32467 32515 :=
  block (lo := 32467) [7, 36, 15, 7, 203, 11, 7, 215, 60, 7, 11, 35, 7, 27, 335, 7, 15, 780, 7, 87, 11, 7, 363, 15, 7, 11, 27, 7, 35, 207, 7, 120, 23, 7, 132, 11, 7, 15, 84, 7, 11, 159, 7, 23, 15, 7, 216, 792] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_32515_32563 : Covers 32515 32563 :=
  block (lo := 32515) [7, 324, 11, 7, 27, 387, 7, 11, 59, 7, 15, 84, 7, 135, 35, 7, 60, 11, 7, 63, 120, 7, 11, 119, 7, 303, 75, 7, 23, 36, 7, 15, 11, 7, 72, 180, 7, 11, 15, 7, 348, 39, 7, 27, 336, 7, 24, 11] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_32563_32611 : Covers 32563 32611 :=
  block (lo := 32563) [7, 132, 23, 7, 11, 107, 7, 288, 27, 7, 36, 15, 7, 23, 11, 7, 47, 35, 7, 11, 96, 7, 48, 144, 7, 15, 12, 7, 72, 11, 7, 39, 15, 7, 11, 23, 7, 227, 624, 7, 395, 123, 7, 84, 11, 7, 15, 27] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_32611_32659 : Covers 32611 32659 :=
  block (lo := 32611) [7, 11, 39, 7, 75, 15, 7, 179, 72, 7, 107, 11, 7, 143, 47, 7, 11, 156, 7, 15, 23, 7, 168, 180, 7, 27, 11, 7, 59, 195, 7, 11, 168, 7, 219, 240, 7, 35, 27, 7, 15, 11, 7, 276, 483, 7, 11, 15] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_32659_32707 : Covers 32659 32707 :=
  block (lo := 32659) [7, 167, 312, 7, 228, 23, 7, 159, 11, 7, 447, 39, 7, 11, 203, 7, 23, 60, 7, 420, 15, 7, 327, 11, 7, 263, 168, 7, 11, 27, 7, 480, 303, 7, 15, 47, 7, 252, 11, 7, 35, 15, 7, 11, 168, 7, 299, 120] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_32707_32755 : Covers 32707 32755 :=
  block (lo := 32707) [7, 23, 12, 7, 312, 11, 7, 15, 119, 7, 11, 168, 7, 63, 15, 7, 180, 156, 7, 59, 11, 7, 135, 23, 7, 11, 35, 7, 15, 467, 7, 83, 60, 7, 23, 11, 7, 87, 159, 7, 11, 408, 7, 35, 63, 7, 27, 219] rfl (by decide)

set_option maxRecDepth 8192 in
private theorem checked_32755_32768 : Covers 32755 32768 :=
  block (lo := 32755) [7, 15, 11, 7, 192, 84, 7, 11, 15, 7, 39, 27, 7] rfl (by decide)

private theorem all_checked : Covers 19 32768 :=
  (join (join (join (join (join (join (join (join (join checked_19_67
    checked_67_115)
    (join checked_115_163
    (join checked_163_211
    checked_211_259)))
    (join (join checked_259_307
    checked_307_355)
    (join checked_355_403
    (join checked_403_451
    checked_451_499))))
    (join (join (join checked_499_547
    checked_547_595)
    (join checked_595_643
    (join checked_643_691
    checked_691_739)))
    (join (join checked_739_787
    (join checked_787_835
    checked_835_883))
    (join checked_883_931
    (join checked_931_979
    checked_979_1027)))))
    (join (join (join (join checked_1027_1075
    checked_1075_1123)
    (join checked_1123_1171
    (join checked_1171_1219
    checked_1219_1267)))
    (join (join checked_1267_1315
    checked_1315_1363)
    (join checked_1363_1411
    (join checked_1411_1459
    checked_1459_1507))))
    (join (join (join checked_1507_1555
    checked_1555_1603)
    (join checked_1603_1651
    (join checked_1651_1699
    checked_1699_1747)))
    (join (join checked_1747_1795
    (join checked_1795_1843
    checked_1843_1891))
    (join checked_1891_1939
    (join checked_1939_1987
    checked_1987_2035))))))
    (join (join (join (join (join checked_2035_2083
    checked_2083_2131)
    (join checked_2131_2179
    (join checked_2179_2227
    checked_2227_2275)))
    (join (join checked_2275_2323
    checked_2323_2371)
    (join checked_2371_2419
    (join checked_2419_2467
    checked_2467_2515))))
    (join (join (join checked_2515_2563
    checked_2563_2611)
    (join checked_2611_2659
    (join checked_2659_2707
    checked_2707_2755)))
    (join (join checked_2755_2803
    (join checked_2803_2851
    checked_2851_2899))
    (join checked_2899_2947
    (join checked_2947_2995
    checked_2995_3043)))))
    (join (join (join (join checked_3043_3091
    checked_3091_3139)
    (join checked_3139_3187
    (join checked_3187_3235
    checked_3235_3283)))
    (join (join checked_3283_3331
    (join checked_3331_3379
    checked_3379_3427))
    (join checked_3427_3475
    (join checked_3475_3523
    checked_3523_3571))))
    (join (join (join checked_3571_3619
    checked_3619_3667)
    (join checked_3667_3715
    (join checked_3715_3763
    checked_3763_3811)))
    (join (join checked_3811_3859
    (join checked_3859_3907
    checked_3907_3955))
    (join checked_3955_4003
    (join checked_4003_4051
    checked_4051_4099)))))))
    (join (join (join (join (join (join checked_4099_4147
    checked_4147_4195)
    (join checked_4195_4243
    (join checked_4243_4291
    checked_4291_4339)))
    (join (join checked_4339_4387
    checked_4387_4435)
    (join checked_4435_4483
    (join checked_4483_4531
    checked_4531_4579))))
    (join (join (join checked_4579_4627
    checked_4627_4675)
    (join checked_4675_4723
    (join checked_4723_4771
    checked_4771_4819)))
    (join (join checked_4819_4867
    (join checked_4867_4915
    checked_4915_4963))
    (join checked_4963_5011
    (join checked_5011_5059
    checked_5059_5107)))))
    (join (join (join (join checked_5107_5155
    checked_5155_5203)
    (join checked_5203_5251
    (join checked_5251_5299
    checked_5299_5347)))
    (join (join checked_5347_5395
    checked_5395_5443)
    (join checked_5443_5491
    (join checked_5491_5539
    checked_5539_5587))))
    (join (join (join checked_5587_5635
    checked_5635_5683)
    (join checked_5683_5731
    (join checked_5731_5779
    checked_5779_5827)))
    (join (join checked_5827_5875
    (join checked_5875_5923
    checked_5923_5971))
    (join checked_5971_6019
    (join checked_6019_6067
    checked_6067_6115))))))
    (join (join (join (join (join checked_6115_6163
    checked_6163_6211)
    (join checked_6211_6259
    (join checked_6259_6307
    checked_6307_6355)))
    (join (join checked_6355_6403
    checked_6403_6451)
    (join checked_6451_6499
    (join checked_6499_6547
    checked_6547_6595))))
    (join (join (join checked_6595_6643
    checked_6643_6691)
    (join checked_6691_6739
    (join checked_6739_6787
    checked_6787_6835)))
    (join (join checked_6835_6883
    (join checked_6883_6931
    checked_6931_6979))
    (join checked_6979_7027
    (join checked_7027_7075
    checked_7075_7123)))))
    (join (join (join (join checked_7123_7171
    checked_7171_7219)
    (join checked_7219_7267
    (join checked_7267_7315
    checked_7315_7363)))
    (join (join checked_7363_7411
    (join checked_7411_7459
    checked_7459_7507))
    (join checked_7507_7555
    (join checked_7555_7603
    checked_7603_7651))))
    (join (join (join checked_7651_7699
    checked_7699_7747)
    (join checked_7747_7795
    (join checked_7795_7843
    checked_7843_7891)))
    (join (join checked_7891_7939
    (join checked_7939_7987
    checked_7987_8035))
    (join checked_8035_8083
    (join checked_8083_8131
    checked_8131_8179))))))))
    (join (join (join (join (join (join (join checked_8179_8227
    checked_8227_8275)
    (join checked_8275_8323
    (join checked_8323_8371
    checked_8371_8419)))
    (join (join checked_8419_8467
    checked_8467_8515)
    (join checked_8515_8563
    (join checked_8563_8611
    checked_8611_8659))))
    (join (join (join checked_8659_8707
    checked_8707_8755)
    (join checked_8755_8803
    (join checked_8803_8851
    checked_8851_8899)))
    (join (join checked_8899_8947
    (join checked_8947_8995
    checked_8995_9043))
    (join checked_9043_9091
    (join checked_9091_9139
    checked_9139_9187)))))
    (join (join (join (join checked_9187_9235
    checked_9235_9283)
    (join checked_9283_9331
    (join checked_9331_9379
    checked_9379_9427)))
    (join (join checked_9427_9475
    checked_9475_9523)
    (join checked_9523_9571
    (join checked_9571_9619
    checked_9619_9667))))
    (join (join (join checked_9667_9715
    checked_9715_9763)
    (join checked_9763_9811
    (join checked_9811_9859
    checked_9859_9907)))
    (join (join checked_9907_9955
    (join checked_9955_10003
    checked_10003_10051))
    (join checked_10051_10099
    (join checked_10099_10147
    checked_10147_10195))))))
    (join (join (join (join (join checked_10195_10243
    checked_10243_10291)
    (join checked_10291_10339
    (join checked_10339_10387
    checked_10387_10435)))
    (join (join checked_10435_10483
    checked_10483_10531)
    (join checked_10531_10579
    (join checked_10579_10627
    checked_10627_10675))))
    (join (join (join checked_10675_10723
    checked_10723_10771)
    (join checked_10771_10819
    (join checked_10819_10867
    checked_10867_10915)))
    (join (join checked_10915_10963
    (join checked_10963_11011
    checked_11011_11059))
    (join checked_11059_11107
    (join checked_11107_11155
    checked_11155_11203)))))
    (join (join (join (join checked_11203_11251
    checked_11251_11299)
    (join checked_11299_11347
    (join checked_11347_11395
    checked_11395_11443)))
    (join (join checked_11443_11491
    (join checked_11491_11539
    checked_11539_11587))
    (join checked_11587_11635
    (join checked_11635_11683
    checked_11683_11731))))
    (join (join (join checked_11731_11779
    checked_11779_11827)
    (join checked_11827_11875
    (join checked_11875_11923
    checked_11923_11971)))
    (join (join checked_11971_12019
    (join checked_12019_12067
    checked_12067_12115))
    (join checked_12115_12163
    (join checked_12163_12211
    checked_12211_12259)))))))
    (join (join (join (join (join (join checked_12259_12307
    checked_12307_12355)
    (join checked_12355_12403
    (join checked_12403_12451
    checked_12451_12499)))
    (join (join checked_12499_12547
    checked_12547_12595)
    (join checked_12595_12643
    (join checked_12643_12691
    checked_12691_12739))))
    (join (join (join checked_12739_12787
    checked_12787_12835)
    (join checked_12835_12883
    (join checked_12883_12931
    checked_12931_12979)))
    (join (join checked_12979_13027
    (join checked_13027_13075
    checked_13075_13123))
    (join checked_13123_13171
    (join checked_13171_13219
    checked_13219_13267)))))
    (join (join (join (join checked_13267_13315
    checked_13315_13363)
    (join checked_13363_13411
    (join checked_13411_13459
    checked_13459_13507)))
    (join (join checked_13507_13555
    (join checked_13555_13603
    checked_13603_13651))
    (join checked_13651_13699
    (join checked_13699_13747
    checked_13747_13795))))
    (join (join (join checked_13795_13843
    checked_13843_13891)
    (join checked_13891_13939
    (join checked_13939_13987
    checked_13987_14035)))
    (join (join checked_14035_14083
    (join checked_14083_14131
    checked_14131_14179))
    (join checked_14179_14227
    (join checked_14227_14275
    checked_14275_14323))))))
    (join (join (join (join (join checked_14323_14371
    checked_14371_14419)
    (join checked_14419_14467
    (join checked_14467_14515
    checked_14515_14563)))
    (join (join checked_14563_14611
    checked_14611_14659)
    (join checked_14659_14707
    (join checked_14707_14755
    checked_14755_14803))))
    (join (join (join checked_14803_14851
    checked_14851_14899)
    (join checked_14899_14947
    (join checked_14947_14995
    checked_14995_15043)))
    (join (join checked_15043_15091
    (join checked_15091_15139
    checked_15139_15187))
    (join checked_15187_15235
    (join checked_15235_15283
    checked_15283_15331)))))
    (join (join (join (join checked_15331_15379
    checked_15379_15427)
    (join checked_15427_15475
    (join checked_15475_15523
    checked_15523_15571)))
    (join (join checked_15571_15619
    (join checked_15619_15667
    checked_15667_15715))
    (join checked_15715_15763
    (join checked_15763_15811
    checked_15811_15859))))
    (join (join (join checked_15859_15907
    checked_15907_15955)
    (join checked_15955_16003
    (join checked_16003_16051
    checked_16051_16099)))
    (join (join checked_16099_16147
    (join checked_16147_16195
    checked_16195_16243))
    (join checked_16243_16291
    (join checked_16291_16339
    checked_16339_16387)))))))))
    (join (join (join (join (join (join (join (join checked_16387_16435
    checked_16435_16483)
    (join checked_16483_16531
    (join checked_16531_16579
    checked_16579_16627)))
    (join (join checked_16627_16675
    checked_16675_16723)
    (join checked_16723_16771
    (join checked_16771_16819
    checked_16819_16867))))
    (join (join (join checked_16867_16915
    checked_16915_16963)
    (join checked_16963_17011
    (join checked_17011_17059
    checked_17059_17107)))
    (join (join checked_17107_17155
    (join checked_17155_17203
    checked_17203_17251))
    (join checked_17251_17299
    (join checked_17299_17347
    checked_17347_17395)))))
    (join (join (join (join checked_17395_17443
    checked_17443_17491)
    (join checked_17491_17539
    (join checked_17539_17587
    checked_17587_17635)))
    (join (join checked_17635_17683
    checked_17683_17731)
    (join checked_17731_17779
    (join checked_17779_17827
    checked_17827_17875))))
    (join (join (join checked_17875_17923
    checked_17923_17971)
    (join checked_17971_18019
    (join checked_18019_18067
    checked_18067_18115)))
    (join (join checked_18115_18163
    (join checked_18163_18211
    checked_18211_18259))
    (join checked_18259_18307
    (join checked_18307_18355
    checked_18355_18403))))))
    (join (join (join (join (join checked_18403_18451
    checked_18451_18499)
    (join checked_18499_18547
    (join checked_18547_18595
    checked_18595_18643)))
    (join (join checked_18643_18691
    checked_18691_18739)
    (join checked_18739_18787
    (join checked_18787_18835
    checked_18835_18883))))
    (join (join (join checked_18883_18931
    checked_18931_18979)
    (join checked_18979_19027
    (join checked_19027_19075
    checked_19075_19123)))
    (join (join checked_19123_19171
    (join checked_19171_19219
    checked_19219_19267))
    (join checked_19267_19315
    (join checked_19315_19363
    checked_19363_19411)))))
    (join (join (join (join checked_19411_19459
    checked_19459_19507)
    (join checked_19507_19555
    (join checked_19555_19603
    checked_19603_19651)))
    (join (join checked_19651_19699
    (join checked_19699_19747
    checked_19747_19795))
    (join checked_19795_19843
    (join checked_19843_19891
    checked_19891_19939))))
    (join (join (join checked_19939_19987
    checked_19987_20035)
    (join checked_20035_20083
    (join checked_20083_20131
    checked_20131_20179)))
    (join (join checked_20179_20227
    (join checked_20227_20275
    checked_20275_20323))
    (join checked_20323_20371
    (join checked_20371_20419
    checked_20419_20467)))))))
    (join (join (join (join (join (join checked_20467_20515
    checked_20515_20563)
    (join checked_20563_20611
    (join checked_20611_20659
    checked_20659_20707)))
    (join (join checked_20707_20755
    checked_20755_20803)
    (join checked_20803_20851
    (join checked_20851_20899
    checked_20899_20947))))
    (join (join (join checked_20947_20995
    checked_20995_21043)
    (join checked_21043_21091
    (join checked_21091_21139
    checked_21139_21187)))
    (join (join checked_21187_21235
    (join checked_21235_21283
    checked_21283_21331))
    (join checked_21331_21379
    (join checked_21379_21427
    checked_21427_21475)))))
    (join (join (join (join checked_21475_21523
    checked_21523_21571)
    (join checked_21571_21619
    (join checked_21619_21667
    checked_21667_21715)))
    (join (join checked_21715_21763
    (join checked_21763_21811
    checked_21811_21859))
    (join checked_21859_21907
    (join checked_21907_21955
    checked_21955_22003))))
    (join (join (join checked_22003_22051
    checked_22051_22099)
    (join checked_22099_22147
    (join checked_22147_22195
    checked_22195_22243)))
    (join (join checked_22243_22291
    (join checked_22291_22339
    checked_22339_22387))
    (join checked_22387_22435
    (join checked_22435_22483
    checked_22483_22531))))))
    (join (join (join (join (join checked_22531_22579
    checked_22579_22627)
    (join checked_22627_22675
    (join checked_22675_22723
    checked_22723_22771)))
    (join (join checked_22771_22819
    checked_22819_22867)
    (join checked_22867_22915
    (join checked_22915_22963
    checked_22963_23011))))
    (join (join (join checked_23011_23059
    checked_23059_23107)
    (join checked_23107_23155
    (join checked_23155_23203
    checked_23203_23251)))
    (join (join checked_23251_23299
    (join checked_23299_23347
    checked_23347_23395))
    (join checked_23395_23443
    (join checked_23443_23491
    checked_23491_23539)))))
    (join (join (join (join checked_23539_23587
    checked_23587_23635)
    (join checked_23635_23683
    (join checked_23683_23731
    checked_23731_23779)))
    (join (join checked_23779_23827
    (join checked_23827_23875
    checked_23875_23923))
    (join checked_23923_23971
    (join checked_23971_24019
    checked_24019_24067))))
    (join (join (join checked_24067_24115
    checked_24115_24163)
    (join checked_24163_24211
    (join checked_24211_24259
    checked_24259_24307)))
    (join (join checked_24307_24355
    (join checked_24355_24403
    checked_24403_24451))
    (join checked_24451_24499
    (join checked_24499_24547
    checked_24547_24595))))))))
    (join (join (join (join (join (join (join checked_24595_24643
    checked_24643_24691)
    (join checked_24691_24739
    (join checked_24739_24787
    checked_24787_24835)))
    (join (join checked_24835_24883
    checked_24883_24931)
    (join checked_24931_24979
    (join checked_24979_25027
    checked_25027_25075))))
    (join (join (join checked_25075_25123
    checked_25123_25171)
    (join checked_25171_25219
    (join checked_25219_25267
    checked_25267_25315)))
    (join (join checked_25315_25363
    (join checked_25363_25411
    checked_25411_25459))
    (join checked_25459_25507
    (join checked_25507_25555
    checked_25555_25603)))))
    (join (join (join (join checked_25603_25651
    checked_25651_25699)
    (join checked_25699_25747
    (join checked_25747_25795
    checked_25795_25843)))
    (join (join checked_25843_25891
    checked_25891_25939)
    (join checked_25939_25987
    (join checked_25987_26035
    checked_26035_26083))))
    (join (join (join checked_26083_26131
    checked_26131_26179)
    (join checked_26179_26227
    (join checked_26227_26275
    checked_26275_26323)))
    (join (join checked_26323_26371
    (join checked_26371_26419
    checked_26419_26467))
    (join checked_26467_26515
    (join checked_26515_26563
    checked_26563_26611))))))
    (join (join (join (join (join checked_26611_26659
    checked_26659_26707)
    (join checked_26707_26755
    (join checked_26755_26803
    checked_26803_26851)))
    (join (join checked_26851_26899
    checked_26899_26947)
    (join checked_26947_26995
    (join checked_26995_27043
    checked_27043_27091))))
    (join (join (join checked_27091_27139
    checked_27139_27187)
    (join checked_27187_27235
    (join checked_27235_27283
    checked_27283_27331)))
    (join (join checked_27331_27379
    (join checked_27379_27427
    checked_27427_27475))
    (join checked_27475_27523
    (join checked_27523_27571
    checked_27571_27619)))))
    (join (join (join (join checked_27619_27667
    checked_27667_27715)
    (join checked_27715_27763
    (join checked_27763_27811
    checked_27811_27859)))
    (join (join checked_27859_27907
    (join checked_27907_27955
    checked_27955_28003))
    (join checked_28003_28051
    (join checked_28051_28099
    checked_28099_28147))))
    (join (join (join checked_28147_28195
    checked_28195_28243)
    (join checked_28243_28291
    (join checked_28291_28339
    checked_28339_28387)))
    (join (join checked_28387_28435
    (join checked_28435_28483
    checked_28483_28531))
    (join checked_28531_28579
    (join checked_28579_28627
    checked_28627_28675)))))))
    (join (join (join (join (join (join checked_28675_28723
    checked_28723_28771)
    (join checked_28771_28819
    (join checked_28819_28867
    checked_28867_28915)))
    (join (join checked_28915_28963
    checked_28963_29011)
    (join checked_29011_29059
    (join checked_29059_29107
    checked_29107_29155))))
    (join (join (join checked_29155_29203
    checked_29203_29251)
    (join checked_29251_29299
    (join checked_29299_29347
    checked_29347_29395)))
    (join (join checked_29395_29443
    (join checked_29443_29491
    checked_29491_29539))
    (join checked_29539_29587
    (join checked_29587_29635
    checked_29635_29683)))))
    (join (join (join (join checked_29683_29731
    checked_29731_29779)
    (join checked_29779_29827
    (join checked_29827_29875
    checked_29875_29923)))
    (join (join checked_29923_29971
    (join checked_29971_30019
    checked_30019_30067))
    (join checked_30067_30115
    (join checked_30115_30163
    checked_30163_30211))))
    (join (join (join checked_30211_30259
    checked_30259_30307)
    (join checked_30307_30355
    (join checked_30355_30403
    checked_30403_30451)))
    (join (join checked_30451_30499
    (join checked_30499_30547
    checked_30547_30595))
    (join checked_30595_30643
    (join checked_30643_30691
    checked_30691_30739))))))
    (join (join (join (join (join checked_30739_30787
    checked_30787_30835)
    (join checked_30835_30883
    (join checked_30883_30931
    checked_30931_30979)))
    (join (join checked_30979_31027
    checked_31027_31075)
    (join checked_31075_31123
    (join checked_31123_31171
    checked_31171_31219))))
    (join (join (join checked_31219_31267
    checked_31267_31315)
    (join checked_31315_31363
    (join checked_31363_31411
    checked_31411_31459)))
    (join (join checked_31459_31507
    (join checked_31507_31555
    checked_31555_31603))
    (join checked_31603_31651
    (join checked_31651_31699
    checked_31699_31747)))))
    (join (join (join (join checked_31747_31795
    checked_31795_31843)
    (join checked_31843_31891
    (join checked_31891_31939
    checked_31939_31987)))
    (join (join checked_31987_32035
    (join checked_32035_32083
    checked_32083_32131))
    (join checked_32131_32179
    (join checked_32179_32227
    checked_32227_32275))))
    (join (join (join checked_32275_32323
    checked_32323_32371)
    (join checked_32371_32419
    (join checked_32419_32467
    checked_32467_32515)))
    (join (join checked_32515_32563
    (join checked_32563_32611
    checked_32611_32659))
    (join checked_32659_32707
    (join checked_32707_32755
    checked_32755_32768))))))))))

end A216539Certificate


theorem OMA.solution : OMA.R_oeis_a216539_R1_H2_R1.H1 := by
  intro p hmin hmax hp
  have parity := hp.eq_two_or_odd
  let i := (p-1)/2
  have he : 2*i+1 = p := by dsimp [i]; omega
  rw [← he]
  exact A216539Certificate.all_checked i (by dsimp [i]; omega)
    (by dsimp [i]; omega) (he.symm ▸ hp)
