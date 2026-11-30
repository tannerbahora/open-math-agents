import OMAReductions.R_oeis_a067603_R1
import Mathlib

/-! First occurrences in OEIS A067603 for n from 1 through 10.
A smaller candidate starting prime must be `p = 2*n*u - 1`. Each table entry
either rules out this `p` as composite or supplies a prime `p+t` before
any prime at `p + 2*n*v`, `v > 0`. This excludes an aligned gcd without
tabulating all previous prime indices. Lean checks all the finite certificates.
-/

namespace ShiftedGcdCertificate
open OMA.S_oeis_a067603 OMA.R_oeis_a067603_R1

private def Trial (p : ℕ) : Prop :=
  2 ≤ p ∧ ∀ i : Fin (p.sqrt-1), ¬ (i.val+2) ∣ p

private instance (p : ℕ) : Decidable (Trial p) := by unfold Trial; infer_instance

private theorem trial_iff (p : ℕ) : Trial p ↔ p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨two, checked⟩
    refine ⟨two, ?_⟩
    intro m hlo hup
    let i : Fin (p.sqrt-1) := ⟨m-2, by omega⟩
    have eqn : i.val+2 = m := by dsimp [i]; omega
    simpa only [eqn] using checked i
  · rintro ⟨two, checked⟩
    exact ⟨two, fun i => checked (i.val+2) (by omega) (by have := i.isLt; omega)⟩

private def Shield (n u t : ℕ) : Prop :=
  let p := 2*n*u-1
  ¬ Trial p ∨ (0 < t ∧ Trial (p+t) ∧
    ∀ i : Fin (t/(2*n)), ¬ Trial (p + (2*n)*(i.val+1)))

private instance (n u t : ℕ) : Decidable (Shield n u t) := by unfold Shield; infer_instance

private def Covers (n lo hi : ℕ) : Prop :=
  ∀ u : ℕ, lo ≤ u → u < hi → ∃ t : ℕ, Shield n u t

private theorem join_covers {n a b c : ℕ} (left : Covers n a b)
    (right : Covers n b c) : Covers n a c := by
  intro u ha hc
  by_cases h : u < b
  · exact left u ha h
  · exact right u (by omega) hc

private theorem offsets_cover (n lo len : ℕ) (offsets : Array ℕ)
    (checked : ∀ i : Fin len, Shield n (lo+i.val) (offsets[i.val]?.getD 0)) :
    Covers n lo (lo+len) := by
  intro u hl hu
  let i : Fin len := ⟨u-lo, by omega⟩
  have he : lo+i.val = u := by dsimp [i]; omega
  exact ⟨_, he ▸ checked i⟩

private theorem block_1_0 : Covers 1 0 2 :=
  offsets_cover 1 0 2 #[0, 0] (by decide +kernel)

private theorem covered_1 : Covers 1 0 2 :=
  block_1_0

private theorem block_2_0 : Covers 2 0 2 :=
  offsets_cover 2 0 2 #[0, 2] (by decide +kernel)

private theorem covered_2 : Covers 2 0 2 :=
  block_2_0

private theorem block_3_0 : Covers 3 0 4 :=
  offsets_cover 3 0 4 #[0, 2, 2, 2] (by decide +kernel)

private theorem covered_3 : Covers 3 0 4 :=
  block_3_0

private theorem block_4_0 : Covers 4 0 16 :=
  offsets_cover 4 0 16 #[0, 4, 0, 6, 6, 0, 6, 0, 0, 2, 4, 0, 0, 4, 0, 0] (by decide +kernel)

private theorem block_4_16 : Covers 4 16 32 :=
  offsets_cover 4 16 16 #[4, 0, 0, 6, 0, 6, 0, 0, 2, 12, 0, 0, 4, 0, 2, 0] (by decide +kernel)

private theorem block_4_32 : Covers 4 32 45 :=
  offsets_cover 4 32 13 #[0, 6, 6, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0] (by decide +kernel)

private theorem covered_4 : Covers 4 0 45 :=
  (join_covers block_4_0 (join_covers block_4_16 block_4_32))

private theorem block_5_0 : Covers 5 0 14 :=
  offsets_cover 5 0 14 #[0, 0, 4, 2, 0, 0, 2, 0, 4, 8, 0, 4, 0, 0] (by decide +kernel)

private theorem covered_5 : Covers 5 0 14 :=
  block_5_0

private theorem block_6_0 : Covers 6 0 16 :=
  offsets_cover 6 0 16 #[0, 2, 6, 0, 6, 2, 2, 6, 0, 2, 0, 6, 0, 0, 6, 2] (by decide +kernel)

private theorem block_6_16 : Covers 6 16 32 :=
  offsets_cover 6 16 16 #[2, 0, 0, 2, 2, 6, 6, 0, 0, 0, 2, 0, 0, 2, 8, 0] (by decide +kernel)

private theorem block_6_32 : Covers 6 32 39 :=
  offsets_cover 6 32 7 #[6, 0, 0, 2, 2, 6, 0] (by decide +kernel)

private theorem covered_6 : Covers 6 0 39 :=
  (join_covers block_6_0 (join_covers block_6_16 block_6_32))

private theorem block_7_0 : Covers 7 0 16 :=
  offsets_cover 7 0 16 #[0, 4, 0, 2, 0, 0, 6, 4, 0, 0, 10, 0, 6, 10, 0, 0] (by decide +kernel)

private theorem block_7_16 : Covers 7 16 21 :=
  offsets_cover 7 16 5 #[4, 0, 6, 0, 0] (by decide +kernel)

private theorem covered_7 : Covers 7 0 21 :=
  (join_covers block_7_0 block_7_16)

private theorem block_8_0 : Covers 8 0 16 :=
  offsets_cover 8 0 16 #[0, 0, 6, 6, 0, 4, 0, 0, 4, 0, 0, 0, 2, 0, 4, 2] (by decide +kernel)

private theorem block_8_16 : Covers 8 16 32 :=
  offsets_cover 8 16 16 #[0, 6, 0, 0, 0, 0, 0, 6, 6, 0, 0, 2, 0, 4, 8, 0] (by decide +kernel)

private theorem block_8_32 : Covers 8 32 48 :=
  offsets_cover 8 32 16 #[0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 8, 0, 6] (by decide +kernel)

private theorem block_8_48 : Covers 8 48 64 :=
  offsets_cover 8 48 16 #[0, 0, 0, 0, 0, 0, 14, 0, 0, 8, 0, 0, 0, 0, 6, 0] (by decide +kernel)

private theorem block_8_64 : Covers 8 64 80 :=
  offsets_cover 8 64 16 #[0, 10, 0, 0, 4, 6, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0] (by decide +kernel)

private theorem block_8_80 : Covers 8 80 96 :=
  offsets_cover 8 80 16 #[4, 0, 0, 34, 0, 0, 0, 0, 0, 4, 8, 0, 10, 2, 0, 0] (by decide +kernel)

private theorem block_8_96 : Covers 8 96 112 :=
  offsets_cover 8 96 16 #[0, 0, 4, 14, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 18, 0] (by decide +kernel)

private theorem block_8_112 : Covers 8 112 128 :=
  offsets_cover 8 112 16 #[0, 0, 8, 0, 0, 2, 0, 0, 0, 0, 22, 0, 0, 4, 0, 0] (by decide +kernel)

private theorem block_8_128 : Covers 8 128 144 :=
  offsets_cover 8 128 16 #[0, 6, 0, 0, 2, 0, 10, 0, 0, 0, 6, 0, 4, 0, 0, 6] (by decide +kernel)

private theorem block_8_144 : Covers 8 144 160 :=
  offsets_cover 8 144 16 #[0, 0, 0, 6, 0, 6, 12, 0, 0, 12, 0, 0, 0, 0, 0, 6] (by decide +kernel)

private theorem block_8_160 : Covers 8 160 176 :=
  offsets_cover 8 160 16 #[0, 0, 2, 0, 0, 0, 0, 6, 2, 0, 10, 0, 0, 10, 0, 0] (by decide +kernel)

private theorem block_8_176 : Covers 8 176 192 :=
  offsets_cover 8 176 16 #[0, 0, 0, 0, 8, 0, 0, 12, 0, 0, 0, 0, 0, 14, 0, 0] (by decide +kernel)

private theorem block_8_192 : Covers 8 192 208 :=
  offsets_cover 8 192 16 #[0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel)

private theorem block_8_208 : Covers 8 208 212 :=
  offsets_cover 8 208 4 #[0, 4, 2, 0] (by decide +kernel)

private theorem covered_8 : Covers 8 0 212 :=
  (join_covers (join_covers (join_covers block_8_0 (join_covers block_8_16 block_8_32)) (join_covers (join_covers block_8_48 block_8_64) (join_covers block_8_80 block_8_96))) (join_covers (join_covers block_8_112 (join_covers block_8_128 block_8_144)) (join_covers (join_covers block_8_160 block_8_176) (join_covers block_8_192 block_8_208))))

private theorem block_9_0 : Covers 9 0 16 :=
  offsets_cover 9 0 16 #[0, 2, 0, 6, 2, 8, 2, 0, 0, 0, 2, 2, 0, 6, 6, 2] (by decide +kernel)

private theorem block_9_16 : Covers 9 16 32 :=
  offsets_cover 9 16 16 #[0, 0, 0, 0, 8, 0, 0, 0, 2, 8, 12, 0, 6, 2, 0, 6] (by decide +kernel)

private theorem block_9_32 : Covers 9 32 48 :=
  offsets_cover 9 32 16 #[0, 6, 0, 0, 6, 0, 8, 8, 8, 0, 0, 14, 0, 2, 2, 0] (by decide +kernel)

private theorem block_9_48 : Covers 9 48 64 :=
  offsets_cover 9 48 16 #[14, 2, 0, 0, 0, 14, 6, 0, 0, 0, 0, 2, 0, 6, 0, 0] (by decide +kernel)

private theorem block_9_64 : Covers 9 64 70 :=
  offsets_cover 9 64 6 #[2, 0, 6, 0, 6, 0] (by decide +kernel)

private theorem covered_9 : Covers 9 0 70 :=
  (join_covers (join_covers block_9_0 block_9_16) (join_covers block_9_32 (join_covers block_9_48 block_9_64)))

private theorem block_10_0 : Covers 10 0 16 :=
  offsets_cover 10 0 16 #[0, 4, 0, 2, 4, 0, 0, 10, 0, 2, 12, 0, 2, 0, 0, 0] (by decide +kernel)

private theorem block_10_16 : Covers 10 16 32 :=
  offsets_cover 10 16 16 #[0, 0, 8, 4, 0, 2, 4, 0, 8, 4, 0, 0, 0, 0, 2, 12] (by decide +kernel)

private theorem block_10_32 : Covers 10 32 48 :=
  offsets_cover 10 32 16 #[0, 2, 0, 0, 8, 4, 0, 0, 0, 0, 14, 4, 0, 0, 10, 0] (by decide +kernel)

private theorem block_10_48 : Covers 10 48 64 :=
  offsets_cover 10 48 16 #[0, 0, 0, 2, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18] (by decide +kernel)

private theorem block_10_64 : Covers 10 64 80 :=
  offsets_cover 10 64 16 #[4, 0, 2, 0, 0, 0, 10, 0, 8, 12, 0, 12, 0, 0, 8, 4] (by decide +kernel)

private theorem block_10_80 : Covers 10 80 96 :=
  offsets_cover 10 80 16 #[0, 2, 0, 0, 0, 10, 0, 0, 18, 0, 0, 0, 0, 0, 10, 0] (by decide +kernel)

private theorem block_10_96 : Covers 10 96 112 :=
  offsets_cover 10 96 16 #[0, 0, 0, 8, 4, 0, 14, 0, 0, 12, 0, 0, 0, 24, 0, 0] (by decide +kernel)

private theorem block_10_112 : Covers 10 112 128 :=
  offsets_cover 10 112 16 #[4, 0, 0, 0, 0, 2, 0, 0, 12, 0, 0, 8, 0, 0, 0, 4] (by decide +kernel)

private theorem block_10_128 : Covers 10 128 144 :=
  offsets_cover 10 128 16 #[0, 12, 0, 0, 0, 4, 0, 8, 10, 0, 0, 0, 0, 14, 0, 0] (by decide +kernel)

private theorem block_10_144 : Covers 10 144 160 :=
  offsets_cover 10 144 16 #[8, 0, 0, 14, 0, 0, 2, 4, 0, 0, 4, 0, 2, 0, 0, 0] (by decide +kernel)

private theorem block_10_160 : Covers 10 160 176 :=
  offsets_cover 10 160 16 #[0, 0, 0, 12, 0, 2, 4, 0, 2, 0, 0, 0, 0, 0, 0, 12] (by decide +kernel)

private theorem block_10_176 : Covers 10 176 192 :=
  offsets_cover 10 176 16 #[0, 2, 12, 0, 0, 0, 0, 12, 0, 0, 8, 22, 0, 14, 0, 0] (by decide +kernel)

private theorem block_10_192 : Covers 10 192 208 :=
  offsets_cover 10 192 16 #[0, 0, 0, 0, 4, 0, 0, 0, 0, 2, 0, 0, 12, 12, 0, 14] (by decide +kernel)

private theorem block_10_208 : Covers 10 208 224 :=
  offsets_cover 10 208 16 #[18, 0, 0, 10, 0, 2, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0] (by decide +kernel)

private theorem block_10_224 : Covers 10 224 240 :=
  offsets_cover 10 224 16 #[0, 0, 4, 0, 0, 0, 0, 0, 4, 0, 12, 0, 0, 0, 24, 0] (by decide +kernel)

private theorem block_10_240 : Covers 10 240 256 :=
  offsets_cover 10 240 16 #[2, 0, 0, 0, 0, 0, 12, 0, 0, 0, 4, 0, 12, 18, 0, 2] (by decide +kernel)

private theorem block_10_256 : Covers 10 256 272 :=
  offsets_cover 10 256 16 #[28, 0, 0, 10, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 8, 12] (by decide +kernel)

private theorem block_10_272 : Covers 10 272 288 :=
  offsets_cover 10 272 16 #[0, 0, 4, 0, 2, 0, 0, 0, 0, 0, 2, 10, 0, 0, 0, 0] (by decide +kernel)

private theorem block_10_288 : Covers 10 288 304 :=
  offsets_cover 10 288 16 #[0, 4, 0, 0, 4, 0, 2, 0, 0, 14, 0, 0, 0, 0, 0, 0] (by decide +kernel)

private theorem block_10_304 : Covers 10 304 320 :=
  offsets_cover 10 304 16 #[10, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 2, 0, 0, 2, 10] (by decide +kernel)

private theorem block_10_320 : Covers 10 320 336 :=
  offsets_cover 10 320 16 #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 18, 0, 2, 10, 0] (by decide +kernel)

private theorem block_10_336 : Covers 10 336 352 :=
  offsets_cover 10 336 16 #[14, 0, 0, 2, 0, 0, 0, 0, 0, 8, 0, 0, 2, 0, 0, 8] (by decide +kernel)

private theorem block_10_352 : Covers 10 352 368 :=
  offsets_cover 10 352 16 #[4, 0, 24, 0, 0, 0, 18, 0, 0, 10, 0, 0, 0, 0, 0, 0] (by decide +kernel)

private theorem block_10_368 : Covers 10 368 384 :=
  offsets_cover 10 368 16 #[0, 0, 0, 0, 0, 18, 0, 8, 0, 0, 2, 0, 0, 0, 4, 0] (by decide +kernel)

private theorem block_10_384 : Covers 10 384 400 :=
  offsets_cover 10 384 16 #[0, 4, 0, 0, 30, 0, 0, 0, 0, 0, 4, 0, 8, 0, 0, 0] (by decide +kernel)

private theorem block_10_400 : Covers 10 400 416 :=
  offsets_cover 10 400 16 #[0, 0, 14, 10, 0, 0, 0, 0, 0, 12, 0, 2, 0, 0, 0, 0] (by decide +kernel)

private theorem block_10_416 : Covers 10 416 432 :=
  offsets_cover 10 416 16 #[0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 4, 0, 0, 10, 0] (by decide +kernel)

private theorem block_10_432 : Covers 10 432 448 :=
  offsets_cover 10 432 16 #[0, 0, 0, 8, 12, 0, 0, 4, 0, 2, 10, 0, 0, 0, 0, 0] (by decide +kernel)

private theorem block_10_448 : Covers 10 448 464 :=
  offsets_cover 10 448 16 #[0, 0, 2, 0, 0, 8, 0, 0, 0, 0, 0, 0, 4, 0, 2, 0] (by decide +kernel)

private theorem block_10_464 : Covers 10 464 480 :=
  offsets_cover 10 464 16 #[0, 0, 4, 0, 0, 0, 0, 2, 22, 0, 12, 0, 0, 8, 0, 0] (by decide +kernel)

private theorem block_10_480 : Covers 10 480 496 :=
  offsets_cover 10 480 16 #[0, 4, 0, 0, 10, 0, 2, 4, 0, 0, 0, 0, 12, 12, 0, 0] (by decide +kernel)

private theorem block_10_496 : Covers 10 496 512 :=
  offsets_cover 10 496 16 #[0, 0, 0, 0, 0, 0, 22, 0, 12, 4, 0, 2, 4, 0, 0, 0] (by decide +kernel)

private theorem block_10_512 : Covers 10 512 528 :=
  offsets_cover 10 512 16 #[0, 8, 0, 0, 0, 0, 0, 0, 28, 0, 0, 4, 0, 2, 0, 0] (by decide +kernel)

private theorem block_10_528 : Covers 10 528 544 :=
  offsets_cover 10 528 16 #[8, 0, 0, 0, 12, 0, 0, 0, 0, 14, 0, 0, 32, 0, 0, 2] (by decide +kernel)

private theorem block_10_544 : Covers 10 544 560 :=
  offsets_cover 10 544 16 #[0, 0, 0, 10, 0, 8, 0, 0, 0, 10, 0, 0, 12, 0, 2, 0] (by decide +kernel)

private theorem block_10_560 : Covers 10 560 576 :=
  offsets_cover 10 560 16 #[0, 0, 4, 0, 8, 12, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0] (by decide +kernel)

private theorem block_10_576 : Covers 10 576 592 :=
  offsets_cover 10 576 16 #[8, 0, 0, 8, 0, 0, 0, 0, 0, 2, 12, 0, 0, 4, 0, 0] (by decide +kernel)

private theorem block_10_592 : Covers 10 592 608 :=
  offsets_cover 10 592 16 #[24, 0, 0, 0, 0, 2, 10, 0, 0, 0, 0, 0, 0, 0, 24, 0] (by decide +kernel)

private theorem block_10_608 : Covers 10 608 624 :=
  offsets_cover 10 608 16 #[0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0] (by decide +kernel)

private theorem block_10_624 : Covers 10 624 640 :=
  offsets_cover 10 624 16 #[8, 0, 0, 2, 0, 0, 0, 18, 0, 12, 0, 0, 0, 4, 0, 0] (by decide +kernel)

private theorem block_10_640 : Covers 10 640 656 :=
  offsets_cover 10 640 16 #[10, 0, 0, 0, 0, 8, 4, 0, 8, 4, 0, 0, 0, 0, 0, 4] (by decide +kernel)

private theorem block_10_656 : Covers 10 656 672 :=
  offsets_cover 10 656 16 #[0, 0, 4, 0, 0, 10, 0, 8, 0, 0, 0, 28, 0, 0, 12, 0] (by decide +kernel)

private theorem block_10_672 : Covers 10 672 688 :=
  offsets_cover 10 672 16 #[0, 0, 0, 14, 0, 0, 0, 0, 0, 8, 0, 0, 2, 0, 0, 0] (by decide +kernel)

private theorem block_10_688 : Covers 10 688 704 :=
  offsets_cover 10 688 16 #[4, 0, 8, 0, 0, 14, 4, 0, 0, 0, 0, 0, 10, 0, 0, 0] (by decide +kernel)

private theorem block_10_704 : Covers 10 704 720 :=
  offsets_cover 10 704 16 #[0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel)

private theorem block_10_720 : Covers 10 720 736 :=
  offsets_cover 10 720 16 #[0, 4, 0, 0, 10, 0, 14, 0, 0, 0, 0, 0, 14, 0, 0, 14] (by decide +kernel)

private theorem block_10_736 : Covers 10 736 752 :=
  offsets_cover 10 736 16 #[0, 0, 8, 4, 0, 0, 0, 0, 8, 0, 0, 8, 0, 0, 0, 0] (by decide +kernel)

private theorem block_10_752 : Covers 10 752 768 :=
  offsets_cover 10 752 16 #[0, 0, 0, 0, 0, 10, 0, 0, 18, 0, 0, 4, 0, 8, 10, 0] (by decide +kernel)

private theorem block_10_768 : Covers 10 768 784 :=
  offsets_cover 10 768 16 #[2, 0, 0, 0, 4, 0, 0, 0, 0, 0, 10, 0, 0, 10, 0, 0] (by decide +kernel)

private theorem block_10_784 : Covers 10 784 800 :=
  offsets_cover 10 784 16 #[4, 0, 0, 10, 0, 0, 0, 0, 0, 18, 0, 0, 4, 0, 12, 0] (by decide +kernel)

private theorem block_10_800 : Covers 10 800 816 :=
  offsets_cover 10 800 16 #[0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel)

private theorem block_10_816 : Covers 10 816 832 :=
  offsets_cover 10 816 16 #[14, 10, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 12] (by decide +kernel)

private theorem block_10_832 : Covers 10 832 848 :=
  offsets_cover 10 832 16 #[0, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 0, 4, 0, 0, 0] (by decide +kernel)

private theorem block_10_848 : Covers 10 848 864 :=
  offsets_cover 10 848 16 #[0, 2, 0, 0, 0, 0, 0, 8, 0, 0, 8, 0, 0, 0, 18, 0] (by decide +kernel)

private theorem block_10_864 : Covers 10 864 876 :=
  offsets_cover 10 864 12 #[0, 18, 0, 0, 18, 0, 0, 12, 0, 0, 0, 0] (by decide +kernel)

private theorem covered_10 : Covers 10 0 876 :=
  (join_covers (join_covers (join_covers (join_covers (join_covers block_10_0 (join_covers block_10_16 block_10_32)) (join_covers block_10_48 (join_covers block_10_64 block_10_80))) (join_covers (join_covers block_10_96 (join_covers block_10_112 block_10_128)) (join_covers (join_covers block_10_144 block_10_160) (join_covers block_10_176 block_10_192)))) (join_covers (join_covers (join_covers block_10_208 (join_covers block_10_224 block_10_240)) (join_covers (join_covers block_10_256 block_10_272) (join_covers block_10_288 block_10_304))) (join_covers (join_covers block_10_320 (join_covers block_10_336 block_10_352)) (join_covers (join_covers block_10_368 block_10_384) (join_covers block_10_400 block_10_416))))) (join_covers (join_covers (join_covers (join_covers block_10_432 (join_covers block_10_448 block_10_464)) (join_covers (join_covers block_10_480 block_10_496) (join_covers block_10_512 block_10_528))) (join_covers (join_covers block_10_544 (join_covers block_10_560 block_10_576)) (join_covers (join_covers block_10_592 block_10_608) (join_covers block_10_624 block_10_640)))) (join_covers (join_covers (join_covers block_10_656 (join_covers block_10_672 block_10_688)) (join_covers (join_covers block_10_704 block_10_720) (join_covers block_10_736 block_10_752))) (join_covers (join_covers block_10_768 (join_covers block_10_784 block_10_800)) (join_covers (join_covers block_10_816 block_10_832) (join_covers block_10_848 block_10_864))))))

private def firstPrime (a : Fin 10) : ℕ :=
  (![3,7,23,359,139,467,293,3391,1259,17519] : Fin 10 → ℕ) a

private theorem all_earlier (a : Fin 10) (u : ℕ)
    (hu : 2*(a.val+1)*u-1 < firstPrime a) : ∃ t : ℕ, Shield (a.val+1) u t := by
  fin_cases a <;> norm_num [firstPrime] at hu ⊢
  · exact covered_1 u (by omega) (by omega)
  · exact covered_2 u (by omega) (by omega)
  · exact covered_3 u (by omega) (by omega)
  · exact covered_4 u (by omega) (by omega)
  · exact covered_5 u (by omega) (by omega)
  · exact covered_6 u (by omega) (by omega)
  · exact covered_7 u (by omega) (by omega)
  · exact covered_8 u (by omega) (by omega)
  · exact covered_9 u (by omega) (by omega)
  · exact covered_10 u (by omega) (by omega)

set_option maxRecDepth 8192 in
private theorem first_pair (a : Fin 10) :
    (firstPrime a).Prime ∧ (firstPrime a + 2*(a.val+1)).Prime ∧
    2*(a.val+1) ∣ firstPrime a+1 ∧
    ∀ i : Fin (2*(a.val+1)-1), ¬ (firstPrime a+1+i.val).Prime := by
  have checked : ∀ a : Fin 10,
      Trial (firstPrime a) ∧ Trial (firstPrime a + 2*(a.val+1)) ∧
      2*(a.val+1) ∣ firstPrime a+1 ∧
      ∀ i : Fin (2*(a.val+1)-1), ¬ Trial (firstPrime a+1+i.val) := by decide +kernel
  simpa only [trial_iff] using checked a

private theorem indexed_next {j p q : ℕ} (hj : 1 ≤ j) (hp : nthPrime j = p)
    (hl : p < q) (hprime : q.Prime)
    (empty : ∀ i : Fin (q-p-1), ¬ (p+1+i.val).Prime) : nthPrime (j+1) = q := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with below | above
  · have hg := hp.symm.trans_lt (nthPrime_lt_next hj)
    let i : Fin (q-p-1) := ⟨nthPrime (j+1)-p-1, by omega⟩
    have he : p+1+i.val = nthPrime (j+1) := by dsimp [i]; omega
    have bad := empty i
    rw [he] at bad
    exact bad (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _)
  · exact not_prime_between hj (hp.trans_lt hl) above hprime

private theorem excludes {n j u t : ℕ} (hn : 0 < n) (hj : 1 ≤ j)
    (hu : nthPrime j+1 = (2*n)*u) (guard : Shield n u t)
    (hg : (nthPrime j+1).gcd (nthPrime (j+1)+1) = 2*n) : False := by
  have hpu : 2*n*u-1 = nthPrime j := by omega
  simp only [Shield, trial_iff] at guard
  rw [hpu] at guard
  rcases guard with bad | ⟨ht, prime, skipped⟩
  · exact bad (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _)
  have hq : nthPrime (j+1) ≤ nthPrime j+t := by
    by_contra! h
    exact not_prime_between hj (by omega) h prime
  rw [gap_gcd hj] at hg
  obtain ⟨v, hv⟩ := (show 2*n ∣ nthPrime (j+1)-nthPrime j by rw [← hg]; exact Nat.gcd_dvd_right ..)
  have ordered := nthPrime_lt_next hj
  have vpos : 0 < v := by by_contra! h; simp [show v=0 by omega] at hv; omega
  have vle : v ≤ t/(2*n) := (Nat.le_div_iff_mul_le (by omega : 0<2*n)).2 (by rw [Nat.mul_comm]; omega)
  let i : Fin (t/(2*n)) := ⟨v-1, by omega⟩
  have he : i.val+1 = v := by dsimp [i]; omega
  have eqn : nthPrime j + (2*n)*(i.val+1) = nthPrime (j+1) := by rw [he]; omega
  have bad := skipped i
  rw [eqn] at bad
  exact bad (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _)

theorem first_ten : H1 := by
  intro n hn hup
  let a : Fin 10 := ⟨n-1, by omega⟩
  have ha : a.val+1 = n := by dsimp [a]; omega
  let p := firstPrime a
  obtain ⟨hprime, hnext, hdvd, hempty⟩ := first_pair a
  change p.Prime at hprime
  change (p + 2*(a.val+1)).Prime at hnext
  change 2*(a.val+1) ∣ p+1 at hdvd
  change ∀ i : Fin (2*(a.val+1)-1), ¬ (p+1+i.val).Prime at hempty
  rw [ha] at hnext hdvd hempty
  let j := Nat.count Nat.Prime p + 1
  have hj : 1 ≤ j := by dsimp [j]; omega
  have hp : nthPrime j = p := by simpa [nthPrime,j] using Nat.nth_count hprime
  have hsub : p + 2*n - p = 2*n := by omega
  have hq : nthPrime (j+1) = p+2*n := indexed_next hj hp (by omega) hnext (by rwa [hsub])
  have hgap : nthPrime (j+1) - nthPrime j = 2*n ∧ 2*n ∣ nthPrime j+1 := by
    rw [hq,hp]; exact ⟨by omega, hdvd⟩
  refine ⟨j, ⟨hj, aligned_gcd hj hgap, ?_⟩, hgap⟩
  intro k hk hkj hg
  have hlt : nthPrime k < p := by
    rw [← hp]
    exact (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).2 (by omega)
  obtain ⟨u,hu⟩ := (show 2*n ∣ nthPrime k+1 by rw [← hg]; exact Nat.gcd_dvd_left ..)
  obtain ⟨t,h⟩ := all_earlier a u (by rw [ha]; change 2*n*u-1 < p; omega)
  rw [ha] at h
  exact excludes (by omega) hk hu h hg

end ShiftedGcdCertificate

theorem OMA.solution : OMA.R_oeis_a067603_R1.H1 := ShiftedGcdCertificate.first_ten
