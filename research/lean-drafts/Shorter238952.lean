import Mathlib

/-!
# Arcs in the transitive closure of the divisor lattice

OEIS A238952 counts the strict divisibility pairs (a,b) among the positive
divisors of n. Grouping edges by their upper endpoint b gives one arc for
each proper divisor of b. Wesley Ivan Hurt conjectured the floor-sum formula
on 21 December 2017. Antti Karttunen recorded the related sum of divisor
counts over proper divisors in 2018, following Geoffrey Critzer.

Source: https://oeis.org/A238952
Formalization: @anmolspace, with OpenAI Codex.
-/
namespace OMA.S_oeis_a238952

/-- An arc with upper endpoint b starts at any proper divisor of b. -/
def arcs (n : ℕ) : ℕ := ∑ b ∈ n.divisors, b.properDivisors.card

def projectTarget : Prop := ∀ n : ℕ, 1 ≤ n → arcs n =
    ∑ i ∈ Finset.Icc 1 (n/2), i.divisors.card * (n/i - (n-1)/i)

end OMA.S_oeis_a238952


open Finset Nat

theorem OMA.solution : OMA.S_oeis_a238952.projectTarget := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have divisors : ((Icc 1 ((m+1)/2)).filter (· ∣ m+1)) = (m+1).properDivisors := by
    ext d
    simp only [mem_filter, mem_Icc, mem_properDivisors]
    constructor
    · rintro ⟨⟨_, hd⟩, h⟩
      exact ⟨h, by omega⟩
    · rintro ⟨h, hd⟩
      have hp := Nat.pos_of_dvd_of_pos h (Nat.succ_pos m)
      have bound := Nat.eq_of_dvd_of_lt_two_mul (Nat.succ_ne_zero m) h
      exact ⟨⟨hp, by omega⟩, h⟩
  have card_add i (hi : i ∈ (m+1).properDivisors) :
      i.divisors.card = i.properDivisors.card + 1 := by
    rw [← insert_self_properDivisors (pos_of_mem_properDivisors hi).ne',
      card_insert_of_notMem self_notMem_properDivisors]
  have step i : (m+1)/i - m/i = if i ∣ m+1 then 1 else 0 := by
    rw [Nat.succ_div]
    exact Nat.add_sub_cancel_left _ _
  simp only [Nat.add_sub_cancel, step, mul_ite,
    mul_one, mul_zero, ← sum_filter, divisors]
  unfold OMA.S_oeis_a238952.arcs
  rw [← insert_self_properDivisors (Nat.succ_ne_zero m), sum_insert self_notMem_properDivisors,
    sum_congr rfl card_add, sum_add_distrib]
  simp [add_comm]

#print axioms OMA.solution
