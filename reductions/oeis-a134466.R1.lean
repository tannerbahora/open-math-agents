import OMAStatements.S_oeis_a134466
import Mathlib

/-!
# When neighboring maximal binary words have the same value

In the range 2^r+r ≤ n < 2^(r+1)+r+1 the extremal word should start in exactly
r+1 zero bits. For n at the left boundary, padding that leading block by one
zero preserves maximality precisely when deleting the leading zero does.
These are statements about block counts. The scan argument below recovers
the numerical conjecture with its lexicographic tie rule.

For a potential proof of the prefix bound, Gabric, Holub and Shallit,
arXiv:1903.05442, construct circular generalized de Bruijn words of every
length. A circuit of length n-r in the order-r graph can start at the zero
loop. If it omits that loop, delete its closing edge into the zero vertex
and prepend the unused loop. The resulting trail still visits every vertex.
-/

namespace OMA.R_oeis_a134466_R1
open OMA.S_oeis_a134466

/-- There is a maximizer with r+1 leading zero bits, and an additional leading
zero makes every candidate strictly suboptimal. -/
def H1 : Prop := ∀ n r : ℕ, 2 ≤ n → 2^r+r ≤ n → n < 2^(r+1)+(r+1) →
  (∃ m < 2^(n-(r+1)), nblocks (word n m) = maxBlocks n) ∧
  (∀ m < 2^(n-(r+2)), nblocks (word n m) < maxBlocks n)

/-- At a boundary, maximality is preserved in both directions for words with
the required all-zero prefix. Words at the shorter length have 2^r windows of
length r, so a maximal word contains each such window exactly once. -/
def H2 : Prop := ∀ r : ℕ, 1 ≤ r → ∀ m < 2^(2^r-1),
  (nblocks (word (2^r+r-1) m) = maxBlocks (2^r+r-1) ↔
   nblocks (word (2^r+r) m) = maxBlocks (2^r+r))

section

private def partialBest (n t : ℕ) : ℕ × ℕ :=
  (List.range t).foldl (scan n) (0,0)

private theorem partial_succ (n t : ℕ) :
    partialBest n (t+1) = scan n (partialBest n t) t := by
  simp [partialBest,List.range_succ]

private theorem partial_spec (n t : ℕ) (ht : 0 < t) :
    (partialBest n t).2 < t ∧
    nblocks (word n (partialBest n t).2) = (partialBest n t).1 ∧
    ∀ m < t, nblocks (word n m) ≤ (partialBest n t).1 ∧
      (nblocks (word n m) = (partialBest n t).1 → (partialBest n t).2 ≤ m) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [partial_succ]
    by_cases ht0 : t = 0
    · subst t
      have init : scan n (0,0) 0 = (nblocks (word n 0),0) := by
        change (if 0 < nblocks (word n 0) then (_,0) else (0,0)) = _
        by_cases h : 0 < nblocks (word n 0)
        · rw [if_pos h]
        · rw [if_neg h, show nblocks (word n 0) = 0 by omega]
      rw [show partialBest n 0 = (0,0) from rfl, init]
      refine ⟨by change 0 < 1; decide,rfl,?_⟩
      intro m hm
      obtain rfl : m = 0 := by omega
      exact ⟨le_rfl,fun _ => le_rfl⟩
    obtain ⟨hi,hv,hall⟩ := ih (by omega)
    simp only [scan]
    split_ifs with h
    · refine ⟨by omega,rfl,?_⟩
      intro m hm
      rcases eq_or_lt_of_le (show m ≤ t by omega) with rfl | hlt
      · exact ⟨le_rfl,fun _ => le_rfl⟩
      · have hb := (hall m hlt).1
        exact ⟨by omega,by omega⟩
    · refine ⟨by omega,hv,?_⟩
      intro m hm
      rcases eq_or_lt_of_le (show m ≤ t by omega) with rfl | hlt
      · exact ⟨by omega,fun _ => by omega⟩
      · exact hall m hlt

/-- The official scan picks exactly the least maximizer. -/
theorem scan_spec (n : ℕ) :
    a n < 2^n ∧ nblocks (word n (a n)) = maxBlocks n ∧
    ∀ m < 2^n, nblocks (word n m) ≤ maxBlocks n ∧
      (nblocks (word n m) = maxBlocks n → a n ≤ m) := by
  exact partial_spec n (2^n) (by positivity)

private theorem in_phase (n : ℕ) (hn : 0 < n) :
    ∃ r : ℕ, 2^r+r ≤ n ∧ n < 2^(r+1)+(r+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      exact ⟨0, by decide, by decide⟩
    obtain ⟨r,lo,hi⟩ := ih (by omega)
    by_cases h : n+1 < 2^(r+1)+(r+1)
    · exact ⟨r,by omega,h⟩
    · refine ⟨r+1,by omega,?_⟩
      rw [pow_succ 2 (r+1)]
      omega

private theorem bounds (h : H1) {n r : ℕ} (hn : 2 ≤ n) (lo : 2^r+r ≤ n)
    (hi : n < 2^(r+1)+(r+1)) :
    2^(n-(r+2)) ≤ a n ∧ a n < 2^(n-(r+1)) := by
  obtain ⟨⟨m,hm,hs⟩,bad⟩ := h n r hn lo hi
  have sp := scan_spec n
  have bound := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le n (r+1))
  have least := (sp.2.2 m (lt_of_lt_of_le hm bound)).2 hs
  refine ⟨?_,by omega⟩
  by_contra! hz
  exact (ne_of_lt (bad (a n) hz)) sp.2.1

private theorem at_boundary (hp : H1) (hg : H2) (r : ℕ) (hr : 1 ≤ r) :
    a (2^r+r) = a (2^r+r-1) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  let n := 2^(t+1)+(t+1)
  have eqp : 2^(t+1) = 2^t*2 := pow_succ 2 t
  have eqp' : 2^(t+1+1) = 2^(t+1)*2 := pow_succ 2 (t+1)
  have pp : 0 < 2^t := by positivity
  have po : 0 < 2^(t+1) := by positivity
  have hn : 2 ≤ n-1 := by dsimp [n]; omega
  have old := (bounds hp (r:=t) hn (by dsimp [n]; omega) (by dsimp [n]; omega)).2
  have new := (bounds hp (r:=t+1) (n:=n) (by omega) (le_refl _) (by dsimp [n]; omega)).2
  rw [show n-1-(t+1) = 2^(t+1)-1 by dsimp [n]; omega] at old
  rw [show n-(t+1+1) = 2^(t+1)-1 by dsimp [n]; omega] at new
  have oldSpec := scan_spec (n-1)
  have newSpec := scan_spec n
  have pold : nblocks (word n (a (n-1))) = maxBlocks n :=
    (hg (t+1) (by omega) _ old).mp oldSpec.2.1
  have pnew : nblocks (word (n-1) (a n)) = maxBlocks (n-1) :=
    (hg (t+1) (by omega) _ new).mpr newSpec.2.1
  have small := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2^(t+1)-1 ≤ n-1 by dsimp [n]; omega)
  have small' := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le n 1)
  exact le_antisymm ((newSpec.2.2 _ (lt_of_lt_of_le oldSpec.1 small')).2 pold)
    ((oldSpec.2.2 _ (lt_of_lt_of_le new small)).2 pnew)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a134466.main := by
  intro hp hg n hn
  constructor
  · intro he
    by_cases htwo : n = 2
    · subst n
      exact ((by decide +kernel : a 2 ≠ a (2-1)) he).elim
    obtain ⟨r,lo,hi⟩ := in_phase n (by omega)
    have hr : 1 ≤ r := by
      by_contra! h
      obtain rfl : r = 0 := by omega
      norm_num at hi
      omega
    by_cases hb : n = 2^r+r
    · exact ⟨r,hr,hb⟩
    have prev := (bounds hp (r:=r) (n:=n-1) (by omega) (by omega) (by omega)).2
    have cur := (bounds hp hn lo hi).1
    rw [show n-1-(r+1) = n-(r+2) by omega] at prev
    omega
  · rintro ⟨r,hr,rfl⟩
    exact at_boundary hp hg r hr

end
end OMA.R_oeis_a134466_R1
