import OMAStatements.S_oeis_a356377
import Mathlib

/-! Periodic left/right choices are impossible for an indefinitely surviving
trajectory in Clark Kimberling's ROLI expulsion array (https://oeis.org/A356377).
The row number is `N+n`. The formulas at the end give six explicit diagonal
subsequences. The even-step formula from column zero was also obtained by
@thehalvo on the A356377 project desk (https://lefttosolve.com/p/oeis-a356377). -/
namespace ROLITrajectories

private theorem square_le_pow {t : ℕ} (ht : 4 ≤ t) : t^2 ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ (2:ℕ) t]
    nlinarith only [Nat.mul_le_mul_right 2 ih, Nat.mul_le_mul_left t ht, ht]

private theorem exponential_overtakes (a b : ℕ) : ∃ t : ℕ, a+b*t < 2^t := by
  let t := a+b+4
  refine ⟨t, lt_of_lt_of_le ?_ (square_le_pow (by dsimp [t]; omega))⟩
  dsimp [t]
  nlinarith

private theorem nonnegative_slope {a d : ℤ}
    (h : ∀ t : ℕ, 0 ≤ a+(t:ℤ)*d) : 0 ≤ d := by
  by_contra! hn
  obtain ⟨t,ht⟩ := exists_nat_gt a
  have hm := mul_le_mul_of_nonneg_left (show d ≤ -1 by omega) (show 0 ≤ (t:ℤ) by positivity)
  nlinarith only [hm,ht,h t]

/-- Second differences at a putative period must vanish. Otherwise they
double in absolute value at every step despite the linear column bound. -/
private theorem difference_periodic {N k : ℕ} {j c : ℕ → ℤ}
    (bj : ∀ n, 0 ≤ j n ∧ j n ≤ 2*((N:ℤ)+n))
    (step : ∀ n : ℕ, j (n+1) = -2*j n+c n*(2*((N:ℤ)+n)+1)-2)
    (per : ∀ n, c (n+k)=c n) :
    ∀ n, j (n+k+k)-j (n+k) = j (n+k)-j n := by
  let e := fun n => (j (n+k+k)-j (n+k))-(j (n+k)-j n)
  have evolve (n : ℕ) : e (n+1) = -2*e n := by
    dsimp [e]
    rw [show n+1+k+k=(n+k+k)+1 by omega,show n+1+k=(n+k)+1 by omega,
        step (n+k+k),step (n+k),step n,per (n+k),per n]
    push_cast
    ring
  have bound (n : ℕ) : |e n| ≤ 8*((N:ℤ)+n+2*k) := by
    have b0 := bj n
    have b1 := bj (n+k)
    have b2 := bj (n+k+k)
    push_cast at b1 b2
    dsimp [e]
    rw [abs_le]
    constructor <;> omega
  intro n
  by_contra ne
  have nonzero : 1 ≤ |e n| := by
    have nz : e n ≠ 0 := sub_ne_zero.mpr ne
    have := abs_pos.mpr nz
    omega
  have explicit (t : ℕ) : |e (n+t)| = (2:ℤ)^t * |e n| := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show n+(t+1)=(n+t)+1 by omega,evolve,abs_mul,ih,pow_succ]
      norm_num
      ring
  obtain ⟨t,beats⟩ := exponential_overtakes (8*(N+n+2*k)) 8
  have beatsZ : 8*((N:ℤ)+n+2*k)+8*t < (2:ℤ)^t := by exact_mod_cast beats
  have up := bound (n+t)
  rw [explicit] at up
  push_cast at up
  have low := mul_le_mul_of_nonneg_left nonzero (show 0 ≤ (2:ℤ)^t by positivity)
  nlinarith only [up,low,beatsZ]

/-- A periodic choice word would produce a strictly shorter period on a tail. -/
private theorem shorter_period {N k : ℕ} {j c : ℕ → ℤ}
    (hk : 0 < k) (bj : ∀ n, 0 ≤ j n ∧ j n ≤ 2*((N:ℤ)+n))
    (bc : ∀ n, c n=1 ∨ c n=2)
    (step : ∀ n : ℕ, j (n+1) = -2*j n+c n*(2*((N:ℤ)+n)+1)-2)
    (per : ∀ n, c (n+k)=c n) :
    ∃ d i : ℕ, 0 < d ∧ d < k ∧ ∀ n, c (i+n+d)=c (i+n) := by
  let D := fun n => j (n+k)-j n
  have pd (n : ℕ) : D (n+k)=D n := difference_periodic bj step per n
  have ds (n : ℕ) : D (n+1) = -2*D n+2*(k:ℤ)*c n := by
    dsimp [D]
    rw [show n+1+k=(n+k)+1 by omega,step (n+k),step n,per n]
    push_cast
    ring
  have translate (n t : ℕ) : D (n+t*k)=D n := by
    induction t with
    | zero => simp
    | succ t h =>
      rw [Nat.succ_mul,Nat.add_assoc n (t*k) k |>.symm,pd,h]
  have line (n t : ℕ) : j (n+t*k)=j n+(t:ℤ)*D n := by
    induction t with
    | zero => simp
    | succ t h =>
      have z := translate n t
      change j (n+t*k+k)-j (n+t*k)=D n at z
      rw [Nat.succ_mul,← Nat.add_assoc]
      push_cast
      linarith
  have slopes (n : ℕ) : 0 ≤ D n ∧ D n ≤ 2*(k:ℤ) := by
    constructor
    · apply nonnegative_slope (a := j n)
      intro t
      rw [← line]
      exact (bj _).1
    · have h : 0 ≤ 2*(k:ℤ)-D n := by
        apply nonnegative_slope (a := 2*((N:ℤ)+n)-j n)
        intro t
        have u := (bj (n+t*k)).2
        rw [line] at u
        push_cast at u
        linarith only [u]
      omega
  have zero_pair {n : ℕ} (z : D n = 0) :
      D (n+2) = 0 ∧ j (n+2) = 4*j n+6 := by
    have b1 := slopes (n+1)
    have b2 := slopes (n+2)
    have v0 := ds n
    have v1 := ds (n+1)
    change D (n+2) = _ at v1
    have c0 : c n = 1 := by
      rcases bc n with h|h
      · exact h
      · rw [h,z] at v0
        omega
    have c1 : c (n+1) = 2 := by
      rcases bc (n+1) with h|h
      · rw [c0,z] at v0
        rw [h] at v1
        omega
      · exact h
    rw [c0,z] at v0
    rw [c1] at v1
    constructor
    · omega
    · rw [show n+2=(n+1)+1 by omega,step (n+1),step n,c0,c1]
      push_cast
      ring
  have nz (n : ℕ) : D n ≠ 0 := by
    intro z
    have grow (t : ℕ) : D (n+2*t)=0 ∧ j n+(t:ℤ) ≤ j (n+2*t) := by
      induction t with
      | zero => simpa using z
      | succ t h =>
        obtain ⟨zz,jj⟩ := zero_pair h.1
        rw [Nat.mul_succ,← Nat.add_assoc]
        refine ⟨zz,?_⟩
        have jb := (bj (n+2*t)).1
        push_cast
        omega
    have twice := line n 2
    rw [z] at twice
    have last := (grow k).2
    omega
  have interior (n : ℕ) : 0 < D n ∧ D n < 2*(k:ℤ) := by
    have low := slopes n
    refine ⟨lt_of_le_of_ne low.1 (nz n).symm,?_⟩
    by_contra! h
    have b := slopes (n+1)
    have z := nz (n+1)
    have v := ds n
    rcases bc n with eq|eq <;> rw [eq] at v <;> omega
  have evenD (n : ℕ) : Even (D n) := by
    have u : n+k=n+(k-1)+1 := by omega
    rw [← pd n,u,ds]
    exact ⟨-D (n+(k-1))+(k:ℤ)*c (n+(k-1)),by ring⟩
  have same {a b : ℕ} (e : D a=D b) : c a=c b ∧ D (a+1)=D (b+1) := by
    have da := ds a
    have db := ds b
    have ia := interior (a+1)
    have ib := interior (b+1)
    rcases bc a with ha|ha <;> rcases bc b with hb|hb <;>
      rw [ha] at da <;> rw [hb] at db <;> rw [ha,hb] <;>
      constructor <;> omega
  let color (i : Fin k) : Fin (k-1) := ⟨(D i.val).toNat/2-1,by
    obtain ⟨r,hr⟩ := evenD i.val
    have ints := interior i.val
    omega⟩
  have cards : Fintype.card (Fin (k-1)) < Fintype.card (Fin k) := by simp; omega
  obtain ⟨i,jj,ij,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt color cards
  have deq : D i.val=D jj.val := by
    have e := congrArg Fin.val eq
    change (D i.val).toNat/2-1=(D jj.val).toNat/2-1 at e
    obtain ⟨u,hu⟩ := evenD i.val
    obtain ⟨v,hv⟩ := evenD jj.val
    have ii := interior i.val
    have ijj := interior jj.val
    omega
  have make {a b : ℕ} (ab : a < b) (bk : b < k) (e : D a=D b) :
      ∃ d i : ℕ, 0 < d ∧ d < k ∧ ∀ n, c (i+n+d)=c (i+n) := by
    refine ⟨b-a,a,by omega,by omega,?_⟩
    have allD (t : ℕ) : D (a+t)=D (b+t) := by
      induction t with
      | zero => simpa using e
      | succ t ih => exact (same ih).2
    intro n
    rw [show a+n+(b-a)=b+n by omega]
    exact (same (allD n)).1.symm
  rcases lt_or_gt_of_ne ij with lt | gt
  · exact make lt jj.isLt deq
  · exact make gt i.isLt deq.symm

/-- A surviving ROLI trajectory cannot eventually repeat its sequence of
left and right choices, for any starting row or period. -/
theorem no_eventual_period {N : ℕ} {j c : ℕ → ℤ}
    (bj : ∀ n, 0 ≤ j n ∧ j n ≤ 2*((N:ℤ)+n))
    (bc : ∀ n, c n=1 ∨ c n=2)
    (step : ∀ n : ℕ, j (n+1) = -2*j n+c n*(2*((N:ℤ)+n)+1)-2) :
    ¬ ∃ k : ℕ, 0 < k ∧ ∃ i : ℕ, ∀ n, c (i+n+k)=c (i+n) := by
  classical
  intro hex
  let k := Nat.find hex
  obtain ⟨hk,i,rep⟩ := Nat.find_spec hex
  change 0 < k at hk
  change ∀ n, c (i+n+k)=c (i+n) at rep
  have b' (n : ℕ) : 0 ≤ j (i+n) ∧ j (i+n) ≤ 2*(((N+i:ℕ):ℤ)+n) := by
    simpa [Nat.cast_add,add_assoc] using bj (i+n)
  have s' (n : ℕ) : j (i+(n+1)) =
      -2*j (i+n)+c (i+n)*(2*(((N+i:ℕ):ℤ)+n)+1)-2 := by
    simpa [Nat.cast_add,add_assoc] using step (i+n)
  obtain ⟨d,a,hd,lt,newper⟩ :=
    shorter_period (j := fun n => j (i+n)) (c := fun n => c (i+n))
      hk b' (fun n => bc _) s' (fun n => by simpa [Nat.add_assoc] using rep n)
  apply Nat.find_min hex lt
  exact ⟨hd,i+a,fun n => by simpa [Nat.add_assoc] using newper n⟩

end ROLITrajectories

namespace ROLITrajectories
open OMA.S_oeis_a356377

/-- The forward column map on the active window. At the expelled column
`j=n` it gives a formal continuation rather than the old label. -/
def nextColumn (n j : ℕ) : ℕ :=
  if j<n then 2*(n-j)-1 else 2*(2*n-j)

def trajectory (N i : ℕ) : ℕ → ℕ
  | 0 => i
  | t+1 => nextColumn (N+t) (trajectory N i t)

def side (N i t : ℕ) : ℤ := if trajectory N i t < N+t then 1 else 2

theorem carry {n i : ℕ} (within : i ≤ 2*n) (live : i ≠ n) :
    row (n+1) (nextColumn n i) = row n i := by
  by_cases left : i<n
  · have win : 2*(n-i)-1 < 2*n := by omega
    have odd : (2*(n-i)-1)%2 ≠ 0 := by omega
    rw [nextColumn,if_pos left,row,if_pos win,if_neg odd]
    simp only [pick, Bool.false_eq_true, if_true, if_false]
    congr 1
    omega
  · have win : 2*(2*n-i) < 2*n := by omega
    have even : (2*(2*n-i))%2=0 := by omega
    rw [nextColumn,if_neg left,row,if_pos win,if_pos even]
    simp only [pick, Bool.false_eq_true, if_true, if_false]
    congr 1
    omega

theorem within_window {N i : ℕ} (hi : i ≤ 2*N) (t : ℕ) :
    trajectory N i t ≤ 2*(N+t) := by
  induction t with
  | zero => simpa [trajectory] using hi
  | succ t ih =>
    simp only [trajectory,nextColumn]
    split <;> omega

theorem retains_label {N i : ℕ} (hi : i ≤ 2*N)
    (live : ∀ t, trajectory N i t ≠ N+t) (t : ℕ) :
    row (N+t) (trajectory N i t) = row N i := by
  induction t with
  | zero => simp [trajectory]
  | succ t ih => exact (carry (within_window hi t) (live t)).trans ih

/-- The actual column recurrence supplies the linearly bounded integral
orbit in the nonperiodicity theorem. -/
theorem trajectory_sides_aperiodic {N i : ℕ} (hi : i ≤ 2*N) :
    ¬ ∃ k : ℕ, 0 < k ∧ ∃ a : ℕ, ∀ t, side N i (a+t+k)=side N i (a+t) := by
  apply no_eventual_period (N := N) (j := fun t => (trajectory N i t : ℤ))
  · intro n
    exact ⟨by positivity,by exact_mod_cast within_window hi n⟩
  · intro n
    unfold side
    split <;> simp
  · intro n
    have win := within_window hi n
    simp only [trajectory,nextColumn,side]
    split <;> omega

private theorem tail_value (n i : ℕ) (h : 2*n ≤ i+2) : row n i=i+n+1 := by
  induction n generalizing i with
  | zero => simp [row]
  | succ n ih =>
    rw [row,if_neg (by omega),ih (i+1) (by omega)]
    omega

private theorem fresh_seed {N u : ℕ} (hn : 4 ≤ N) (hu : u ≤ 2) :
    row N (2*u)=3*N-(u+2) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  rw [row,if_pos (by omega),if_pos (by omega)]
  simp only [pick, Bool.false_eq_true, if_true, if_false]
  rw [tail_value n _ (by omega)]
  omega

theorem accelerate {n i : ℕ} (h : 2*i+2<n) :
    row (n+2) (4*i+6)=row n i := by
  let y := 2*(n-i)-1
  have lt : i<n := by omega
  have gt : n+1<y := by dsimp [y]; omega
  have byy : y ≤ 2*(n+1) := by dsimp [y]; omega
  have first := carry (show i≤2*n by omega) (show i≠n by omega)
  rw [nextColumn,if_pos lt] at first
  have second := carry byy gt.ne'
  rw [nextColumn,if_neg (by omega)] at second
  have pos : 2*(2*(n+1)-y)=4*i+6 := by dsimp [y]; omega
  rw [pos] at second
  exact second.trans first

def accelerated (i : ℕ) : ℕ → ℕ
  | 0 => i
  | t+1 => 4*accelerated i t+6

theorem accelerated_formula (i t : ℕ) : accelerated i t+2=(i+2)*4^t := by
  induction t with
  | zero => simp [accelerated]
  | succ t ih =>
    rw [accelerated,pow_succ,← Nat.mul_assoc,← ih]
    ring

private theorem grow (i t : ℕ) : i+6*t ≤ accelerated i t := by
  induction t with
  | zero => simp [accelerated]
  | succ t ih => rw [accelerated]; omega

private theorem fast_trace {N i t : ℕ} (h : accelerated i t ≤ N+2*t) :
    row (N+2*t) (accelerated i t)=row N i := by
  induction t with
  | zero => simp [accelerated]
  | succ t ih =>
    rw [accelerated] at h ⊢
    rw [show N+2*(t+1)=N+2*t+2 by omega,accelerate (by omega),ih (by omega)]

/-- Three starting columns and two ways of reaching the diagonal give six
explicit families. Here `x+2=(2u+2)4^t`. -/
theorem six_diagonal_families (u t : ℕ) (hu : u ≤ 2) (ht : 0<t) :
    let x := accelerated (2*u) t
    d x = 3*(x-2*t)-(u+2) ∧ d (2*x+3) = 3*(2*x+2-2*t)-(u+2) := by
  let x := accelerated (2*u) t
  change d x = _ ∧ d (2*x+3) = _
  have low : 2*u+6*t ≤ x := grow _ _
  have evenHit := fast_trace (N := x-2*t) (i := 2*u) (t := t)
    (show x ≤ x-2*t+2*t by omega)
  have oddHit := fast_trace (N := 2*x+2-2*t) (i := 2*u) (t := t)
    (show x ≤ 2*x+2-2*t+2*t by omega)
  rw [show x-2*t+2*t=x by omega] at evenHit
  rw [show 2*x+2-2*t+2*t=2*x+2 by omega] at oddHit
  have last := carry (n := 2*x+2) (i := x) (by omega) (by omega)
  rw [nextColumn,if_pos (by omega),show 2*(2*x+2-x)-1=2*x+3 by omega] at last
  exact ⟨evenHit.trans (fresh_seed (by omega) hu),
    (last.trans oddHit).trans (fresh_seed (by omega) hu)⟩

end ROLITrajectories

#print axioms ROLITrajectories.trajectory_sides_aperiodic
#print axioms ROLITrajectories.retains_label
#print axioms ROLITrajectories.accelerated_formula
#print axioms ROLITrajectories.six_diagonal_families
