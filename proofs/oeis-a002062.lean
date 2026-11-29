import OMAStatements.S_oeis_a002062

-- The Lucas sequence is the sum of the two neighboring Fibonacci terms.
open OMA.S_oeis_a002062

private lemma lucas_succ (n : ℕ) : lucas (n + 1) = Nat.fib (n + 2) + Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n hn hm =>
    change lucas (n + 2) + lucas (n + 1) = Nat.fib (n + 4) + Nat.fib (n + 2)
    rw [hm, hn, Nat.fib_add_two (n := n + 2), Nat.fib_add_two (n := n)]
    ac_rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a002062.main := by
  intro n
  simp only [A002062, A006355, A066982, lucas_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [show Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) from Nat.fib_add_two]
  push_cast
  ring
