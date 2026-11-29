import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H2_R1

/-! Compare the valuations of the common power via two uses of lifting the exponent.
A deep supplier either has exponent divisible by the receiving prime or faces a
prime-square condition on its Fermat quotient. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H2_R1_H1_R1

open Finset
open scoped Classical

/-- A deep plus-power valuation separates into a Fermat quotient and the
valuation of the exponent. -/
theorem deep_donor_valuation {p z g : ℕ} (pz : z.Prime) (zmin : 2 < z)
    (pmin : 1 < p) (gp : 0 < g) (hit : z ∣ p^g + 1) :
    (p^g + 1).factorization z = (p^(z-1)-1).factorization z + g.factorization z := by
  have : Fact z.Prime := ⟨pz⟩
  have odd := pz.odd_of_ne_two (by omega)
  have unit : ¬z ∣ p := fun h =>
    pz.not_dvd_one ((Nat.dvd_add_iff_right (h.trans (dvd_pow_self p gp.ne'))).mpr hit)
  have more : 1 < p^g := one_lt_pow₀ pmin gp.ne'
  have away : ¬z ∣ p^g - 1 := by
    intro h
    have sub : (p^g + 1) - (p^g - 1) = 2 := by omega
    exact (not_le_of_gt zmin) (Nat.le_of_dvd (by decide : 0 < 2) (sub ▸ Nat.dvd_sub hit h))
  have product : (p^g)^2 - 1 = (p^g + 1) * (p^g - 1) := by
    simpa only [one_pow] using Nat.pow_two_sub_pow_two (p^g) 1
  have start : z ∣ (p^g)^2 - 1 := by rw [product]; exact hit.mul_right _
  let k := (z-1)/2
  have kp : 0 < k := by dsimp only [k]; omega
  have kz : k < z := by dsimp only [k]; omega
  have even : 2*k = z-1 := by obtain ⟨t, ht⟩ := odd; dsimp only [k]; omega
  have small : ¬z ∣ k := fun h => (not_le_of_gt kz) (Nat.le_of_dvd kp h)
  have other : z ∣ p^(z-1) - 1 := Nat.dvd_of_mod_eq_zero
    (Nat.pow_card_sub_one_sub_one_mod_card pz (pz.coprime_iff_not_dvd.mpr unit).symm)
  have L := padicValNat.pow_sub_pow odd (y := 1) (x := (p^g)^2)
    (one_lt_pow₀ more (by decide)) start
    (fun h => unit (pz.dvd_of_dvd_pow (pz.dvd_of_dvd_pow h))) kp.ne'
  have R := padicValNat.pow_sub_pow odd (y := 1) (x := p^(z-1))
    (one_lt_pow₀ pmin (by omega)) other (fun h => unit (pz.dvd_of_dvd_pow h)) gp.ne'
  simp only [one_pow, ← Nat.factorization_def _ pz] at L R
  rw [product, Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd away, Nat.factorization_eq_zero_of_not_dvd small,
    add_zero, add_zero] at L
  rw [← pow_mul, even, ← pow_mul] at L
  rw [← pow_mul, Nat.mul_comm (z-1) g] at R
  exact L.symm.trans R

/-- A base with a vanished Fermat quotient cannot be a nontrivial short
power of a base with a nonvanishing quotient modulo the prime squared. -/
theorem excludes_short_binary_residue {p z i : ℕ} (pz : z.Prime) (zmin : 2 < z)
    (pmin : 1 < p) (hi : 0 < i) (iz : i < z)
    (binary : (2^(z-1)-1).factorization z = 1) (lift : z^2 ∣ p^(z-1)-1) :
    ¬p ≡ 2^i [MOD z^2] := by
  have : Fact z.Prime := ⟨pz⟩
  have odd := pz.odd_of_ne_two (by omega)
  have dz : z ∣ 2^(z-1)-1 := Nat.dvd_of_factorization_pos (by omega)
  have un : ¬z ∣ (2:ℕ)^(z-1) := fun h =>
    (not_le_of_gt zmin) (Nat.le_of_dvd (by decide : 0 < 2) (pz.dvd_of_dvd_pow h))
  have powerOne : 1 < (2:ℕ)^(z-1) := one_lt_pow₀ (by decide) (by omega)
  have vi : i.factorization z = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (not_le_of_gt iz) (Nat.le_of_dvd hi h))
  have lte := padicValNat.pow_sub_pow odd (y := 1) powerOne dz un hi.ne'
  simp only [one_pow, ← Nat.factorization_def _ pz, binary, vi, add_zero] at lte
  have eq : ((2^i)^(z-1)-1).factorization z = 1 := by
    rw [← pow_mul, Nat.mul_comm i, pow_mul]
    exact lte
  intro compat
  have plen : 1 ≤ p^(z-1) := (one_lt_pow₀ pmin (by omega)).le
  have blen : 1 < ((2:ℕ)^i)^(z-1) :=
    one_lt_pow₀ (one_lt_pow₀ (by decide) hi.ne') (by omega)
  have hmod : 1 ≡ p^(z-1) [MOD z^2] := (Nat.modEq_iff_dvd' plen).mpr lift
  have cross := hmod.trans (compat.pow (z-1))
  have div := (Nat.modEq_iff_dvd' blen.le).mp cross
  have bad := (pz.pow_dvd_iff_le_factorization (Nat.sub_ne_zero_of_lt blen)).mp div
  omega

/-- The receiving prime divides the supplier exponent. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬Squarefree (n / 2^padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) →
    (∀ r∈S, 128≤r ∧ S.card+3≤r) →
    ∏ r∈S, (((r:ℚ)+1)/((r:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097 →
    let a := padicValNat 2 n
    let F := fun r : ℕ => 1+r^n.factorization r
    4≤a → 4∣a → ordCompl[2] a=1 → n.factorization 3=1 →
    a+1=∑ p∈n.primeFactors.erase 2,(F p).factorization 2 → 64≤a →
    (∀ r∈S, 6299+2101*S.card≤4*r ∧ 2100≤r) →
    ∀ z∈S, z.Prime → 137≤z → z%24=17 → z∣2^a+1 → 2*a∣z-1 →
    Even (n.factorization z) → (F z).factorization 2=1 → 2*a+1≤z →
    n.factorization z=1+∑ p∈n.primeFactors.erase 2,(F p).factorization z →
    (2^a+1).factorization z=1 →
    ∀ p∈S, p≠z →
    let g := n.factorization p
    let b := Nat.gcd a g
    let X := 2^(a/b)
    let Y := p^(g/b)
    let w := (F p).factorization z
    2≤w → w<n.factorization z → 4≤n.factorization z →
    (∃ j < 2*b, Odd j ∧ Y ≡ X^j [MOD z] ∧
      (∀ i < 2*b, Y ≡ X^i [MOD z] → i=j) ∧
      (∀ h : ℕ, ((X^(j*z^h))^b+1).factorization z=h+1 ∧
        (h+1≤w ↔ Y ≡ X^(j*z^h) [MOD z^(h+1)])) ∧ ¬Y ≡ X^j [MOD z^2]) →
    (2^(z-1)-1).factorization z = 1 →
    w = (p^(z-1)-1).factorization z + g.factorization z →
    z ∣ g → 2*a+1≤g → p^(2*a+1) ∣ n → a≤A

/-- The supplier base satisfies a Fermat congruence modulo the receiving prime squared. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬Squarefree (n / 2^padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) →
    (∀ r∈S, 128≤r ∧ S.card+3≤r) →
    ∏ r∈S, (((r:ℚ)+1)/((r:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097 →
    let a := padicValNat 2 n
    let F := fun r : ℕ => 1+r^n.factorization r
    4≤a → 4∣a → ordCompl[2] a=1 → n.factorization 3=1 →
    a+1=∑ p∈n.primeFactors.erase 2,(F p).factorization 2 → 64≤a →
    (∀ r∈S, 6299+2101*S.card≤4*r ∧ 2100≤r) →
    ∀ z∈S, z.Prime → 137≤z → z%24=17 → z∣2^a+1 → 2*a∣z-1 →
    Even (n.factorization z) → (F z).factorization 2=1 → 2*a+1≤z →
    n.factorization z=1+∑ p∈n.primeFactors.erase 2,(F p).factorization z →
    (2^a+1).factorization z=1 →
    ∀ p∈S, p≠z →
    let g := n.factorization p
    let b := Nat.gcd a g
    let X := 2^(a/b)
    let Y := p^(g/b)
    let w := (F p).factorization z
    2≤w → w<n.factorization z → 4≤n.factorization z →
    (∃ j < 2*b, Odd j ∧ Y ≡ X^j [MOD z] ∧
      (∀ i < 2*b, Y ≡ X^i [MOD z] → i=j) ∧
      (∀ h : ℕ, ((X^(j*z^h))^b+1).factorization z=h+1 ∧
        (h+1≤w ↔ Y ≡ X^(j*z^h) [MOD z^(h+1)])) ∧ ¬Y ≡ X^j [MOD z^2]) →
    (2^(z-1)-1).factorization z = 1 →
    w = (p^(z-1)-1).factorization z + g.factorization z →
    ¬z ∣ g → z^2 ∣ p^(z-1)-1 →
    (∀ i : ℕ, (0 < i) → (i < z) → ¬ (p ≡ 2^i [MOD z^2])) → a≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H2_R1.H1 := by
  intro high lifted
  obtain ⟨A, boundHigh⟩ := high
  obtain ⟨B, boundLifted⟩ := lifted
  refine ⟨max A B, ?_⟩
  intro n hn ns S exactS minS prodS
  dsimp only
  intro a4 four pure three binary a64 strong z zS pz zmin modz seedD period evenZ parityZ
    room ledger once p pS different hw below fourZ chart
  obtain ⟨pp, _, psq⟩ := (exactS p).mp pS
  have g2 := (pp.pow_dvd_iff_le_factorization hn.2.ne').mp psq
  let a := padicValNat 2 n
  let g := n.factorization p
  have gp : 0 < g := lt_of_lt_of_le (by decide : 0 < 2) g2
  have hw' : 2 ≤ (p^g + 1).factorization z := by
    simpa only [g, Nat.add_comm 1] using hw
  have hit := (pz.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mpr
    (show 1 ≤ (p^g + 1).factorization z by omega)
  have identity := deep_donor_valuation pz (by omega) pp.one_lt gp hit
  have incoming : (1+p^g).factorization z =
      (p^(z-1)-1).factorization z + g.factorization z := by
    simpa only [Nat.add_comm 1] using identity
  have apos : 0 < a := lt_of_lt_of_le (by decide : 0 < 4) a4
  have small : ¬z ∣ a := fun hz =>
    (show a < z by exact (show a < 2*a+1 by omega).trans_le room).not_ge (Nat.le_of_dvd apos hz)
  have binaryVal := deep_donor_valuation pz (by omega) (by decide : 1 < 2) apos seedD
  rw [Nat.factorization_eq_zero_of_not_dvd small, add_zero, once] at binaryVal
  by_cases divides : z ∣ g
  · have large : 2*a+1 ≤ g := room.trans (Nat.le_of_dvd gp divides)
    have thick : p^(2*a+1) ∣ n := (pp.pow_dvd_iff_le_factorization hn.2.ne').mpr large
    exact (boundHigh n hn ns S exactS minS prodS a4 four pure three binary a64 strong
      z zS pz zmin modz seedD period evenZ parityZ room ledger once p pS different
      hw below fourZ chart binaryVal.symm incoming divides large thick).trans (le_max_left A B)
  · have short : 2 ≤ (p^(z-1)-1).factorization z := by
      rw [Nat.factorization_eq_zero_of_not_dvd divides, add_zero] at identity
      exact identity ▸ hw'
    have ne : p^(z-1)-1 ≠ 0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ pp.one_lt (by omega))
    have square : z^2 ∣ p^(z-1)-1 := (pz.pow_dvd_iff_le_factorization ne).mpr short
    exact (boundLifted n hn ns S exactS minS prodS a4 four pure three binary a64 strong
      z zS pz zmin modz seedD period evenZ parityZ room ledger once p pS different
      hw below fourZ chart binaryVal.symm incoming divides square
      (fun i hi iz => excludes_short_binary_residue pz (by omega) pp.one_lt hi iz binaryVal.symm square)).trans
      (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H2_R1_H1_R1
