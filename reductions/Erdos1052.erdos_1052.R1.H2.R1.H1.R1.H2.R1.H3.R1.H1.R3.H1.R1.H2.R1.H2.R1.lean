import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H1_R1_H2_R1
import Mathlib.Data.List.Chain

/-!
# A larger finite sieve for the odd repeated-five exponent

For the sole repeated odd prime 5, a simple factor of the binary seed with
residue 2 modulo 3 conflicts with the existing supply of 3. This removes every
even binary exponent divisible by 4, including the large 2-adic layers.

The finite table extends the seed-factor method of the accepted parent
(PR #80332). Each row has a prime divisor of 5^p + 1, followed by primes
which divide their predecessors plus 1. The last prime supplies a second 3.
The new table separately covers chains up to four primes and checks the seed
divisors with the parent's base-16 modular-power method.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H1_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts exists_prime_mod3 one_add_pow_dvd_of_odd_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 setup mod_of_dvd_odd)
open Classical (choose choose_spec)

private theorem three_seed {e : ℕ} (ho : Odd e) : 3 ∣ 1 + (5 : ℕ)^e :=
  (by decide : (3 : ℕ) ∣ 1+5).trans
    (by simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow (1 : ℕ) 5)

private theorem even_binary_residue {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (onlyFive : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (oddExp : Odd (n.factorization 5)) (evenA : Even (padicValNat 2 n)) :
    padicValNat 2 n % 4 = 2 := by
  by_contra hr
  have h4 : 4 ∣ padicValNat 2 n := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have h2 := Nat.even_iff.mp evenA
    omega
  obtain ⟨d, hd⟩ := h4
  have ha : 0 < padicValNat 2 n :=
    Nat.pos_of_ne_zero ((dvd_iff_padicValNat_ne_zero perfect.2.ne').mp
      (two_dvd_of_isUnitaryPerfect perfect))
  have mod_seed {m : ℕ} (hm : 1 < m) (base : (2 : ℕ)^4 % m = 1) :
      ((2 : ℕ)^(padicValNat 2 n) + 1) % m = 2 % m := by
    rw [hd, pow_mul, Nat.add_mod, Nat.pow_mod (2^4) d, base, one_pow]
    simp only [Nat.mod_eq_of_lt hm]
  have h3 : ((2 : ℕ)^(padicValNat 2 n) + 1) % 3 = 2 := mod_seed (by decide) (by decide)
  have h5 : ((2 : ℕ)^(padicValNat 2 n) + 1) % 5 = 2 := mod_seed (by decide) (by decide)
  have h2 : ((2 : ℕ)^(padicValNat 2 n) + 1) % 2 = 1 := by
    rw [Nat.add_mod, Nat.pow_mod 2 _ 2]
    norm_num [zero_pow ha.ne']
  obtain ⟨r, rp, rdvd, r3⟩ := exists_prime_mod3 _ h3
  have r2 : r ≠ 2 := by
    intro e
    rw [e] at rdvd
    exact (by decide : 1 ≠ 0) (h2.symm.trans (Nat.mod_eq_zero_of_dvd rdvd))
  have r5 : r ≠ 5 := by
    intro e
    rw [e] at rdvd
    exact (by decide : 2 ≠ 0) (h5.symm.trans (Nat.mod_eq_zero_of_dvd rdvd))
  obtain ⟨hS,_,balance⟩ := setup perfect onlyFive
  obtain ⟨_,binary,_,_,_,_,_,disjoint⟩ := facts hS (hK5 (n.factorization 5)) balance
  exact disjoint 3 Nat.prime_three (by decide) (by decide) (three_seed oddExp) r
    (binary r rp r2 (by simpa using r5) rdvd) (by omega)

private theorem seed_chain_exclusion {n p q : ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n)
    (onlyFive : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 5)
    (oddExp : Odd (n.factorization 5)) (qs : List ℕ)
    (root : q ∣ 1 + (5 : ℕ)^p)
    (chain : (q::qs).IsChain (fun a b => b ∣ a+1))
    (prime : ∀ r ∈ q::qs, r.Prime ∧ r ≠ 2 ∧ r ≠ 5)
    (last : (q::qs).getLastD 0 % 3 = 2) :
    ¬ p ∣ n.factorization 5 := by
  intro hd
  obtain ⟨hS,_,balance⟩ := setup perfect onlyFive
  obtain ⟨step,_,_,_,_,_,seed,disjoint⟩ := facts hS (hK5 (n.factorization 5)) balance
  let S := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
  have lift : 1+(5 : ℕ)^p ∣ 1+5^n.factorization 5 :=
    one_add_pow_dvd_of_odd_mul (mod_of_dvd_odd hd (Nat.odd_iff.mp oddExp))
  have seed_mem : q ∈ S := by
    obtain ⟨hq,hq2,hq5⟩ := prime q (by simp)
    exact seed q hq hq2 (by simpa using hq5) (root.trans lift)
  have chain_mem (r : ℕ) (rs : List ℕ) (hr : r ∈ S)
      (rel : (r::rs).IsChain (fun a b => b ∣ a+1))
      (primes : ∀ s ∈ r::rs, s.Prime ∧ s ≠ 2 ∧ s ≠ 5) :
      (r::rs).getLastD 0 ∈ S := by
    induction rs generalizing r with
    | nil => simpa using hr
    | cons s rs ih =>
      obtain ⟨hs,hst⟩ := List.isChain_cons_cons.mp rel
      obtain ⟨hsp,hs2,hs5⟩ := primes s (by simp)
      have hm := step s hsp hs2 (by simpa using hs5) r hr hs
      exact ih s hm hst (fun t ht => primes t (List.mem_cons_of_mem r ht))
  exact disjoint 3 Nat.prime_three (by decide) (by decide) (three_seed oddExp) _
    (chain_mem q qs seed_mem chain prime) (by omega)


private theorem modPowerData : ∃ power : ℕ → ℕ → ℕ → ℕ → ℕ,
    power = (fun m => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % m)
      (fun _ rec a e => (rec a (e/16))^16 * a^(e%16) % m)) := ⟨_,rfl⟩

private theorem modPower_zero (m a e : ℕ) :
    choose modPowerData m 0 a e = 1 % m := by
  rw [choose_spec modPowerData]
  rfl

private theorem modPower_succ (m f a e : ℕ) :
    choose modPowerData m (f+1) a e =
      (choose modPowerData m f a (e/16))^16 * a^(e%16) % m := by
  rw [choose_spec modPowerData]

private theorem modPower_eq (m : ℕ) : ∀ f a e : ℕ, e < 16^f →
    choose modPowerData m f a e = a ^ e % m
  | 0, a, e, h => by
    have he : e = 0 := by simpa using h
    rw [modPower_zero, he, pow_zero]
  | f+1, a, e, h => by
    have hlt : e/16 < 16^f := by
      rw [pow_succ] at h
      omega
    rw [modPower_succ, modPower_eq m f a (e/16) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 16, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

private theorem divides_shift {q p : ℕ} (hp : p < 16^4)
    (h : (choose modPowerData q 4 5 p + 1) % q = 0) :
    q ∣ 1 + (5 : ℕ)^p := by
  rw [modPower_eq _ _ _ _ hp] at h
  apply Nat.dvd_of_mod_eq_zero
  simpa only [Nat.add_comm 1, Nat.mod_add_mod] using h

private theorem chains_data : ∃ chains : List (ℕ × ℕ × List ℕ), chains =
    [(3019, 941929, [11]), (3037, 18223, [17]), (3061, 691787, []), (3067, 380309, []), (3169, 551407,
    [11]), (3181, 19087, [1193]), (3187, 146603, []), (3259, 195541, [97771, 24443]), (3271, 71963, []),
    (3307, 13229, []), (3319, 132761, []), (3343, 1076447, []), (3457, 13829, []), (3463, 124669, [137]),
    (3541, 3477263, []), (3547, 21283, [17]), (3583, 9179647, [17929, 11]), (3613, 57809, []), (3631,
    21787, [419]), (3637, 14549, []), (3673, 521567, []), (3697, 147881, []), (3727, 6037741, [29]), (3769,
    67843, [2423]), (3793, 60689, []), (3823, 588743, []), (3847, 2100463, [43, 11]), (3889, 233341, [17]),
    (3907, 15629, []), (3943, 1324849, [26497, 13249, 53]), (4021, 160841, []), (4027, 185243, []), (4153,
    91367, []), (4231, 169241, []), (4297, 77347, [317]), (4363, 95987, []), (4423, 70769, []), (4441,
    26647, [3331, 17]), (4507, 261407, []), (4561, 127709, []), (4591, 2139407, []), (4651, 865087,
    [1931]), (4903, 107867, []), (4957, 416389, [3203]), (4987, 19949, []), (4993, 79889, []), (5167,
    3337883, []), (5197, 20789, []), (5209, 7052987, []), (5281, 2122963, [530741]), (5347, 32083, [617]),
    (5407, 32443, [8111]), (5419, 65029, [929]), (5431, 553963, [197]), (5479, 975263, []), (5503, 121067,
    []), (5527, 22109, []), (5581, 33487, [23]), (5641, 3079987, [769997]), (5653, 644443, [2207]), (5689,
    989887, [15467]), (5821, 3376181, []), (5923, 1066141, [11]), (6007, 24029, []), (6163, 6495803, []),
    (6211, 173909, []), (6229, 622901, []), (6247, 24989, []), (6277, 251081, []), (6337, 494287, [30893]),
    (6361, 38167, [367, 23]), (6367, 25469, []), (6397, 25589, []), (6529, 221987, []), (6547, 26189, []),
    (6553, 104849, []), (6571, 315409, [31541]), (6577, 381467, []), (6679, 120223, [17]), (6781, 813721,
    [17]), (6871, 41227, [11]), (6883, 2629307, []), (6907, 41443, [797]), (6997, 41983, [41]), (7027,
    28109, []), (7057, 846841, [43, 11]), (7129, 85549, [29]), (7177, 43063, [769, 11]), (7207, 2450381,
    []), (7213, 1110803, []), (7219, 2165701, [11]), (7321, 336767, []), (7393, 709729, [10139]), (7477,
    4172167, [11]), (7489, 254627, []), (7561, 499027, [1709]), (7573, 121169, []), (7591, 2899763, []),
    (7669, 2285363, []), (7753, 325627, [641]), (7789, 1495489, [17]), (7879, 614563, [153641]), (7933,
    269723, []), (8011, 336463, [17]), (8017, 32069, []), (8059, 5641301, []), (8089, 1407487, [2749, 11]),
    (8167, 49003, [12251]), (8221, 6593243, []), (8233, 790369, [1613]), (8287, 33149, []), (8293, 348307,
    [4583]), (8317, 1996081, [11]), (8389, 100669, [10067]), (8431, 50587, [12647]), (8443, 135089, []),
    (8461, 236909, []), (8521, 1261109, []), (8581, 51487, [1609, 23]), (8599, 1530623, []), (8629, 103549,
    [109, 11]), (8641, 708563, []), (8677, 4043483, []), (8713, 2282807, []), (8737, 34949, []), (8803,
    5598709, [43067]), (8887, 53323, [13331]), (8893, 355721, []), (9067, 54403, [29]), (9133, 383587,
    [17]), (9181, 1303703, []), (9199, 533543, []), (9319, 316847, []), (9349, 1047089, []), (9397, 37589,
    []), (9439, 490829, []), (9463, 719189, []), (9547, 38189, []), (9601, 7354367, []), (9697, 4829107,
    [3041]), (9781, 58687, [131]), (9829, 393161, []), (9901, 4752481, [4297, 307, 11]), (9907, 832189,
    [83219]), (9967, 5980201, [53])] := ⟨_,rfl⟩

private theorem chainTestData : ∃ test : (ℕ × ℕ × List ℕ) → Bool, test =
    (fun row =>
      let p := row.1
      let q := row.2.1
      let frame := q :: row.2.2
      decide (p < 16^4 ∧ 3000 < p ∧ p ≤ 10000 ∧ p % 6 = 1) &&
      @decide p.Prime (Nat.decidablePrime' p) &&
      ((choose modPowerData q 4 5 p + 1) % q == 0) &&
      decide (frame.IsChain (fun a b => b ∣ a+1)) &&
      frame.all (fun r => @decide r.Prime (Nat.decidablePrime' r) &&
        decide (r ≠ 2 ∧ r ≠ 5)) &&
      (frame.getLastD 0 % 3 == 2)) := ⟨_,rfl⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_chains :
    (choose chains_data).all (choose chainTestData) = true := by
  rw [choose_spec chains_data, choose_spec chainTestData, choose_spec modPowerData]
  decide +kernel

private theorem excluded_base {n p : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (onlyFive : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 5)
    (oddExp : Odd (n.factorization 5))
    (listed : p ∈ (choose chains_data).map Prod.fst) :
    ¬ p ∣ n.factorization 5 := by
  obtain ⟨⟨d,q,qs⟩,hrow,rfl⟩ := List.mem_map.mp listed
  have checked := List.all_eq_true.mp checked_chains _ hrow
  simp only [choose_spec chainTestData, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at checked
  obtain ⟨⟨⟨⟨⟨hsize,_⟩,hroot⟩,hchain⟩,hprimes⟩,hlast⟩ := checked
  refine seed_chain_exclusion perfect onlyFive oddExp qs
    (divides_shift hsize.1 hroot) hchain ?_ hlast
  intro r hr
  have hp := List.all_eq_true.mp hprimes r hr
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using hp


private theorem exclusion_keys : (choose chains_data).map Prod.fst =
    [3019, 3037, 3061, 3067, 3169, 3181, 3187, 3259, 3271, 3307, 3319, 3343, 3457, 3463, 3541, 3547, 3583,
      3613, 3631, 3637, 3673, 3697, 3727, 3769, 3793, 3823, 3847, 3889, 3907, 3943, 4021, 4027, 4153, 4231,
      4297, 4363, 4423, 4441, 4507, 4561, 4591, 4651, 4903, 4957, 4987, 4993, 5167, 5197, 5209, 5281, 5347,
      5407, 5419, 5431, 5479, 5503, 5527, 5581, 5641, 5653, 5689, 5821, 5923, 6007, 6163, 6211, 6229, 6247,
      6277, 6337, 6361, 6367, 6397, 6529, 6547, 6553, 6571, 6577, 6679, 6781, 6871, 6883, 6907, 6997, 7027,
      7057, 7129, 7177, 7207, 7213, 7219, 7321, 7393, 7477, 7489, 7561, 7573, 7591, 7669, 7753, 7789, 7879,
      7933, 8011, 8017, 8059, 8089, 8167, 8221, 8233, 8287, 8293, 8317, 8389, 8431, 8443, 8461, 8521, 8581,
      8599, 8629, 8641, 8677, 8713, 8737, 8803, 8887, 8893, 9067, 9133, 9181, 9199, 9319, 9349, 9397, 9439,
      9463, 9547, 9601, 9697, 9781, 9829, 9901, 9907, 9967] := by
  rw [choose_spec chains_data]
  rfl

/-- The surviving finite bases up to 10000. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) →
    (∃ p k : ℕ, p.Prime ∧ 3000 < p ∧ p ≤ 10000 ∧ p % 6 = 1 ∧ 0 < k ∧
      p^k = n.factorization 5 ∧ p ∉ ([3019, 3037, 3061, 3067, 3169, 3181, 3187, 3259, 3271, 3307, 3319, 3343, 3457, 3463, 3541, 3547, 3583,
      3613, 3631, 3637, 3673, 3697, 3727, 3769, 3793, 3823, 3847, 3889, 3907, 3943, 4021, 4027, 4153, 4231,
      4297, 4363, 4423, 4441, 4507, 4561, 4591, 4651, 4903, 4957, 4987, 4993, 5167, 5197, 5209, 5281, 5347,
      5407, 5419, 5431, 5479, 5503, 5527, 5581, 5641, 5653, 5689, 5821, 5923, 6007, 6163, 6211, 6229, 6247,
      6277, 6337, 6361, 6367, 6397, 6529, 6547, 6553, 6571, 6577, 6679, 6781, 6871, 6883, 6907, 6997, 7027,
      7057, 7129, 7177, 7207, 7213, 7219, 7321, 7393, 7477, 7489, 7561, 7573, 7591, 7669, 7753, 7789, 7879,
      7933, 8011, 8017, 8059, 8089, 8167, 8221, 8233, 8287, 8293, 8317, 8389, 8431, 8443, 8461, 8521, 8581,
      8599, 8629, 8641, 8677, 8713, 8737, 8803, 8887, 8893, 9067, 9133, 9181, 9199, 9319, 9349, 9397, 9439,
      9463, 9547, 9601, 9697, 9781, 9829, 9901, 9907, 9967] : List ℕ) ∧
    (∀ q (qs : List ℕ), q ∣ 1 + (5 : ℕ)^p →
      (q::qs).IsChain (fun r s => s ∣ r+1) →
      (∀ r ∈ q::qs, r.Prime ∧ r ≠ 2 ∧ r ≠ 5) →
      (q::qs).getLastD 0 % 3 ≠ 2)) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n ≤ A

/-- The remaining exponent-prime tail with the binary residue determined. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) →
    (∃ p k : ℕ, p.Prime ∧ 10000 < p ∧ p % 6 = 1 ∧ 0 < k ∧ p^k = n.factorization 5 ∧
    (∀ q (qs : List ℕ), q ∣ 1 + (5 : ℕ)^p →
      (q::qs).IsChain (fun r s => s ∣ r+1) →
      (∀ r ∈ q::qs, r.Prime ∧ r ≠ 2 ∧ r ≠ 5) →
      (q::qs).getLastD 0 % 3 ≠ 2)) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H1_R1_H2_R1.H2 := by
  rintro ⟨A,finite⟩ ⟨B,tail⟩
  refine ⟨max A B, ?_⟩
  rintro n perfect onlyFive ⟨p,k,hp,_,hp6,hk,he,hp3000⟩ evenA _
  have oddExp : Odd (n.factorization 5) := he ▸ (hp.odd_of_ne_two (by omega)).pow
  have residue := even_binary_residue perfect onlyFive oddExp evenA
  have baseDvd : p ∣ n.factorization 5 := he ▸ dvd_pow_self p hk.ne'
  have avoidChains (q : ℕ) (qs : List ℕ) (root : q ∣ 1 + (5 : ℕ)^p)
      (chain : (q::qs).IsChain (fun r s => s ∣ r+1))
      (primes : ∀ r ∈ q::qs, r.Prime ∧ r ≠ 2 ∧ r ≠ 5) :
      (q::qs).getLastD 0 % 3 ≠ 2 := fun last =>
    seed_chain_exclusion perfect onlyFive oddExp qs root chain primes last baseDvd
  by_cases hsmall : p ≤ 10000
  · have allowed : p ∉ ([3019, 3037, 3061, 3067, 3169, 3181, 3187, 3259, 3271, 3307, 3319, 3343, 3457, 3463, 3541, 3547, 3583,
      3613, 3631, 3637, 3673, 3697, 3727, 3769, 3793, 3823, 3847, 3889, 3907, 3943, 4021, 4027, 4153, 4231,
      4297, 4363, 4423, 4441, 4507, 4561, 4591, 4651, 4903, 4957, 4987, 4993, 5167, 5197, 5209, 5281, 5347,
      5407, 5419, 5431, 5479, 5503, 5527, 5581, 5641, 5653, 5689, 5821, 5923, 6007, 6163, 6211, 6229, 6247,
      6277, 6337, 6361, 6367, 6397, 6529, 6547, 6553, 6571, 6577, 6679, 6781, 6871, 6883, 6907, 6997, 7027,
      7057, 7129, 7177, 7207, 7213, 7219, 7321, 7393, 7477, 7489, 7561, 7573, 7591, 7669, 7753, 7789, 7879,
      7933, 8011, 8017, 8059, 8089, 8167, 8221, 8233, 8287, 8293, 8317, 8389, 8431, 8443, 8461, 8521, 8581,
      8599, 8629, 8641, 8677, 8713, 8737, 8803, 8887, 8893, 9067, 9133, 9181, 9199, 9319, 9349, 9397, 9439,
      9463, 9547, 9601, 9697, 9781, 9829, 9901, 9907, 9967] : List ℕ) := by
      rw [← exclusion_keys]
      intro listed
      exact excluded_base perfect onlyFive oddExp listed baseDvd
    exact (finite n perfect onlyFive
      ⟨p,k,hp,hp3000,hsmall,hp6,hk,he,allowed,avoidChains⟩ residue).trans (le_max_left A B)
  · exact (tail n perfect onlyFive ⟨p,k,hp,by omega,hp6,hk,he,avoidChains⟩ residue).trans
      (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H1_R1_H2_R1_H2_R1
