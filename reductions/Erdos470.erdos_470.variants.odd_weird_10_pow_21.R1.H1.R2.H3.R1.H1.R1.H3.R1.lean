import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Odd primitive abundant numbers with 3 and 7 among six prime factors

When the 3-adic exponent is one, the target also requires 11. The rational
abundance ceiling then bounds the other three primes. The finite checks
verify each eligible exponent profile against the primitive abundance
criterion and explicit sums of proper divisors.

Credit: @BulletproofXXII. The profile and complement checks adapt the
same-handle certificate method for the separate six-prime branch in #113237.
-/

open Finset ArithmeticFunction
open scoped sigma BigOperators

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H3_R1

private def rho (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private def primeIndex (p e : ℕ) : ℚ :=
  (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) / (p : ℚ) ^ e

theorem primeIndex_nonneg (p e : ℕ) : 0 ≤ primeIndex p e := by
  unfold primeIndex
  positivity

theorem primeIndex_le (p e : ℕ) (hp : 2 ≤ p) : primeIndex p e ≤ rho p := by
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  unfold primeIndex rho
  apply (div_le_div_iff₀ (pow_pos (by linarith) e) (by linarith)).mpr
  rw [geom_sum_mul, pow_succ]
  linarith

theorem rho_nonneg (p : ℕ) (hp : 2 ≤ p) : 0 ≤ rho p := by
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  unfold rho
  apply div_nonneg <;> linarith

theorem rho_decreasing {p q : ℕ} (hp : 2 ≤ p) (hq : p ≤ q) : rho q ≤ rho p := by
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hqq : (p : ℚ) ≤ q := by exact_mod_cast hq
  unfold rho
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

theorem abundance_factorization {n : ℕ} (hn : 0 < n) :
    n.abundancyIndex = ∏ p ∈ n.primeFactors, primeIndex p (n.factorization p) := by
  have hd : n ≠ 0 := hn.ne'
  have hfac := Nat.prod_factorization_pow_eq_self hd
  rw [Finsupp.prod, Nat.support_factorization] at hfac
  have hsig := sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hd
  simp only [Nat.mul_one] at hsig
  have hfacQ : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = n := by exact_mod_cast hfac
  unfold Nat.abundancyIndex
  have heq : (∑ x ∈ n.divisors, x) = σ 1 n := by rw [sigma_one_apply]
  rw [heq]
  unfold primeIndex
  rw [Finset.prod_div_distrib, hfacQ]
  exact congrArg (fun z : ℚ => z / n) (by exact_mod_cast hsig)


private theorem card_three_sorted {S : Finset ℕ} (h : S.card = 3) :
    ∃ p q r : ℕ, p < q ∧ q < r ∧ S = {p, q, r} := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h
  by_cases ab : a < b
  · by_cases bc : b < c
    · exact ⟨a, b, c, ab, bc, rfl⟩
    · by_cases ac : a < c
      · exact ⟨a, c, b, ac, by omega, by ext; simp [or_comm]⟩
      · exact ⟨c, a, b, by omega, ab, by ext; simp [or_comm, or_left_comm]⟩
  · by_cases ac : a < c
    · exact ⟨b, a, c, by omega, ac, by simp [Finset.insert_comm]⟩
    · by_cases bc : b < c
      · exact ⟨b, c, a, bc, by omega, by ext; simp [or_comm, or_left_comm]⟩
      · exact ⟨c, b, a, by omega, by omega, by ext; simp [or_comm, or_left_comm]⟩

/-- With three to exponent one, the extra primes in a six-prime support are
bounded by a fixed abundance estimate. The integer inequality describes the
surviving ordered triples. -/
theorem support_three_once {n : ℕ} (ho : Odd n) (ha : n.Abundant)
    (hsize : n.primeFactors.card = 6) (h5 : ¬ 5 ∣ n) (h7 : 7 ∣ n) (h11 : 11 ∣ n)
    (he : n.factorization 3 = 1) :
    ∃ p q r : ℕ, 11 < p ∧ p < q ∧ q < r ∧ r < 66 ∧
      p.Prime ∧ q.Prime ∧ r.Prime ∧
      90 * (p - 1) * (q - 1) * (r - 1) < 77 * p * q * r ∧
      n.primeFactors = {3, 7, 11, p, q, r} := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun hn => by simp [hn] at ho)
  have h3m : 3 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, he]
    decide
  have h7m : 7 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h7, hn.ne'⟩
  have h11m : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11, hn.ne'⟩
  let T := ((n.primeFactors.erase 3).erase 7).erase 11
  have hTc : T.card = 3 := by
    dsimp [T]
    rw [Finset.card_erase_of_mem (by simp [h11m]),
      Finset.card_erase_of_mem (by simp [h7m]), Finset.card_erase_of_mem h3m, hsize]
  have hTm {x : ℕ} (hx : x ∈ T) : x.Prime ∧ 11 < x := by
    have hmem : x ≠ 11 ∧ x ≠ 7 ∧ x ≠ 3 ∧ x ∈ n.primeFactors := by simpa [T] using hx
    have hp := Nat.prime_of_mem_primeFactors hmem.2.2.2
    refine ⟨hp, ?_⟩
    by_contra! hlt
    have choices : ∀ j : Fin 12, j.val.Prime →
        j.val = 2 ∨ j.val = 3 ∨ j.val = 5 ∨ j.val = 7 ∨ j.val = 11 := by decide
    rcases choices ⟨x, by omega⟩ hp with h | h | h | h | h
    · exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr
        (h ▸ Nat.dvd_of_mem_primeFactors hmem.2.2.2))
    · exact hmem.2.2.1 h
    · exact h5 (h ▸ Nat.dvd_of_mem_primeFactors hmem.2.2.2)
    · exact hmem.2.1 h
    · exact hmem.1 h
  obtain ⟨p, q, r, hpq, hqr, hT⟩ := card_three_sorted hTc
  obtain ⟨hp, hp11⟩ := hTm (by simp [hT] : p ∈ T)
  obtain ⟨hq, hq11⟩ := hTm (by simp [hT] : q ∈ T)
  obtain ⟨hr, hr11⟩ := hTm (by simp [hT] : r ∈ T)
  have hS : n.primeFactors = {3, 7, 11, p, q, r} := by
    calc
      n.primeFactors = insert 3 (insert 7 (insert 11 T)) := by
        symm
        simp [T, h11m, h7m, h3m]
      _ = _ := by rw [hT]
  have hlarge : 2 < (4 / 3 : ℚ) * rho 7 * rho 11 * rho p * rho q * rho r := by
    apply (Nat.abundant_iff_two_lt_abundancyIndex.mp ha).trans_le
    rw [abundance_factorization hn]
    have hcap : (∏ p ∈ n.primeFactors, primeIndex p (n.factorization p)) ≤
        ∏ p ∈ n.primeFactors, (if p = 3 then 4 / 3 else rho p) := by
      refine Finset.prod_le_prod (fun p _ => primeIndex_nonneg p _) ?_
      intro j hj
      by_cases hj3 : j = 3
      · subst j
        norm_num [he, primeIndex, Finset.sum_range_succ]
      · simp only [if_neg hj3]
        exact primeIndex_le j _ (Nat.prime_of_mem_primeFactors hj).two_le
    refine hcap.trans_eq ?_
    rw [hS]
    have hne3 : 3 ∉ ({7, 11, p, q, r} : Finset ℕ) := by simp; omega
    have hne7 : 7 ∉ ({11, p, q, r} : Finset ℕ) := by simp; omega
    have hne11 : 11 ∉ ({p, q, r} : Finset ℕ) := by simp; omega
    have hnep : p ∉ ({q, r} : Finset ℕ) := by simp; omega
    have hneq : q ∉ ({r} : Finset ℕ) := by simp; omega
    rw [Finset.prod_insert hne3, Finset.prod_insert hne7, Finset.prod_insert hne11,
      Finset.prod_insert hnep, Finset.prod_insert hneq, Finset.prod_singleton]
    simp [show p ≠ 3 by omega, show q ≠ 3 by omega, show r ≠ 3 by omega, mul_assoc]
  have hp13 : 13 ≤ p := by
    by_contra! hlt
    have hp12 : p = 12 := by omega
    exact (by decide : ¬ Nat.Prime 12) (hp12 ▸ hp)
  have hq17 : 17 ≤ q := by
    by_contra! hlt
    have steps : ∀ j : Fin 17, 14 ≤ j.val → ¬ j.val.Prime := by decide
    exact steps ⟨q, hlt⟩ (show 14 ≤ q by omega) hq
  have hr66 : r < 66 := by
    by_contra! hge
    have hcap : (4 / 3 : ℚ) * rho 7 * rho 11 * rho p * rho q * rho r ≤
        (4 / 3 : ℚ) * rho 7 * rho 11 * rho 13 * rho 17 * rho 66 := by
      have hP := mul_le_mul_of_nonneg_left (rho_decreasing (by decide : 2 ≤ 13) hp13)
        (by norm_num [rho] : 0 ≤ (4 / 3 : ℚ) * rho 7 * rho 11)
      have hQ := mul_le_mul hP (rho_decreasing (by decide : 2 ≤ 17) hq17)
        (rho_nonneg q hq.two_le)
        (by norm_num [rho] : 0 ≤ (4 / 3 : ℚ) * rho 7 * rho 11 * rho 13)
      exact mul_le_mul hQ (rho_decreasing (by decide : 2 ≤ 66) hge)
        (rho_nonneg r hr.two_le) (by norm_num [rho])
    have hsmall : (4 / 3 : ℚ) * rho 7 * rho 11 * rho 13 * rho 17 * rho 66 ≤ 2 := by
      norm_num [rho]
    exact (not_lt_of_ge (hcap.trans hsmall)) hlarge
  have hpq1 : (1 : ℚ) < p := by exact_mod_cast (show 1 < p by omega)
  have hqq1 : (1 : ℚ) < q := by exact_mod_cast (show 1 < q by omega)
  have hrq1 : (1 : ℚ) < r := by exact_mod_cast (show 1 < r by omega)
  have hc : (90 : ℚ) * ((p : ℚ) - 1) * ((q : ℚ) - 1) * ((r : ℚ) - 1) <
      (77 : ℚ) * p * q * r := by
    have hpPos : 0 < (p : ℚ) - 1 := by linarith
    have hqPos : 0 < (q : ℚ) - 1 := by linarith
    have hrPos : 0 < (r : ℚ) - 1 := by linarith
    let den := (45 : ℚ) * ((p : ℚ) - 1) * ((q : ℚ) - 1) * ((r : ℚ) - 1)
    have hden : 0 < den := by dsimp [den]; positivity
    have hratio : (4 / 3 : ℚ) * rho 7 * rho 11 * rho p * rho q * rho r =
        (77 : ℚ) * p * q * r / den := by
      dsimp [den, rho]
      field_simp [hpPos.ne', hqPos.ne', hrPos.ne']
      ring
    rw [hratio] at hlarge
    have hprod := (lt_div_iff₀ hden).mp hlarge
    dsimp [den] at hprod
    nlinarith
  refine ⟨p, q, r, hp11, hpq, hqr, hr66, hp, hq, hr, ?_, hS⟩
  exact_mod_cast (show (90 : ℚ) * ((p - 1 : ℕ) : ℚ) * ((q - 1 : ℕ) : ℚ) *
      ((r - 1 : ℕ) : ℚ) < (77 : ℚ) * p * q * r by
    simpa [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_sub (show 1 ≤ q by omega),
      Nat.cast_sub (show 1 ≤ r by omega)] using hc)
private structure Ledger where
  mass : ℕ
  sigma : ℕ
  lower : ℕ

private def powerSum (p e : ℕ) : ℕ := (p ^ (e + 1) - 1) / (p - 1)

private def extend (p e : ℕ) (tail : Ledger) : Ledger :=
  ⟨p ^ e * tail.mass, powerSum p e * tail.sigma,
   max (p * powerSum p (e - 1) * tail.sigma) (powerSum p e * tail.lower)⟩

private def enumerate : List (ℕ × ℕ × ℕ) → ℕ → List Ledger
  | [], _ => [⟨1, 1, 0⟩]
  | (p, a, b) :: ps, budget =>
    (List.range' a (b + 1 - a)).flatMap fun e =>
      if p ^ e ≤ budget then
        (enumerate ps (budget / p ^ e)).map (extend p e)
      else []

private def fromChoice : List (ℕ × ℕ) → Ledger
  | [] => ⟨1, 1, 0⟩
  | (p, e) :: ps => extend p e (fromChoice ps)

private def admitted (spec : ℕ × ℕ × ℕ) (choice : ℕ × ℕ) : Prop :=
  spec.1 = choice.1 ∧ 2 ≤ choice.1 ∧ spec.2.1 ≤ choice.2 ∧ choice.2 ≤ spec.2.2

theorem mass_pos (xs : List (ℕ × ℕ)) (h : ∀ x ∈ xs, 2 ≤ x.1) :
    0 < (fromChoice xs).mass := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rcases x with ⟨p,e⟩
    have hp := h (p,e) (by simp)
    exact Nat.mul_pos (pow_pos (by omega) _) (ih fun a ha => h a (by simp [ha]))

theorem mass_positive_of_admitted {spec : List (ℕ × ℕ × ℕ)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ admitted spec xs) : 0 < (fromChoice xs).mass := by
  induction h with
  | nil => decide
  | @cons a b _ _ hab _ ih =>
    rcases b with ⟨p,e⟩
    exact Nat.mul_pos (pow_pos (by have := hab.2.1; omega) _) ih

theorem included {spec : List (ℕ × ℕ × ℕ)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ admitted spec xs) (B : ℕ) (hB : (fromChoice xs).mass ≤ B) :
    fromChoice xs ∈ enumerate spec B := by
  induction h generalizing B with
  | nil => simp [fromChoice, enumerate]
  | @cons x y spec xs hxy hs ih =>
    rcases x with ⟨q,a,b⟩
    rcases y with ⟨p,e⟩
    obtain ⟨heq,hp,ha,hb⟩ := hxy
    change q = p at heq
    subst q
    change a ≤ e at ha
    change e ≤ b at hb
    have hw := mass_positive_of_admitted hs
    change p ^ e * (fromChoice xs).mass ≤ B at hB
    have hpB : p ^ e ≤ B := (Nat.le_mul_of_pos_right _ hw).trans hB
    have hp0 : 0 < p ^ e := pow_pos (by omega) _
    have hBs : (fromChoice xs).mass ≤ B / p ^ e :=
      (Nat.le_div_iff_mul_le hp0).mpr (by simpa [Nat.mul_comm] using hB)
    have h' := ih (B / p ^ e) hBs
    simp only [enumerate, List.mem_flatMap]
    refine ⟨e, ?_, ?_⟩
    · rw [List.mem_range'_1]
      omega
    · rw [if_pos hpB]
      exact List.mem_map.mpr ⟨_, h', rfl⟩

theorem prime_power_sigma {p e : ℕ} (hp : p.Prime) :
    σ 1 (p ^ e) = powerSum p e := by
  rw [powerSum, sigma_one_apply_prime_pow hp, Nat.geomSum_eq hp.two_le]

theorem coprime_tail {p : ℕ} (hp : p.Prime) (xs : List (ℕ × ℕ))
    (h : ∀ x ∈ xs, x.1.Prime ∧ p ≠ x.1) : p.Coprime (fromChoice xs).mass := by
  induction xs with
  | nil => simp [fromChoice]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hq,hpq⟩ := h (q,e) (by simp)
    change p.Coprime (q ^ e * (fromChoice xs).mass)
    exact ((Nat.coprime_primes hp hq).mpr hpq).pow_right e |>.mul_right
      (ih fun a ha => h a (by simp [ha]))

theorem sigma_matches (xs : List (ℕ × ℕ))
    (hp : ∀ x ∈ xs, x.1.Prime) (hd : xs.Pairwise fun x y => x.1 ≠ y.1) :
    σ 1 (fromChoice xs).mass = (fromChoice xs).sigma := by
  induction xs with
  | nil => simp [fromChoice, isMultiplicative_sigma.map_one]
  | cons x xs ih =>
    rcases x with ⟨p,e⟩
    have htail := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    have hp' := hp (p,e) (by simp)
    obtain ⟨hnot,hnd⟩ := List.pairwise_cons.mp hd
    have hc := coprime_tail hp' xs (fun a ha => ⟨htail a ha, hnot a ha⟩)
    change σ 1 (p ^ e * (fromChoice xs).mass) = powerSum p e * (fromChoice xs).sigma
    rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _), prime_power_sigma hp',
      ih htail hnd]

theorem lower_witness (xs : List (ℕ × ℕ))
    (hp : ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2)
    (hd : xs.Pairwise fun x y => x.1 ≠ y.1) :
    (fromChoice xs).lower = 0 ∨
      ∃ q d : ℕ, 1 < q ∧ q * d = (fromChoice xs).mass ∧ q * σ 1 d = (fromChoice xs).lower := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons a xs ih =>
    rcases a with ⟨p,e⟩
    have htail := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    obtain ⟨hp',he⟩ := hp (p,e) (by simp)
    obtain ⟨hnot,hnd⟩ := List.pairwise_cons.mp hd
    have hc := coprime_tail hp' xs (fun a ha => ⟨(htail a ha).1, hnot a ha⟩)
    let row := fromChoice xs
    have hsigma : σ 1 row.mass = row.sigma := sigma_matches xs (fun q hq => (htail q hq).1) hnd
    change max (p * powerSum p (e - 1) * row.sigma) (powerSum p e * row.lower) = 0 ∨
      ∃ q d : ℕ, 1 < q ∧ q * d = p ^ e * row.mass ∧
        q * σ 1 d = max (p * powerSum p (e - 1) * row.sigma) (powerSum p e * row.lower)
    by_cases hr : p * powerSum p (e - 1) * row.sigma ≤ powerSum p e * row.lower
    · rw [max_eq_right hr]
      rcases ih htail hnd with hz | ⟨q,d,hq,hqd,hql⟩
      · exact Or.inl (by rw [show row.lower = 0 from hz, mul_zero])
      · have hdvd : d ∣ row.mass := ⟨q, hqd.symm.trans (Nat.mul_comm q d)⟩
        right
        refine ⟨q,p ^ e * d,hq,?_,?_⟩
        · rw [← hqd]
          ring
        · rw [isMultiplicative_sigma.map_mul_of_coprime ((hc.of_dvd_right hdvd).pow_left _),
              prime_power_sigma hp', ← hql]
          ring
    · rw [max_eq_left (le_of_not_ge hr)]
      right
      refine ⟨p,p ^ (e - 1) * row.mass,hp'.one_lt,?_,?_⟩
      · rw [← Nat.mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ e)]
      · rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _), prime_power_sigma hp', hsigma]
        ring

theorem lower_lt_of_primitive (xs : List (ℕ × ℕ))
    (hp : ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2)
    (hd : xs.Pairwise fun x y => x.1 ≠ y.1)
    (hprim : ∀ d ∈ (fromChoice xs).mass.properDivisors, d.Deficient) :
    (fromChoice xs).lower < 2 * (fromChoice xs).mass := by
  have hmass := mass_pos xs (fun x hx => (hp x hx).1.two_le)
  rcases lower_witness xs hp hd with hzero | ⟨q,d,hq,hmass',hlower⟩
  · omega
  · have hdpos : 0 < d := by
      by_contra! h
      rw [show d = 0 by omega, mul_zero] at hmass'
      omega
    have hlt : d < (fromChoice xs).mass := by
      rw [← hmass']
      simpa using Nat.mul_lt_mul_of_pos_right hq hdpos
    have hdvd : d ∣ (fromChoice xs).mass := ⟨q, hmass'.symm.trans (Nat.mul_comm q d)⟩
    have hdef := hprim d (Nat.mem_properDivisors.mpr ⟨hdvd,hlt⟩)
    have hs : σ 1 d < 2 * d := by
      unfold Nat.Deficient at hdef
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
      omega
    rw [← hmass', ← hlower]
    calc
      q * σ 1 d < q * (2 * d) := Nat.mul_lt_mul_of_pos_left hs (by omega)
      _ = 2 * (q * d) := by ring


private structure Certificate where
  exponents : List (ℕ × ℕ)
  witnesses : List ℕ

private def certificateMass (c : Certificate) : ℕ := (fromChoice c.exponents).mass

private def validCertificate (c : Certificate) : Bool :=
  let row := fromChoice c.exponents
  (c.exponents.all fun x => decide x.1.Prime) &&
    (decide (c.exponents.Pairwise fun x y => x.1 ≠ y.1) &&
      (decide (0 < row.mass) &&
        ((c.witnesses.all fun d => decide (d ∣ row.mass ∧ d < row.mass)) &&
          decide (row.sigma = 2 * row.mass + ∑ d ∈ c.witnesses.toFinset, d))))

private theorem certificate_sound (c : Certificate) (hc : validCertificate c = true) :
    (certificateMass c).Pseudoperfect := by
  let row := fromChoice c.exponents
  let D := c.witnesses.toFinset
  have hpair : (∀ x ∈ c.exponents, x.1.Prime) ∧
      (c.exponents.Pairwise fun x y => x.1 ≠ y.1) ∧ 0 < row.mass ∧
      (∀ d ∈ c.witnesses, d ∣ row.mass ∧ d < row.mass) ∧
      row.sigma = 2 * row.mass + ∑ d ∈ D, d := by
    simpa only [validCertificate, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] using hc
  obtain ⟨hp, hnd, hpos, hdiv, hsum⟩ := hpair
  have hsubset : D ⊆ row.mass.properDivisors := by
    intro d hd
    exact Nat.mem_properDivisors.mpr (hdiv d (List.mem_toFinset.mp hd))
  refine ⟨hpos, row.mass.properDivisors \ D, Finset.sdiff_subset, ?_⟩
  have hσ : σ 1 row.mass = row.sigma := sigma_matches c.exponents hp hnd
  have hs := Finset.sum_sdiff (f := fun d : ℕ => d) hsubset
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hσ
  change (∑ d ∈ row.mass.properDivisors \ D, d) = row.mass
  omega

private def massBudget : ℕ := 10 ^ 21 - 1

private def extraPrimes : List ℕ :=
  (List.range 66).filter fun p => decide (11 < p ∧ p.Prime)

private def possibleSupports : List (ℕ × ℕ × ℕ) :=
  extraPrimes.flatMap fun p => extraPrimes.flatMap fun q =>
    (extraPrimes.filter fun r =>
      decide (p < q ∧ q < r ∧ 90 * (p - 1) * (q - 1) * (r - 1) < 77 * p * q * r)).map
      fun r => (p, q, r)

theorem mem_possibleSupports {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hmin : 11 < p) (hpq : p < q) (hqr : q < r) (hmax : r < 66)
    (hc : 90 * (p - 1) * (q - 1) * (r - 1) < 77 * p * q * r) :
    (p, q, r) ∈ possibleSupports := by
  have hp' : p ∈ extraPrimes := by simp [extraPrimes, hp, hmin]; omega
  have hq' : q ∈ extraPrimes := by simp [extraPrimes, hq]; omega
  have hr' : r ∈ extraPrimes := by simp [extraPrimes, hr]; omega
  exact List.mem_flatMap.mpr ⟨p, hp', List.mem_flatMap.mpr ⟨q, hq',
    List.mem_map.mpr ⟨r, by simp [hr', hpq, hqr, hc], rfl⟩⟩⟩

private def specification (p q r : ℕ) : List (ℕ × ℕ × ℕ) :=
  (3, 1, 1) :: ([7, 11, p, q, r].map fun u => (u, 1, Nat.log u massBudget))

private def listedOrNotPrimitive (ws : List Certificate) (r : Ledger) : Bool :=
  decide (r.sigma ≤ 2 * r.mass) || decide (2 * r.mass ≤ r.lower) ||
    (ws.map certificateMass).contains r.mass

private structure Entry where
  key : ℕ × ℕ × ℕ
  certificates : List Certificate

private def verifiedEntry (c : Entry) : Prop :=
  c.certificates.all validCertificate = true ∧
  (enumerate (specification c.key.1 c.key.2.1 c.key.2.2) massBudget).all
    (listedOrNotPrimitive c.certificates) = true

theorem checked_profile {n p q r : ℕ} (hn : 0 < n) (hsize : n < 10 ^ 21)
    (ha : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp11 : 11 < p) (hpq : p < q) (hqr : q < r)
    (he : n.factorization 3 = 1) (hs : n.primeFactors = {3, 7, 11, p, q, r})
    (c : Entry) (hk : c.key = (p, q, r)) (hcheck : verifiedEntry c) : n.Pseudoperfect := by
  let xs : List (ℕ × ℕ) :=
    [(3, 1), (7, n.factorization 7), (11, n.factorization 11),
      (p, n.factorization p), (q, n.factorization q), (r, n.factorization r)]
  have h3np : 3 ∉ ({7, 11, p, q, r} : Finset ℕ) := by simp; omega
  have h7np : 7 ∉ ({11, p, q, r} : Finset ℕ) := by simp; omega
  have h11np : 11 ∉ ({p, q, r} : Finset ℕ) := by simp; omega
  have hpnp : p ∉ ({q, r} : Finset ℕ) := by simp; omega
  have hqnp : q ∉ ({r} : Finset ℕ) := by simp; omega
  have hmass : (fromChoice xs).mass = n := by
    have hf := Nat.prod_factorization_pow_eq_self hn.ne'
    rw [Finsupp.prod, Nat.support_factorization, hs, Finset.prod_insert h3np,
      Finset.prod_insert h7np, Finset.prod_insert h11np, Finset.prod_insert hpnp,
      Finset.prod_insert hqnp, Finset.prod_singleton, he] at hf
    simpa [xs, fromChoice, extend] using hf
  have exponent_bounds {u : ℕ} (hu : u.Prime) (hm : u ∈ n.primeFactors) :
      1 ≤ n.factorization u ∧ n.factorization u ≤ Nat.log u massBudget := by
    constructor
    · have hm' := hm
      rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hm'
      omega
    · apply (Nat.le_log_iff_pow_le hu.one_lt (by decide : massBudget ≠ 0)).2
      exact (Nat.le_of_dvd hn (Nat.ordProj_dvd n u)).trans (by unfold massBudget; omega)
  have b7 := exponent_bounds (by decide : Nat.Prime 7) (by simp [hs])
  have b11 := exponent_bounds (by decide : Nat.Prime 11) (by simp [hs])
  have bp := exponent_bounds hp (by simp [hs])
  have bq := exponent_bounds hq (by simp [hs])
  have br := exponent_bounds hr (by simp [hs])
  have hspec : List.Forall₂ admitted (specification p q r) xs := by
    simp [specification, xs, admitted, b7.1, b7.2, b11.1, b11.2,
      bp.1, bp.2, bq.1, bq.2, br.1, br.2,
      show 2 ≤ p by omega, show 2 ≤ q by omega, show 2 ≤ r by omega]
  have hxs : ∀ u ∈ xs, u.1.Prime ∧ 0 < u.2 := by
    intro u hu
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · exact ⟨(by decide : Nat.Prime 7), b7.1⟩
    · exact ⟨(by decide : Nat.Prime 11), b11.1⟩
    · exact ⟨hp, bp.1⟩
    · exact ⟨hq, bq.1⟩
    · exact ⟨hr, br.1⟩
  have hnd : xs.Pairwise (fun a b => a.1 ≠ b.1) := by
    simp [xs, List.pairwise_cons]
    omega
  have hin : fromChoice xs ∈ enumerate (specification p q r) massBudget :=
    included hspec massBudget (by rw [hmass]; unfold massBudget; omega)
  have hf := hcheck.2
  rw [hk] at hf
  have hsupp := (List.all_eq_true.mp hf) _ hin
  have hpos : 2 * (fromChoice xs).mass < (fromChoice xs).sigma := by
    rw [← sigma_matches xs (fun u hu => (hxs u hu).1) hnd, hmass, sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp ha
  have hdef : (fromChoice xs).lower < 2 * (fromChoice xs).mass :=
    lower_lt_of_primitive xs hxs hnd (hmass.symm ▸ hprim)
  have hfind : (fromChoice xs).mass ∈ c.certificates.map certificateMass := by
    simpa [listedOrNotPrimitive, not_le_of_gt hpos, not_le_of_gt hdef] using hsupp
  obtain ⟨w, hw, hwmass⟩ := List.mem_map.mp hfind
  rw [← hmass, ← hwmass]
  exact certificate_sound w (List.all_eq_true.mp hcheck.1 w hw)

private def entry1 : Entry :=
  ⟨(13, 17, 19), [
    ⟨[(3,1), (7,1), (11,1), (13,1), (17,1), (19,2)],
      [8151, 1547, 11, 77]⟩,
    ⟨[(3,1), (7,1), (11,1), (13,1), (17,2), (19,1)],
      [29393, 1, 11, 289]⟩,
    ⟨[(3,1), (7,1), (11,1), (13,2), (17,1), (19,1)],
      [74613, 3927, 17, 169]⟩,
    ⟨[(3,1), (7,1), (11,2), (13,1), (17,1), (19,1)],
      [89661, 19019, 2057, 1, 51, 133]⟩,
    ⟨[(3,1), (7,2), (11,1), (13,1), (17,1), (19,1)],
      [205751, 3927, 49, 147]⟩]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem entry1_checked : verifiedEntry entry1 := by
  unfold verifiedEntry
  constructor <;> decide

private def entry2 : Entry :=
  ⟨(13, 17, 23), [
    ⟨[(3,1), (7,1), (11,1), (13,3), (17,3), (23,2)],
      [160638049, 17436237, 191607, 3, 119, 507]⟩,
    ⟨[(3,1), (7,1), (11,2), (13,1), (17,2), (23,2)],
      [14145989, 1174173, 78897, 1, 7, 51]⟩,
    ⟨[(3,1), (7,1), (11,2), (13,2), (17,1), (23,1)],
      [615043, 33033, 23, 759]⟩,
    ⟨[(3,1), (7,1), (11,3), (13,1), (17,2), (23,1)],
      [1845129, 69069, 2783, 3, 69, 121]⟩,
    ⟨[(3,1), (7,2), (11,1), (13,1), (17,1), (23,1)],
      [106743, 2093, 1, 69]⟩]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem entry2_checked : verifiedEntry entry2 := by
  unfold verifiedEntry
  constructor <;> decide

private def entry3 : Entry :=
  ⟨(13, 17, 29), [
    ⟨[(3,1), (7,2), (11,1), (13,1), (17,2), (29,1)],
      [410669, 14161, 7, 1001]⟩,
    ⟨[(3,1), (7,2), (11,1), (13,2), (17,1), (29,1)],
      [916487, 7293, 1, 561]⟩,
    ⟨[(3,1), (7,2), (11,2), (13,1), (17,1), (29,1)],
      [1252713, 2639, 3, 319]⟩,
    ⟨[(3,1), (7,3), (11,1), (13,1), (17,1), (29,1)],
      [64141, 1, 377, 539]⟩]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem entry3_checked : verifiedEntry entry3 := by
  unfold verifiedEntry
  constructor <;> decide

private def entry4 : Entry :=
  ⟨(13, 17, 31), [
    ⟨[(3,1), (7,2), (11,1), (13,1), (17,2), (31,2)],
      [689843, 37479, 2499, 1, 33, 231]⟩,
    ⟨[(3,1), (7,2), (11,1), (13,2), (17,1), (31,1)],
      [357357, 8619, 31, 539]⟩,
    ⟨[(3,1), (7,2), (11,2), (13,1), (17,1), (31,1)],
      [651651, 146289, 17017, 1, 31, 273]⟩,
    ⟨[(3,1), (7,3), (11,1), (13,1), (17,2), (31,1)],
      [3865953, 227409, 17493, 3, 39, 357]⟩]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem entry4_checked : verifiedEntry entry4 := by
  unfold verifiedEntry
  constructor <;> decide

private def entry5 : Entry :=
  ⟨(13, 17, 37), [
    ⟨[(3,1), (7,2), (11,1), (13,2), (17,2), (37,2)],
      [34010067, 1619527, 45177, 1, 7, 147]⟩,
    ⟨[(3,1), (7,2), (11,1), (13,3), (17,3), (37,1)],
      [78975897, 5998773, 48841, 1617, 39, 33, 21, 17, 13, 7, 3, 1]⟩,
    ⟨[(3,1), (7,2), (11,2), (13,1), (17,2), (37,1)],
      [6925919, 561561, 43197, 1, 11, 121]⟩,
    ⟨[(3,1), (7,2), (11,2), (13,2), (17,1), (37,1)],
      [13222209, 919191, 21021, 1443, 13, 77]⟩,
    ⟨[(3,1), (7,3), (11,1), (13,2), (17,2), (37,1)],
      [78975897, 1090397, 75803, 3, 21, 833]⟩,
    ⟨[(3,1), (7,3), (11,2), (13,1), (17,1), (37,1)],
      [1535611, 15873, 1029, 1, 49, 51]⟩,
    ⟨[(3,1), (7,4), (11,1), (13,3), (17,1), (37,2)],
      [1421988477, 58898931, 273273, 11319, 21, 273]⟩]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem entry5_checked : verifiedEntry entry5 := by
  unfold verifiedEntry
  constructor <;> decide

private def entry6 : Entry :=
  ⟨(13, 17, 41), [
    ⟨[(3,1), (7,2), (11,2), (13,2), (17,1), (41,1)],
      [4883879, 11193, 1353, 1, 21, 123]⟩,
    ⟨[(3,1), (7,2), (11,3), (13,1), (17,2), (41,2)],
      [508299099, 22643439, 130339, 9163, 3, 187]⟩,
    ⟨[(3,1), (7,3), (11,1), (13,2), (17,3), (41,2)],
      [5004200019, 6075069, 20787, 1, 11, 147]⟩,
    ⟨[(3,1), (7,3), (11,1), (13,3), (17,2), (41,2)],
      [9229199343, 127424843, 1331967, 18491, 1309, 1, 21, 51]⟩,
    ⟨[(3,1), (7,3), (11,1), (13,3), (17,4), (41,1)],
      [1586697567, 35830509, 918731, 17589, 91, 867]⟩,
    ⟨[(3,1), (7,3), (11,1), (13,4), (17,3), (41,1)],
      [3826741191, 154191037, 2260713, 39039, 1353, 1, 3, 169]⟩,
    ⟨[(3,1), (7,3), (11,2), (13,1), (17,2), (41,1)],
      [53722669, 2093091, 3179, 1, 7, 187]⟩,
    ⟨[(3,1), (7,4), (11,1), (13,2), (17,2), (41,2)],
      [4205019819, 11282271, 357357, 1029, 39, 123]⟩,
    ⟨[(3,1), (7,4), (11,1), (13,3), (17,2), (41,1)],
      [653346057, 22027291, 192423, 8619, 41, 231]⟩,
    ⟨[(3,1), (7,6), (11,1), (13,2), (17,4), (41,1)],
      [19097661297, 1755694941, 3734731, 13013, 7, 41]⟩]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem entry6_checked : verifiedEntry entry6 := by
  unfold verifiedEntry
  constructor <;> decide

private def entry7 : Entry :=
  ⟨(13, 17, 43), [
    ⟨[(3,1), (7,2), (11,2), (13,2), (17,1), (43,1)],
      [254947, 7293, 1, 637]⟩,
    ⟨[(3,1), (7,3), (11,2), (13,1), (17,2), (43,1)],
      [13002297, 903903, 18447, 1911, 3, 121]⟩]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem entry7_checked : verifiedEntry entry7 := by
  unfold verifiedEntry
  constructor <;> decide

private def entry8 : Entry :=
  ⟨(13, 17, 47), [
    ⟨[(3,1), (7,2), (11,2), (13,2), (17,2), (47,1)],
      [112480823, 799799, 8619, 1, 3, 169]⟩,
    ⟨[(3,1), (7,3), (11,2), (13,2), (17,1), (47,1)],
      [21042021, 41503, 1, 517]⟩,
    ⟨[(3,1), (7,4), (11,3), (13,1), (17,3), (47,2)],
      [228137066157, 2151397787, 49156877, 665567, 7203, 1, 11, 51]⟩,
    ⟨[(3,1), (7,5), (11,4), (13,1), (17,2), (47,2)],
      [80822580531, 621993603, 7761061, 33033, 1833, 1, 21, 91]⟩]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem entry8_checked : verifiedEntry entry8 := by
  unfold verifiedEntry
  constructor <;> decide

private def entry9 : Entry :=
  ⟨(13, 17, 53), [
    ⟨[(3,1), (7,2), (11,2), (13,3), (17,4), (53,3)],
      [3919231539223, 88503356821, 327082769, 3385057, 81991, 1309, 13, 91]⟩,
    ⟨[(3,1), (7,2), (11,2), (13,4), (17,3), (53,2)],
      [255044331971, 5473637169, 82072991, 2490891, 61347, 1, 11, 221]⟩,
    ⟨[(3,1), (7,2), (11,3), (13,2), (17,2), (53,2)],
      [2996878269, 98227921, 3326169, 47753, 143, 121, 119, 91, 77, 53, 49, 39, 33, 21, 17, 13, 11, 7, 3, 1]⟩,
    ⟨[(3,1), (7,2), (11,3), (13,3), (17,2), (53,1)],
      [1676633959, 17116827, 121121, 1, 119, 867]⟩,
    ⟨[(3,1), (7,3), (11,2), (13,2), (17,2), (53,1)],
      [939651999, 45996951, 184093, 2703, 21, 119]⟩,
    ⟨[(3,1), (7,4), (11,3), (13,3), (17,1), (53,2)],
      [143545661259, 8304294453, 101384283, 599907, 19663, 1, 159, 169]⟩]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem entry9_checked : verifiedEntry entry9 := by
  unfold verifiedEntry
  constructor <;> decide

private def entry10 : Entry :=
  ⟨(13, 17, 59), [
    ⟨[(3,1), (7,3), (11,2), (13,2), (17,3), (59,2)],
      [80705060007, 3630331419, 39401439, 511707, 1, 1001]⟩,
    ⟨[(3,1), (7,3), (11,2), (13,3), (17,2), (59,1)],
      [563245683, 27571467, 1049433, 11319, 21, 231]⟩,
    ⟨[(3,1), (7,3), (11,3), (13,2), (17,2), (59,1)],
      [2551171623, 25336311, 882453, 69797, 2057, 1, 49, 147]⟩,
    ⟨[(3,1), (7,4), (11,2), (13,2), (17,2), (59,1)],
      [1346961, 5369, 49, 147]⟩]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem entry10_checked : verifiedEntry entry10 := by
  unfold verifiedEntry
  constructor <;> decide

private def entry11 : Entry :=
  ⟨(13, 17, 61), [
    ⟨[(3,1), (7,3), (11,2), (13,4), (17,3), (61,2)],
      [659083946521, 8412113073, 7179627, 24843, 13, 169]⟩,
    ⟨[(3,1), (7,3), (11,3), (13,2), (17,2), (61,2)],
      [21990220681, 43240197, 1108723, 8967, 7, 147]⟩,
    ⟨[(3,1), (7,3), (11,3), (13,3), (17,2), (61,1)],
      [21226818613, 8731723, 27951, 1859, 3, 77]⟩,
    ⟨[(3,1), (7,3), (11,4), (13,2), (17,3), (61,1)],
      [45820195421, 5330639391, 80303223, 307461, 22627, 51]⟩,
    ⟨[(3,1), (7,4), (11,2), (13,3), (17,2), (61,2)],
      [553384110279, 15364784127, 860410551, 3552549, 100793, 343]⟩,
    ⟨[(3,1), (7,4), (11,2), (13,3), (17,3), (61,1)],
      [69298312083, 5817891079, 81816189, 3927, 49, 427]⟩,
    ⟨[(3,1), (7,4), (11,3), (13,2), (17,2), (61,1)],
      [7602644049, 202896309, 18848291, 456533, 7381, 1, 49, 833]⟩]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem entry11_checked : verifiedEntry entry11 := by
  unfold verifiedEntry
  constructor <;> decide

private def entry12 : Entry :=
  ⟨(13, 19, 23), [
    ⟨[(3,1), (7,1), (11,2), (13,2), (19,2), (23,2)],
      [81925701, 639331, 3059, 3, 7, 161]⟩,
    ⟨[(3,1), (7,1), (11,4), (13,3), (19,4), (23,1)],
      [16971422611, 744455283, 25314289, 131043, 2093, 1, 19, 39]⟩,
    ⟨[(3,1), (7,1), (11,4), (13,4), (19,3), (23,1)],
      [81284181979, 262104297, 108537, 6279, 77, 69, 57, 33, 23, 21, 13, 11, 7, 3]⟩,
    ⟨[(3,1), (7,1), (11,5), (13,3), (19,3), (23,1)],
      [6404515117, 57265791, 388531, 1771, 3, 69]⟩,
    ⟨[(3,1), (7,2), (11,1), (13,1), (19,1), (23,1)],
      [12397, 1127, 3, 39]⟩]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem entry12_checked : verifiedEntry entry12 := by
  unfold verifiedEntry
  constructor <;> decide

private def entry13 : Entry :=
  ⟨(13, 19, 29), [
    ⟨[(3,1), (7,2), (11,1), (13,2), (19,2), (29,1)],
      [1052961, 19019, 1729, 57]⟩,
    ⟨[(3,1), (7,2), (11,2), (13,1), (19,1), (29,2)],
      [4986289, 712327, 36309, 1729, 21, 147]⟩,
    ⟨[(3,1), (7,2), (11,2), (13,1), (19,2), (29,1)],
      [10479469, 408291, 43681, 361]⟩,
    ⟨[(3,1), (7,2), (11,2), (13,2), (19,1), (29,1)],
      [13688493, 3266879, 4389, 133]⟩,
    ⟨[(3,1), (7,2), (11,3), (13,1), (19,1), (29,1)],
      [866723, 3509, 87, 77, 49, 39, 33, 29, 21, 19, 13, 11, 7, 1]⟩,
    ⟨[(3,1), (7,3), (11,1), (13,2), (19,1), (29,1)],
      [129311, 2717, 1, 49]⟩,
    ⟨[(3,1), (7,3), (11,2), (13,1), (19,1), (29,1)],
      [3610761, 188993, 4263, 49]⟩]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem entry13_checked : verifiedEntry entry13 := by
  unfold verifiedEntry
  constructor <;> decide

private def entry14 : Entry :=
  ⟨(13, 19, 31), [
    ⟨[(3,1), (7,2), (11,2), (13,1), (19,2), (31,1)],
      [498883, 31031, 217, 539]⟩,
    ⟨[(3,1), (7,2), (11,2), (13,2), (19,1), (31,1)],
      [8471463, 1901757, 99541, 2541, 11, 33]⟩,
    ⟨[(3,1), (7,3), (11,1), (13,2), (19,2), (31,1)],
      [22993971, 39039, 4123, 1, 7, 57]⟩,
    ⟨[(3,1), (7,3), (11,2), (13,1), (19,1), (31,2)],
      [54831777, 2885883, 517979, 20181, 231, 343]⟩,
    ⟨[(3,1), (7,3), (11,3), (13,1), (19,1), (31,1)],
      [12381369, 1464463, 19019, 1, 13, 49]⟩,
    ⟨[(3,1), (7,4), (11,2), (13,1), (19,1), (31,1)],
      [4393389, 71687, 1767, 1, 3, 91]⟩]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem entry14_checked : verifiedEntry entry14 := by
  unfold verifiedEntry
  constructor <;> decide

private def entry15 : Entry :=
  ⟨(13, 19, 37), [
    ⟨[(3,1), (7,2), (11,2), (13,2), (19,2), (37,1)],
      [40111071, 173641, 19, 703]⟩,
    ⟨[(3,1), (7,3), (11,2), (13,2), (19,1), (37,1)],
      [10251241, 831649, 58201, 1221, 19, 143]⟩]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem entry15_checked : verifiedEntry entry15 := by
  unfold verifiedEntry
  constructor <;> decide

private def entry16 : Entry :=
  ⟨(13, 19, 41), [
    ⟨[(3,1), (7,3), (11,2), (13,2), (19,2), (41,1)],
      [263265387, 7014007, 98553, 1083, 7, 121]⟩,
    ⟨[(3,1), (7,5), (11,4), (13,4), (19,1), (41,3)],
      [363921626305237, 1067984538621, 3577620189, 35356321, 334191, 3211, 33, 39]⟩,
    ⟨[(3,1), (7,5), (11,5), (13,5), (19,1), (41,2)],
      [111731525302397, 960809168319, 5588159577, 8817501, 136857, 1, 143, 451]⟩,
    ⟨[(3,1), (7,6), (11,4), (13,5), (19,1), (41,2)],
      [272429134888911, 391337995191, 1620235617, 3798613, 11, 399]⟩,
    ⟨[(3,1), (7,6), (11,5), (13,4), (19,1), (41,2)],
      [553746350674517, 4627933000691, 41586047503, 82451369, 554631, 1001, 1, 41]⟩,
    ⟨[(3,1), (7,7), (11,4), (13,4), (19,1), (41,2)],
      [50340577334047, 1179346904281, 2104723803, 20345143, 72501, 1681, 33, 49]⟩]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem entry16_checked : verifiedEntry entry16 := by
  unfold verifiedEntry
  constructor <;> decide

private def entry17 : Entry :=
  ⟨(13, 19, 43), [
    ⟨[(3,1), (7,3), (11,2), (13,2), (19,3), (43,3)],
      [108878430661, 476913129, 5724719, 21801, 1, 143]⟩,
    ⟨[(3,1), (7,3), (11,2), (13,2), (19,5), (43,2)],
      [25125791691, 338416923, 9888151, 33033, 1911, 1, 19, 129]⟩,
    ⟨[(3,1), (7,3), (11,2), (13,3), (19,2), (43,2)],
      [98750204553, 1520321803, 22499477, 637637, 11319, 1, 7, 209]⟩,
    ⟨[(3,1), (7,3), (11,3), (13,2), (19,2), (43,1)],
      [62971909, 3363437, 69531, 1, 49, 247]⟩,
    ⟨[(3,1), (7,4), (11,2), (13,2), (19,2), (43,2)],
      [40948447683, 624875097, 5023733, 93639, 1, 429]⟩,
    ⟨[(3,1), (7,4), (11,2), (13,3), (19,2), (43,1)],
      [5730443719, 399798399, 9942933, 51623, 33, 627]⟩]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem entry17_checked : verifiedEntry entry17 := by
  unfold verifiedEntry
  constructor <;> decide

private def entry18 : Entry :=
  ⟨(13, 23, 29), [
    ⟨[(3,1), (7,2), (11,3), (13,2), (23,2), (29,2)],
      [428796291, 14021007, 336973, 1, 13, 609]⟩,
    ⟨[(3,1), (7,3), (11,2), (13,2), (23,1), (29,2)],
      [19903947, 387933, 13013, 1, 69, 231]⟩,
    ⟨[(3,1), (7,3), (11,2), (13,2), (23,2), (29,1)],
      [425303879, 17474457, 338169, 11109, 23, 21, 13, 7]⟩,
    ⟨[(3,1), (7,3), (11,3), (13,4), (23,1), (29,1)],
      [628656171, 61347, 203, 253]⟩,
    ⟨[(3,1), (7,3), (11,4), (13,3), (23,1), (29,1)],
      [1780842063, 65560677, 286143, 1029, 23, 21, 11, 7, 3, 1]⟩,
    ⟨[(3,1), (7,4), (11,3), (13,3), (23,1), (29,1)],
      [8931381459, 531939837, 1912911, 17303, 7, 69]⟩,
    ⟨[(3,1), (7,5), (11,4), (13,2), (23,1), (29,1)],
      [4809205401, 124633509, 203203, 4263, 49, 169]⟩]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem entry18_checked : verifiedEntry entry18 := by
  unfold verifiedEntry
  constructor <;> decide

private def entry19 : Entry :=
  ⟨(13, 23, 31), [
    ⟨[(3,1), (7,3), (11,2), (13,3), (23,3), (31,2)],
      [245787769227, 7965999041, 287626339, 2141139, 2197, 1, 7, 147]⟩,
    ⟨[(3,1), (7,3), (11,2), (13,4), (23,2), (31,3)],
      [2876760199131, 25483012863, 609196159, 2530437, 48763, 1, 7, 217]⟩,
    ⟨[(3,1), (7,3), (11,3), (13,2), (23,2), (31,2)],
      [49295443197, 3368011647, 88257279, 299299, 2821, 3, 7, 69]⟩,
    ⟨[(3,1), (7,4), (11,2), (13,2), (23,3), (31,3)],
      [926430822471, 36574038501, 204872707, 329623, 1001, 3, 7, 49]⟩,
    ⟨[(3,1), (7,4), (11,2), (13,3), (23,2), (31,2)],
      [618841142283, 689900939, 9482187, 17787, 1029, 1, 3, 93]⟩,
    ⟨[(3,1), (7,4), (11,3), (13,3), (23,3), (31,1)],
      [1133795193531, 18500154673, 153685609, 2543541, 89401, 3, 7, 1001]⟩,
    ⟨[(3,1), (7,4), (11,3), (13,4), (23,2), (31,1)],
      [230500036767, 5000986991, 61408347, 273273, 147, 637]⟩,
    ⟨[(3,1), (7,4), (11,4), (13,3), (23,2), (31,1)],
      [409919611101, 15536311791, 128399271, 5173597, 34937, 1, 161, 403]⟩,
    ⟨[(3,1), (7,5), (11,2), (13,2), (23,3), (31,2)],
      [618841142283, 44949699641, 159207909, 733677, 15717, 1, 77, 529]⟩,
    ⟨[(3,1), (7,5), (11,3), (13,3), (23,2), (31,1)],
      [214866452801, 2278556203, 35950173, 4459, 7, 91]⟩]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem entry19_checked : verifiedEntry entry19 := by
  unfold verifiedEntry
  constructor <;> decide

private def entry20 : Entry :=
  ⟨(17, 19, 23), [
    ⟨[(3,1), (7,2), (11,3), (17,3), (19,3), (23,2)],
      [340577743011, 4749589999, 6539203, 338997, 10241, 3, 11, 33]⟩,
    ⟨[(3,1), (7,2), (11,3), (17,4), (19,2), (23,3)],
      [178765759249, 2246373591, 30916347, 480491, 10659, 1, 77, 147]⟩,
    ⟨[(3,1), (7,2), (11,4), (17,2), (19,3), (23,4)],
      [4877270153679, 9820922559, 21925563, 531069, 4807, 209]⟩,
    ⟨[(3,1), (7,2), (11,4), (17,2), (19,4), (23,3)],
      [11579832619509, 53314451421, 957427233, 807177, 3993, 1, 77, 147]⟩,
    ⟨[(3,1), (7,2), (11,4), (17,3), (19,2), (23,3)],
      [4620790476687, 216731291007, 793519573, 3717483, 8993, 1, 21, 161]⟩,
    ⟨[(3,1), (7,2), (11,5), (17,2), (19,3), (23,3)],
      [4869829619501, 10153811679, 109158819, 1344189, 12903, 1, 23, 187]⟩,
    ⟨[(3,1), (7,3), (11,2), (17,2), (19,2), (23,2)],
      [20033984883, 1132255201, 9409323, 131043, 2541, 1, 19, 51]⟩,
    ⟨[(3,1), (7,3), (11,2), (17,3), (19,3), (23,1)],
      [10531699563, 924977361, 5205981, 83391, 2057, 1, 51, 57]⟩,
    ⟨[(3,1), (7,3), (11,3), (17,2), (19,2), (23,1)],
      [2510652837, 204215781, 22627, 1, 289, 399]⟩,
    ⟨[(3,1), (7,4), (11,2), (17,2), (19,2), (23,1)],
      [358664691, 4167669, 12397, 1, 3, 253]⟩,
    ⟨[(3,1), (7,4), (11,3), (17,2), (19,1), (23,3)],
      [38882459077, 175822143, 692461, 1, 23, 253]⟩,
    ⟨[(3,1), (7,4), (11,3), (17,3), (19,1), (23,2)],
      [133245423003, 2506822703, 87387531, 3810387, 75867, 391]⟩,
    ⟨[(3,1), (7,4), (11,4), (17,2), (19,1), (23,2)],
      [8236703167, 313507733, 5650239, 47311, 23, 133]⟩,
    ⟨[(3,1), (7,5), (11,3), (17,2), (19,1), (23,2)],
      [1101201843, 18136811, 181447, 1173, 51, 57]⟩]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
private theorem entry20_checked : verifiedEntry entry20 := by
  unfold verifiedEntry
  constructor <;> decide

private def table : List Entry := [entry1, entry2, entry3, entry4, entry5, entry6, entry7, entry8, entry9, entry10, entry11, entry12, entry13, entry14, entry15, entry16, entry17, entry18, entry19, entry20]

theorem exists_checkedEntry {p q r : ℕ} (h : (p, q, r) ∈ possibleSupports) :
    ∃ c : Entry, c.key = (p, q, r) ∧ verifiedEntry c := by
  have hkeys : table.map Entry.key = possibleSupports := by decide
  rw [← hkeys] at h
  obtain ⟨c, hc, he⟩ := List.mem_map.mp h
  refine ⟨c, he, ?_⟩
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact entry1_checked
  · exact entry2_checked
  · exact entry3_checked
  · exact entry4_checked
  · exact entry5_checked
  · exact entry6_checked
  · exact entry7_checked
  · exact entry8_checked
  · exact entry9_checked
  · exact entry10_checked
  · exact entry11_checked
  · exact entry12_checked
  · exact entry13_checked
  · exact entry14_checked
  · exact entry15_checked
  · exact entry16_checked
  · exact entry17_checked
  · exact entry18_checked
  · exact entry19_checked
  · exact entry20_checked

private theorem semiperfect_three_once {n : ℕ} (hbudget : n < 10 ^ 21) (hodd : Odd n)
    (ha : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hcard : n.primeFactors.card = 6) (h5 : ¬ 5 ∣ n) (h7 : 7 ∣ n) (h11 : 11 ∣ n)
    (h31 : n.factorization 3 = 1) : n.Pseudoperfect := by
  obtain ⟨p, q, r, hmin, hpq, hqr, hmax, hp, hq, hr, hceil, hsupp⟩ :=
    support_three_once hodd ha hcard h5 h7 h11 h31
  have hmem := mem_possibleSupports hp hq hr hmin hpq hqr hmax hceil
  obtain ⟨entry, hkey, hchecked⟩ := exists_checkedEntry hmem
  have hn : 0 < n := Nat.pos_of_ne_zero (fun hn => by simp [hn] at hodd)
  exact checked_profile hn hbudget ha hprim hp hq hr hmin hpq hqr h31 hsupp entry hkey hchecked

/-- The repeated-three branch in which 11 divides the number. -/
def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 6 → 2 ≤ n.factorization 3 → ¬ 5 ∣ n → 7 ∣ n → 11 ∣ n → n.Pseudoperfect

/-- The repeated-three branch in which 11 is absent. -/
def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 6 → 2 ≤ n.factorization 3 → ¬ 5 ∣ n → 7 ∣ n → ¬ 11 ∣ n → n.Pseudoperfect

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1.H3 := by
  intro hwith hwithout n hbudget hodd ha hprim hcard h3 h5 h7 h11if
  by_cases h31 : n.factorization 3 = 1
  · exact semiperfect_three_once hbudget hodd ha hprim hcard h5 h7 (h11if h31) h31
  have hn : n ≠ 0 := fun hn => by simp [hn] at hodd
  have h3pos := Nat.Prime.factorization_pos_of_dvd (by decide : Nat.Prime 3) hn h3
  have h32 : 2 ≤ n.factorization 3 := by omega
  by_cases h11 : 11 ∣ n
  · exact hwith n hbudget hodd ha hprim hcard h32 h5 h7 h11
  · exact hwithout n hbudget hodd ha hprim hcard h32 h5 h7 h11

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H3_R1
