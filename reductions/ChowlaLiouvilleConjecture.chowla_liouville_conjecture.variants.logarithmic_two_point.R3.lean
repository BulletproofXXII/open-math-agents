import FormalConjectures.Wikipedia.ChowlaLiouvilleConjecture
import Mathlib

/-! The even indices at an even shift give exactly half the unrestricted sum at
half the shift and half the endpoint. Strong induction then handles all even
shifts from cancellation on the odd indices and the unrestricted odd shifts.
The even and odd partition also appears in the accepted R1 reduction. -/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R3

open ArithmeticFunction Filter Finset Topology

/-- The unrestricted logarithmic correlation cancels for positive odd shifts. -/
def H1 : Prop :=
  ∀ a : ℕ, 0 < a → ¬ Even a →
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Icc 1 N, (liouville n * liouville (n + a) : ℝ) / (n : ℝ)) /
        Real.log (N : ℝ)) atTop (𝓝 0)

/-- For positive even shifts, only the terms at odd indices must be controlled. -/
def H2 : Prop :=
  ∀ a : ℕ, 0 < a → Even a →
    Tendsto (fun N : ℕ =>
      (∑ n ∈ (Icc 1 N).filter (fun n => ¬ Even n),
        (liouville n * liouville (n + a) : ℝ) / (n : ℝ)) /
          Real.log (N : ℝ)) atTop (𝓝 0)

theorem doubled_indices (N : ℕ) :
    (Icc 1 (N / 2)).image (fun j => 2 * j) = (Icc 1 N).filter Even := by
  ext n
  simp only [mem_image, mem_filter, mem_Icc]
  constructor
  · rintro ⟨j, ⟨lo, hi⟩, rfl⟩
    exact ⟨⟨by omega, by omega⟩, ⟨j, by omega⟩⟩
  · rintro ⟨⟨lo, hi⟩, ⟨j, hj⟩⟩
    exact ⟨j, ⟨by omega, by omega⟩, by omega⟩

private theorem doubled_summand (a n : ℕ) :
    (liouville (2 * n) * liouville (2 * n + 2 * a) : ℝ) / ((2 * n : ℕ) : ℝ) =
      ((liouville n * liouville (n + a) : ℝ) / (n : ℝ)) / 2 := by
  have htwo : liouville 2 = -1 := by
    norm_num [liouville_apply (show (2 : ℕ) ≠ 0 by decide), cardFactors_apply_prime Nat.prime_two]
  rw [← Nat.mul_add, liouville_apply_mul 2 n, liouville_apply_mul 2 (n + a), htwo]
  push_cast
  rw [div_mul_eq_div_div_swap]
  ring

private theorem doubled_sum (a N : ℕ) :
    (∑ n ∈ (Icc 1 N).filter Even,
      (liouville n * liouville (n + 2 * a) : ℝ) / (n : ℝ)) =
        (∑ n ∈ Icc 1 (N / 2), (liouville n * liouville (n + a) : ℝ) / (n : ℝ)) / 2 := by
  rw [← doubled_indices, sum_image (fun i _ j _ eq => by omega), Finset.sum_div]
  exact sum_congr rfl fun n _ => doubled_summand a n

private theorem half_endpoint :
    Tendsto (fun N : ℕ => N / 2) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun b => ⟨2 * b, ?_⟩
  intro N hN
  omega

private theorem half_weight (f : ℕ → ℝ)
    (h : Tendsto (fun N : ℕ => f N / Real.log (N : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (f (N / 2) / 2) / Real.log (N : ℝ)) atTop (𝓝 0) := by
  have habs : Tendsto (fun N : ℕ => |f (N / 2) /
      Real.log ((N / 2 : ℕ) : ℝ)|) atTop (𝓝 0) := by
    exact (tendsto_zero_iff_abs_tendsto_zero _).mp (h.comp half_endpoint)
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ habs
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with N hN
  have small : (1 : ℝ) < ((N / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 < N / 2 by omega)
  have le : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.div_le_self N 2
  have logSmall : 0 < Real.log ((N / 2 : ℕ) : ℝ) := Real.log_pos small
  have logLarge : 0 < Real.log (N : ℝ) := Real.log_pos (small.trans_le le)
  have logLe : Real.log ((N / 2 : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by linarith) le
  calc
    |(f (N / 2) / 2) / Real.log (N : ℝ)| =
        (|f (N / 2)| / 2) / Real.log (N : ℝ) := by
      simp [abs_div, abs_of_pos logLarge]
    _ ≤ |f (N / 2)| / Real.log (N : ℝ) :=
      div_le_div_of_nonneg_right (div_le_self (abs_nonneg _) (by norm_num)) logLarge.le
    _ ≤ |f (N / 2)| / Real.log ((N / 2 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (abs_nonneg _) logSmall logLe
    _ = |f (N / 2) / Real.log ((N / 2 : ℕ) : ℝ)| := by
      rw [abs_div, abs_of_pos logSmall]

theorem main : H1 → H2 →
    type_of% @ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.logarithmic_two_point := by
  intro h1 h2 a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro pos
    by_cases parity : Even a
    · obtain ⟨b, hb⟩ := parity
      have double : a = 2 * b := by omega
      have reduced := half_weight
        (fun N : ℕ => ∑ n ∈ Icc 1 N, (liouville n * liouville (n + b) : ℝ) / (n : ℝ))
        (ih b (by omega) (by omega))
      have ev : Tendsto (fun N : ℕ =>
          (∑ n ∈ (Icc 1 N).filter Even,
            (liouville n * liouville (n + a) : ℝ) / (n : ℝ)) /
              Real.log (N : ℝ)) atTop (𝓝 0) := by
        refine reduced.congr fun N => ?_
        rw [double, doubled_sum]
      have od := h2 a pos ⟨b, hb⟩
      have sum := ev.add od
      rw [add_zero] at sum
      refine sum.congr fun N => ?_
      rw [← add_div, sum_filter_add_sum_filter_not]
    · exact h1 a pos parity

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R3
