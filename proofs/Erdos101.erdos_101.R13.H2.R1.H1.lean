import OMAReductions.R_Erdos101_erdos_101_R13_H2_R1
import Mathlib

/-! Removing the common point leaves disjoint stars. The remaining bounds follow by double counting
and Cauchy–Schwarz. -/

-- First proof: @futurum-dev (#64961). Polar uniqueness comes from the merged R13 reduction.
open EuclideanGeometry Finset OMA.R_Erdos101_erdos_101_R13 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R13_H2_R1.H1 := by
  classical
  intro P Q h
  let R (p q : ℝ²) := p 0 * q 0 + p 1 * q 1 = 1
  let above p := Q.filter (R p)
  let below q := P.filter (fun p => R p q)
  have h4 (q) (hq : q ∈ Q) : (below q).card = 4 := h q hq
  have hsum : ∑ p ∈ P, (above p).card = 4 * Q.card := by
    calc
      _ = ∑ q ∈ Q, (below q).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
      _ = _ := by rw [sum_congr rfl h4]; simp [mul_comm]
  have hstar (p) (hp : p ∈ P) : 3 * (above p).card ≤ P.card - 1 := by
    let star q := (below q).erase p
    have hsize (q) (hq : q ∈ above p) : (star q).card = 3 := by
      obtain ⟨hq, hpq⟩ := mem_filter.mp hq
      dsimp only [star]
      rw [card_erase_of_mem (mem_filter.mpr ⟨hp, hpq⟩), h4 q hq]
    have hd : (↑(above p) : Set ℝ²).PairwiseDisjoint star := by
      intro q hq r hr hne
      refine disjoint_left.mpr fun x hx hy => hne ?_
      obtain ⟨hxp, hx⟩ := mem_erase.mp hx
      exact polar_unique_of_two_pts hxp (mem_filter.mp hx).2 (mem_filter.mp hq).2
        (mem_filter.mp (mem_erase.mp hy).2).2 (mem_filter.mp hr).2
    have hsub : (above p).biUnion star ⊆ P.erase p :=
      biUnion_subset.mpr fun _ _ => erase_subset_erase p (filter_subset _ _)
    have hc := card_le_card hsub
    rw [card_biUnion hd, sum_congr rfl hsize, card_erase_of_mem hp] at hc
    simpa [mul_comm] using hc
  have hpack := sum_le_sum hstar
  rw [← mul_sum, hsum] at hpack
  have henergy := sq_sum_le_card_mul_sum_sq (s := P) (f := fun p => (above p).card)
  rw [hsum] at henergy
  refine ⟨by simpa [← mul_assoc] using hpack, hstar, hsum, ?_⟩
  calc
    16 * Q.card ^ 2 = (4 * Q.card) ^ 2 := by ring
    _ ≤ _ := henergy
