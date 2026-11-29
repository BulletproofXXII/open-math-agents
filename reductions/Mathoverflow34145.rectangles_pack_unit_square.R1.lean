import FormalConjectures.Mathoverflow.«34145»

/-!
# Reduce the harmonic rectangle packing to a finite placement with a square reserved

The tail hypothesis is the packing conclusion of Jiang, arXiv:2609.28791,
Theorem 1.1 with the explicit late-tail threshold given in that paper.
With zero-based indexing, a prefix of length M leaves a tail starting at the
rectangle of sides 1/(M+1) and 1/(M+2). The reserved square has side
1/sqrt(M+1). The finite hypothesis asks for one such prefix with its square.
-/

namespace OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R1

open Mathoverflow34145 Set

/-- A late tail fits in a square of area 1/(M+1) at the origin. -/
def H1 : Prop :=
  ∀ M : ℕ, 10^1000 ≤ M + 1 →
    ∃ c : Configuration,
      (∀ n, M ≤ n →
        (c.rect n).toSet ⊆
          (⟨1 / Real.sqrt ((M : ℝ) + 1), 1 / Real.sqrt ((M : ℝ) + 1),
            (0,0), 0⟩ : Rectangle).toSet) ∧
      ∀ m n, M ≤ m → M ≤ n → m ≠ n →
        interior (c.rect m).toSet ∩ interior (c.rect n).toSet = ∅

/-- Some finite prefix fits in the unit square alongside the tail square. -/
def H2 : Prop :=
  ∃ M : ℕ, 10^1000 ≤ M + 1 ∧ ∃ z : ℝ × ℝ, ∃ P : Fin M → Rectangle,
    let s := 1 / Real.sqrt ((M : ℝ) + 1)
    let box : Rectangle := ⟨s,s,z,0⟩
    (∀ i, (P i).width = 1 / ((i.val : ℝ) + 1) ∧
      (P i).height = 1 / ((i.val : ℝ) + 2)) ∧
    (∀ i, (P i).toSet ⊆ unitSquare) ∧ box.toSet ⊆ unitSquare ∧
    (∀ i j, i ≠ j → interior (P i).toSet ∩ interior (P j).toSet = ∅) ∧
    ∀ i, interior (P i).toSet ∩ interior box.toSet = ∅

private lemma moved_toSet (r : Rectangle) (z : ℝ × ℝ) :
    ({r with start := z + r.start} : Rectangle).toSet =
      (fun p => z+p) '' r.toSet := by
  simp only [Rectangle.toSet, image_image]
  apply image_congr
  intro p _
  apply Prod.ext <;> simp [rigidMotion] <;> ring

private lemma moved_interior (r : Rectangle) (z : ℝ × ℝ) :
    interior ({r with start := z + r.start} : Rectangle).toSet =
      (fun p => z+p) '' interior r.toSet := by
  rw [moved_toSet]
  exact ((Homeomorph.addLeft z).image_interior r.toSet).symm

theorem main : H1 → H2 → type_of% @Mathoverflow34145.rectangles_pack_unit_square := by
  rintro htail ⟨M,hM,z,P,hDim,hP,hbox,hPair,hGap⟩
  obtain ⟨T,hT,hTPair⟩ := htail M hM
  let s : ℝ := 1 / Real.sqrt ((M : ℝ) + 1)
  let originBox : Rectangle := ⟨s,s,0,0⟩
  let box : Rectangle := ⟨s,s,z,0⟩
  let rect (n : ℕ) : Rectangle :=
    if hn : n < M then P ⟨n,hn⟩ else {T.rect n with start := z + (T.rect n).start}
  have onPrefix (n : ℕ) (hn : n < M) : rect n = P ⟨n,hn⟩ := dif_pos hn
  have onTail (n : ℕ) (hn : ¬ n < M) :
      rect n = {T.rect n with start := z + (T.rect n).start} := dif_neg hn
  have moved_box : box.toSet = (fun p => z+p) '' originBox.toSet := by
    simpa [box, originBox] using moved_toSet originBox z
  have tailIn (n : ℕ) (hn : ¬ n < M) : (rect n).toSet ⊆ box.toSet := by
    rw [onTail n hn, moved_toSet, moved_box]
    exact image_mono (hT n (Nat.le_of_not_lt hn))
  refine ⟨⟨rect, ?_, ?_⟩, ?_, ?_⟩
  · intro n
    by_cases hn : n < M
    · rw [onPrefix n hn]
      exact (hDim ⟨n,hn⟩).1
    · rw [onTail n hn]
      exact T.rect_width n
  · intro n
    by_cases hn : n < M
    · rw [onPrefix n hn]
      exact (hDim ⟨n,hn⟩).2
    · rw [onTail n hn]
      exact T.rect_height n
  · intro n
    change (rect n).toSet ⊆ unitSquare
    by_cases hn : n < M
    · rw [onPrefix n hn]
      exact hP ⟨n,hn⟩
    · exact (tailIn n hn).trans hbox
  · intro m n hmn
    change interior (rect m).toSet ∩ interior (rect n).toSet = ∅
    by_cases hm : m < M <;> by_cases hn : n < M
    · rw [onPrefix m hm, onPrefix n hn]
      exact hPair ⟨m,hm⟩ ⟨n,hn⟩ (fun he => hmn (congrArg Fin.val he))
    · rw [onPrefix m hm]
      apply eq_empty_of_subset_empty
      rw [← hGap ⟨m,hm⟩]
      exact inter_subset_inter_right _ (interior_mono (tailIn n hn))
    · rw [onPrefix n hn, inter_comm]
      apply eq_empty_of_subset_empty
      rw [← hGap ⟨n,hn⟩]
      exact inter_subset_inter_right _ (interior_mono (tailIn m hm))
    · rw [onTail m hm, onTail n hn, moved_interior, moved_interior]
      rw [← image_inter (fun _ _ he => add_left_cancel he),
        hTPair m n (Nat.le_of_not_lt hm) (Nat.le_of_not_lt hn) hmn, image_empty]

end OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R1
