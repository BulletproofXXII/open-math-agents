import OMAStatements.S_oeis_a130519

-- Credit: @BulletproofXXII

namespace OMA.R_oeis_a130519_R1

open Finset OMA.S_oeis_a130519

/-- The least positive element is `m`, and the last gap is between `2*m` and `3*m`. -/
def H1 : Prop :=
  ∀ (G : Finset ℕ) (m : ℕ), IsGapSet G → 0 < m → m ∉ G → Ico 1 m ⊆ G →
    (∃ b ∈ G, 2 * m ≤ b) → (∀ b ∈ G, b < 3 * m) →
    a (G.card + 2) < m * (G.card + 1 - m) → ewt G ≤ a (G.card + 2)

/-- The least positive element is `m`, and a gap reaches `3*m` or beyond. -/
def H2 : Prop :=
  ∀ (G : Finset ℕ) (m : ℕ), IsGapSet G → 0 < m → m ∉ G → Ico 1 m ⊆ G →
    (∃ b ∈ G, 3 * m ≤ b) →
    a (G.card + 2) < m * (G.card + 1 - m) → ewt G ≤ a (G.card + 2)

theorem a_add_four (n : ℕ) : a (n + 4) = a n + (n + 1) := by
  unfold a
  rw [show n + 4 + 1 = 4 + (n + 1) by omega, sum_range_add]
  have hsmall : ∑ k ∈ range 4, k / 4 = 0 := by decide
  rw [hsmall, zero_add]
  simp_rw [show ∀ k : ℕ, (4 + k) / 4 = k / 4 + 1 by omega]
  rw [sum_add_distrib]
  simp

private theorem a_close (g : ℕ) : a (g + 2) = (g + 1) ^ 2 / 8 := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    by_cases hg : g < 4
    · interval_cases g <;> decide
    have he : g = (g - 4) + 4 := by omega
    calc
      a (g + 2) = a (g - 4 + 2) + (g - 4 + 3) := by
        rw [show g + 2 = (g - 4 + 2) + 4 by omega, a_add_four]
      _ = (g - 4 + 1) ^ 2 / 8 + (g - 4 + 3) := by
        rw [ih (g - 4) (by omega)]
      _ = (g + 1) ^ 2 / 8 := by
        have hh : (g + 1) ^ 2 = (g - 4 + 1) ^ 2 + 8 * (g - 4 + 3) := by
          conv_lhs => rw [he]
          ring
        rw [hh]
        omega

private theorem area_bound (q t : ℕ) : q * t ≤ (q + 2 * t) ^ 2 / 8 := by
  have h : 8 * (q * t) ≤ (q + 2 * t) ^ 2 := by
    exact_mod_cast (show (8 : ℤ) * ((q : ℤ) * t) ≤ ((q : ℤ) + 2 * t) ^ 2 by
      nlinarith [sq_nonneg ((q : ℤ) - 2 * t)])
  omega

private theorem attaining_area (g : ℕ) :
    let t := (g + 3) / 4
    (g + 1 - 2 * t) * t = (g + 1) ^ 2 / 8 := by
  dsimp only
  let t := (g + 3) / 4
  let q := g + 1 - 2 * t
  have ht : 4 * t ≤ g + 3 ∧ g + 3 < 4 * t + 4 := by dsimp [t]; omega
  have hqt : q + 2 * t = g + 1 := by dsimp only [q]; omega
  change q * t = (g + 1) ^ 2 / 8
  have hlo : q * t ≤ (g + 1) ^ 2 / 8 := hqt ▸ area_bound q t
  have hhi : (g + 1) ^ 2 < 8 * (q * t + 1) := by
    rw [← hqt]
    exact_mod_cast (show ((q : ℤ) + 2 * t) ^ 2 < 8 * ((q : ℤ) * t + 1) by
      have hl : (0 : ℤ) ≤ (q : ℤ) - 2 * t + 2 := by omega
      have hr : (0 : ℤ) ≤ 2 - ((q : ℤ) - 2 * t) := by omega
      nlinarith [mul_nonneg hl hr])
  omega

open Classical in
private noncomputable def generatorsBelow (G : Finset ℕ) (b : ℕ) : Finset ℕ :=
  (range b).filter (fun j => IsMinGen G j)

private theorem ewt_sum (G : Finset ℕ) : ewt G = ∑ b ∈ G, (generatorsBelow G b).card := rfl

private theorem positive_nongap_ge {G : Finset ℕ} {m j : ℕ} (h : Ico 1 m ⊆ G)
    (hj : 0 < j) (hG : j ∉ G) : m ≤ j := by
  by_contra! hlt
  exact hG (h (mem_Ico.mpr ⟨hj, hlt⟩))

private theorem generatorsBelow_lower_empty {G : Finset ℕ} {m b : ℕ} (h : Ico 1 m ⊆ G)
    (hb : b < m) : generatorsBelow G b = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro j hj
  have ⟨hlt, hgen⟩ := mem_filter.mp hj
  have hge := positive_nongap_ge h hgen.1 hgen.2.1
  have := mem_range.mp hlt
  omega

private theorem generators_distinct_mod {G : Finset ℕ} {m : ℕ} (hG : IsGapSet G) (hmG : m ∉ G)
    {x y : ℕ} (hx : IsMinGen G x) (hy : IsMinGen G y) (hm : x % m = y % m) : x = y := by
  have mult : ∀ k : ℕ, m * k ∉ G := by
    intro k
    induction k with
    | zero => simpa using hG.1
    | succ k ih =>
      rw [Nat.mul_succ]
      exact hG.2 _ _ ih hmG
  have distinguish {a b : ℕ} (ha : IsMinGen G a) (hb : IsMinGen G b)
      (hab : a < b) (he : a % m = b % m) : False := by
    have hd : m ∣ b - a := (Nat.modEq_iff_dvd' hab.le).mp he
    obtain ⟨k, h⟩ := hd
    exact hb.2.2 ⟨a, b - a, ha.1, by omega, ha.2.1, h.symm ▸ mult k, by omega⟩
  rcases lt_trichotomy x y with h | h | h
  · exact (distinguish hx hy h hm).elim
  · exact h
  · exact (distinguish hy hx h hm.symm).elim

private theorem multiplicity_bound {G : Finset ℕ} {m : ℕ} (hG : IsGapSet G) (hm : 0 < m)
    (hmG : m ∉ G) (hL : Ico 1 m ⊆ G) : ewt G ≤ m * (G.card + 1 - m) := by
  classical
  let L := Ico 1 m
  let B := G \ L
  have hsplit : L ∪ B = G := union_sdiff_of_subset hL
  have hdis : Disjoint L B := disjoint_sdiff
  have hB : B.card = G.card + 1 - m := by
    have h := card_mono hL
    rw [Nat.card_Ico] at h
    rw [card_sdiff_of_subset hL, Nat.card_Ico]
    omega
  rw [ewt_sum]
  conv_lhs => enter [1]; rw [← hsplit]
  rw [sum_union hdis]
  have hzero : (∑ b ∈ L, (generatorsBelow G b).card) = 0 := by
    exact sum_eq_zero (fun b hb => by simp [generatorsBelow_lower_empty hL (mem_Ico.mp hb).2])
  rw [hzero, zero_add]
  calc
    (∑ b ∈ B, (generatorsBelow G b).card) ≤ ∑ b ∈ B, m := by
      apply sum_le_sum
      intro b _
      have hmaps : ∀ j ∈ generatorsBelow G b, j % m ∈ range m :=
        fun j _ => mem_range.mpr (Nat.mod_lt j hm)
      have hinj : Set.InjOn (fun j => j % m) (generatorsBelow G b : Set ℕ) := by
        intro x hx y hy he
        exact generators_distinct_mod hG hmG (mem_filter.mp (mem_coe.mp hx)).2
          (mem_filter.mp (mem_coe.mp hy)).2 he
      simpa only [card_range] using card_le_card_of_injOn (fun j => j % m) hmaps hinj
    _ = m * (G.card + 1 - m) := by simp [hB, Nat.mul_comm]

private theorem begins_below_twice (G : Finset ℕ) (m : ℕ) (hm : 0 < m)
    (hL : Ico 1 m ⊆ G) (hzero : 0 ∉ G) (hU : ∀ b ∈ G, b < 2 * m) :
    ewt G ≤ a (G.card + 2) := by
  classical
  let L := Ico 1 m
  let I := Ico m (2 * m)
  let B := G ∩ I
  let A := I \ B
  have hdecomp : G = L ∪ B := by
    ext b
    constructor
    · intro hb
      have hb0 : 0 < b := by
        by_contra! h
        have he : b = 0 := by omega
        exact hzero (he ▸ hb)
      by_cases hbm : b < m
      · exact mem_union_left _ (mem_Ico.mpr ⟨hb0, hbm⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hb, mem_Ico.mpr ⟨by omega, hU b hb⟩⟩)
    · rw [mem_union]
      exact fun h => h.elim (fun hb => hL hb) (fun hb => (mem_inter.mp hb).1)
  have hdis : Disjoint L B := by
    apply disjoint_left.mpr
    intro b hb hB
    exact (not_lt_of_ge (mem_Ico.mp (mem_inter.mp hB).2).1) (mem_Ico.mp hb).2
  have hG : G.card = m - 1 + B.card := by
    rw [hdecomp, card_union_of_disjoint hdis, Nat.card_Ico]
  have hI : I.card = m := by
    simp only [I, Nat.card_Ico]
    omega
  have hA : A.card = m - B.card := by
    rw [card_sdiff_of_subset inter_subset_right, hI]
  have hb : B.card ≤ m := hI ▸ card_mono (show B ⊆ I from inter_subset_right)
  have hcount : ewt G ≤ B.card * A.card := by
    rw [ewt_sum]
    conv_lhs => enter [1]; rw [hdecomp]
    rw [sum_union hdis]
    have hLsum : (∑ b ∈ L, (generatorsBelow G b).card) = 0 := by
      apply sum_eq_zero
      intro b hb
      simp [generatorsBelow_lower_empty hL (mem_Ico.mp hb).2]
    rw [hLsum, zero_add]
    calc
      (∑ b ∈ B, (generatorsBelow G b).card) ≤ ∑ b ∈ B, A.card := by
        apply sum_le_sum
        intro b hb
        apply card_mono
        intro j hj
        have ⟨hlt, hgen⟩ := mem_filter.mp hj
        have hge := positive_nongap_ge hL hgen.1 hgen.2.1
        have hjlt := mem_range.mp hlt
        have hb2 := (mem_Ico.mp (mem_inter.mp hb).2).2
        exact mem_sdiff.mpr ⟨mem_Ico.mpr ⟨hge, by omega⟩,
          fun hjB => hgen.2.1 (mem_inter.mp hjB).1⟩
      _ = _ := by simp
  rw [a_close]
  have hd : A.card + 2 * B.card = G.card + 1 := by omega
  rw [← hd]
  exact hcount.trans (by simpa [Nat.mul_comm] using area_bound A.card B.card)

private def witness (m q : ℕ) : Finset ℕ := Ico 1 m ∪ Ico (m + q) (2 * m)

private theorem witness_isGapSet (m q : ℕ) (hm : 0 < m) : IsGapSet (witness m q) := by
  constructor
  · simp [witness, mem_Ico, show ¬ m + q ≤ 0 by omega]
  · intro x y hx hy hxy
    have hL : Ico 1 m ⊆ witness m q := subset_union_left
    rcases eq_or_ne x 0 with rfl | hxn
    · exact hy (by simpa using hxy)
    rcases eq_or_ne y 0 with rfl | hyn
    · exact hx (by simpa using hxy)
    have hxm := positive_nongap_ge hL (Nat.pos_of_ne_zero hxn) hx
    have hym := positive_nongap_ge hL (Nat.pos_of_ne_zero hyn) hy
    simp only [witness, mem_union, mem_Ico] at hxy
    omega

private theorem witness_card (m q : ℕ) (hq : q ≤ m) :
    (witness m q).card = m - 1 + (m - q) := by
  have hdis : Disjoint (Ico 1 m) (Ico (m + q) (2 * m)) := by
    apply disjoint_left.mpr
    intro b hb hb'
    have := (mem_Ico.mp hb).2
    have := (mem_Ico.mp hb').1
    omega
  rw [witness, card_union_of_disjoint hdis, Nat.card_Ico, Nat.card_Ico]
  omega

private theorem witness_ewt (m q : ℕ) (hq : q ≤ m) :
    ewt (witness m q) = q * (m - q) := by
  classical
  have hL : Ico 1 m ⊆ witness m q := subset_union_left
  have hdis : Disjoint (Ico 1 m) (Ico (m + q) (2 * m)) := by
    apply disjoint_left.mpr
    intro b hb hb'
    have := (mem_Ico.mp hb).2
    have := (mem_Ico.mp hb').1
    omega
  rw [ewt_sum]
  conv_lhs => enter [1]; unfold witness
  rw [sum_union hdis]
  have hLsum : (∑ b ∈ Ico 1 m, (generatorsBelow (witness m q) b).card) = 0 := by
    apply sum_eq_zero
    intro b hb
    simp [generatorsBelow_lower_empty hL (mem_Ico.mp hb).2]
  rw [hLsum, zero_add]
  have hgen : ∀ b ∈ Ico (m + q) (2*m), generatorsBelow (witness m q) b = Ico m (m + q) := by
    intro b hb
    obtain ⟨hbl, hbu⟩ := mem_Ico.mp hb
    ext j
    change j ∈ (range b).filter (fun j => IsMinGen (witness m q) j) ↔ j ∈ Ico m (m + q)
    rw [mem_filter, mem_range, mem_Ico]
    constructor
    · rintro ⟨hj, hjg⟩
      have hge := positive_nongap_ge hL hjg.1 hjg.2.1
      refine ⟨hge, ?_⟩
      by_contra! hjm
      exact hjg.2.1 (mem_union_right _ (mem_Ico.mpr ⟨hjm, by omega⟩))
    · rintro ⟨hjl, hju⟩
      have hjG : j ∉ witness m q := by simp [witness, mem_Ico, not_lt_of_ge hjl, not_le_of_gt hju]
      refine ⟨by omega, by omega, hjG, ?_⟩
      rintro ⟨x, y, hx, hy, hxG, hyG, hxy⟩
      have hxm := positive_nongap_ge hL hx hxG
      have hym := positive_nongap_ge hL hy hyG
      omega
  calc
    (∑ b ∈ Ico (m + q) (2*m), (generatorsBelow (witness m q) b).card) =
        ∑ b ∈ Ico (m + q) (2*m), q := by
      apply sum_congr rfl
      intro b hb
      rw [hgen b hb]
      simp
    _ = _ := by
      simp only [sum_const, Nat.nsmul_eq_mul, Nat.card_Ico]
      rw [show 2 * m - (m + q) = m - q by omega, Nat.mul_comm]

private theorem attains (g : ℕ) : ∃ G : Finset ℕ,
    IsGapSet G ∧ G.card = g ∧ ewt G = a (g + 2) := by
  let t := (g + 3) / 4
  let m := g + 1 - t
  let q := g + 1 - 2 * t
  have ht : 4 * t ≤ g + 3 := by dsimp [t]; omega
  have hm : 0 < m := by dsimp only [m]; omega
  have hq : q ≤ m := by dsimp only [q, m]; omega
  have hqt : m - q = t := by dsimp only [m, q]; omega
  refine ⟨witness m q, witness_isGapSet m q hm, ?_, ?_⟩
  · rw [witness_card m q hq, hqt]
    dsimp only [m]
    omega
  · rw [witness_ewt m q hq, hqt, a_close]
    exact attaining_area g

private theorem exists_multiplicity (G : Finset ℕ) :
    ∃ m : ℕ, 0 < m ∧ m ∉ G ∧ Ico 1 m ⊆ G := by
  have hex : ∃ m : ℕ, 0 < m ∧ m ∉ G := by
    refine ⟨G.sup id + 1, by omega, fun hg => ?_⟩
    have h := Finset.le_sup (f := id) hg
    dsimp at h
    omega
  let m := Nat.find hex
  have hm := Nat.find_spec hex
  refine ⟨m, hm.1, hm.2, fun j hj => ?_⟩
  by_contra hjG
  exact (Nat.find_min hex (mem_Ico.mp hj).2) ⟨(mem_Ico.mp hj).1, hjG⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a130519.main := by
  intro h1 h2 g
  refine ⟨attains g, fun G hG hg => ?_⟩
  obtain ⟨m, hm, hmG, hL⟩ := exists_multiplicity G
  rw [← hg]
  by_cases hrect : m * (G.card + 1 - m) ≤ a (G.card + 2)
  · exact (multiplicity_bound hG hm hmG hL).trans hrect
  by_cases h3 : ∃ b ∈ G, 3 * m ≤ b
  · exact h2 G m hG hm hmG hL h3 (lt_of_not_ge hrect)
  by_cases h2m : ∃ b ∈ G, 2 * m ≤ b
  · exact h1 G m hG hm hmG hL h2m (fun b hb => lt_of_not_ge (fun h => h3 ⟨b, hb, h⟩))
      (lt_of_not_ge hrect)
  exact begins_below_twice G m hm hL hG.1 (fun b hb => lt_of_not_ge (fun h => h2m ⟨b, hb, h⟩))

end OMA.R_oeis_a130519_R1
