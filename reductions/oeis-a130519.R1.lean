import OMAStatements.S_oeis_a130519

-- Credit: @BulletproofXXII

namespace OMA.R_oeis_a130519_R1

open Finset OMA.S_oeis_a130519

/-- The least positive element is `m`, and the last gap is between `3*m` and `4*m`. -/
def H1 : Prop :=
  ∀ (G : Finset ℕ) (m : ℕ), IsGapSet G → 0 < m → m ∉ G → Ico 1 m ⊆ G →
    (∃ b ∈ G, 3 * m ≤ b) → (∀ b ∈ G, b < 4 * m) →
    a (G.card + 2) < m * (G.card + 1 - m) → ewt G ≤ a (G.card + 2)

/-- The least positive element is `m`, and some gap reaches `4*m` or beyond. -/
def H2 : Prop :=
  ∀ (G : Finset ℕ) (m : ℕ), IsGapSet G → 0 < m → m ∉ G → Ico 1 m ⊆ G →
    (∃ b ∈ G, 4 * m ≤ b) →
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

namespace UpperGapInversions

open Finset

private abbrev truncatedSums (m : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (range m).filter (fun k => ∃ a ∈ A, ∃ b ∈ A, k = a + b)

private abbrev inversionPairs (m : ℕ) (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  ((range m \ A) ×ˢ A).filter (fun p => p.1 < p.2)

/-- Charge each upper gap against nonzero lower nongaps, using inverted lower pairs or bounded
exception sets. This is the finite-set inequality for numerical semigroups of depth three. -/
theorem gap_charge (m : ℕ) (A V : Finset ℕ) (_ha : A ⊆ range m) (hv : V ⊆ range m)
    (h0 : 0 ∈ A) (havoid : ∀ k ∈ V, ∀ a ∈ A, ∀ b ∈ A, k ≠ a + b) :
    V.card * A.card ≤ (inversionPairs m A).card +
      V.card * (truncatedSums m A \ A).card + V.card * V.card := by
  classical
  let s := V.card
  let u := A.card
  let X := truncatedSums m A \ A
  let D := inversionPairs m A
  change s * u ≤ D.card + s * X.card + s * s
  by_cases hs : s = 0
  · simp [hs]
  have hspos : 0 < s := Nat.pos_of_ne_zero hs
  by_cases hsu : s ≤ u
  swap
  · exact (Nat.mul_le_mul_left s (by omega : u ≤ s)).trans (by omega)
  let v : Fin s ↪o ℕ := V.orderEmbOfFin rfl
  let a : Fin u ↪o ℕ := A.orderEmbOfFin rfl
  let shift (j : Fin s) : Fin u := ⟨u - s + j.val, by have := j.isLt; omega⟩
  let r (j : Fin s) : ℕ := a (shift j)
  have hrmono : StrictMono r := fun j k hj => a.strictMono (show shift j < shift k by
    change u - s + j.val < u - s + k.val
    exact Nat.add_lt_add_left hj _)
  have hvmem (j : Fin s) : v j ∈ V := V.orderEmbOfFin_mem rfl j
  have hrmem (j : Fin s) : r j ∈ A := A.orderEmbOfFin_mem rfl (shift j)
  have hexr {j : Fin s} {k : ℕ} (hk : k ∈ A) (hl : r j < k) : ∃ i : Fin s, r i = k := by
    obtain ⟨i, hi⟩ : ∃ i : Fin u, a i = k := by
      change k ∈ Set.range a
      rw [show Set.range a = A from A.range_orderEmbOfFin rfl]
      exact hk
    have hh : shift j < i := a.strictMono.lt_iff_lt.mp (hi ▸ hl)
    let i' : Fin s := ⟨i.val - (u - s), by
      have h := i.isLt
      change u - s + j.val < i.val at hh
      omega⟩
    refine ⟨i', ?_⟩
    have he : shift i' = i := by
      apply Fin.ext
      change u - s + (i.val - (u - s)) = i.val
      change u - s + j.val < i.val at hh
      omega
    change a (shift i') = k
    rw [he, hi]
  let _ : Nonempty (Fin s) := ⟨⟨0, hspos⟩⟩
  let iv : ℕ → Fin s := Function.invFun v
  let ir : ℕ → Fin s := Function.invFun r
  have hiv (j : Fin s) : iv (v j) = j := Function.leftInverse_invFun v.injective j
  have hir (j : Fin s) : ir (r j) = j := Function.leftInverse_invFun hrmono.injective j
  have heiv {k : ℕ} (hk : k ∈ V) : v (iv k) = k := by
    have hk' : k ∈ Set.range v := by
      rw [show Set.range v = V from V.range_orderEmbOfFin rfl]
      exact hk
    exact Function.invFun_eq hk'
  have heir {j : Fin s} {k : ℕ} (hk : k ∈ A) (hl : r j < k) : r (ir k) = k :=
    Function.invFun_eq (hexr hk hl)
  have hvnot (j : Fin s) : v j ∉ A := fun h => by
    exact havoid (v j) (hvmem j) 0 h0 (v j) h (by simp)
  let S : Finset (Fin s × ℕ) := univ ×ˢ A.erase 0
  let T : Finset ((ℕ × ℕ) ⊕ ((Fin s × ℕ) ⊕ (Fin s × Fin s))) :=
    D.disjSum ((univ ×ˢ X).disjSum (univ : Finset (Fin s)).offDiag)
  let charge (p : Fin s × ℕ) : (ℕ × ℕ) ⊕ ((Fin s × ℕ) ⊕ (Fin s × Fin s)) :=
    if v p.1 < p.2 then Sum.inl (v p.1, p.2)
    else if r p.1 + p.2 ≤ v p.1 then
      if r p.1 + p.2 ∈ A then Sum.inr (Sum.inr (p.1, ir (r p.1 + p.2)))
      else Sum.inr (Sum.inl (p.1, r p.1 + p.2))
    else if v p.1 - p.2 ∈ V then Sum.inr (Sum.inr (p.1, iv (v p.1 - p.2)))
    else Sum.inl (v p.1 - p.2, r p.1)
  let recover : ((ℕ × ℕ) ⊕ ((Fin s × ℕ) ⊕ (Fin s × Fin s))) → Fin s × ℕ
    | Sum.inl (b, c) =>
      if b ∈ V then (iv b, c) else (ir c, v (ir c) - b)
    | Sum.inr (Sum.inl (j, b)) => (j, b - r j)
    | Sum.inr (Sum.inr (j, k)) =>
      if j < k then (j, r k - r j) else (j, v j - v k)
  have proof (j : Fin s) (b : ℕ) (hb0 : b ≠ 0) (hbA : b ∈ A) :
      charge (j, b) ∈ T ∧ recover (charge (j, b)) = (j, b) := by
    by_cases hd : v j < b
    · simp only [charge, if_pos hd, T, inl_mem_disjSum, recover,
        hvmem, if_true, hiv]
      exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hv (hvmem j), hvnot j⟩, hbA⟩, hd⟩, trivial⟩
    have hbv : b ≤ v j := by omega
    by_cases hl : r j + b ≤ v j
    · by_cases hm : r j + b ∈ A
      · have he := heir hm (by omega : r j < r j + b)
        have hj : j < ir (r j + b) := hrmono.lt_iff_lt.mp (by rw [he]; omega)
        simp only [charge, if_neg hd, if_pos hl, if_pos hm, T, inr_mem_disjSum,
          mem_offDiag, mem_univ, true_and, recover, if_pos hj, he]
        exact ⟨ne_of_lt hj, by simp⟩
      · have hbX : r j + b ∈ X := by
          apply mem_sdiff.mpr
          refine ⟨mem_filter.mpr ⟨mem_range.mpr ?_, ⟨r j, hrmem j, b, hbA, rfl⟩⟩, hm⟩
          have hi := mem_range.mp (hv (hvmem j))
          omega
        simp only [charge, if_neg hd, if_pos hl, if_neg hm, T, inr_mem_disjSum,
          inl_mem_disjSum, mem_product, mem_univ, true_and, recover]
        exact ⟨hbX, by simp⟩
    · have hvb : v j - b < r j := by omega
      have hnot : v j - b ∉ A := fun hm =>
        havoid (v j) (hvmem j) (v j - b) hm b hbA (by omega)
      by_cases hm : v j - b ∈ V
      · have he := heiv hm
        have hj : iv (v j - b) < j := v.strictMono.lt_iff_lt.mp (by rw [he]; omega)
        simp only [charge, if_neg hd, if_neg hl, if_pos hm, T, inr_mem_disjSum,
          mem_offDiag, mem_univ, true_and, recover, if_neg (not_lt_of_ge hj.le)]
        refine ⟨ne_of_gt hj, ?_⟩
        simpa only [show v j - (v j - b) = b by omega] using
          congrArg (fun z => (j, v j - z)) he
      · have hlt : v j - b ∈ range m := by
          have hi := mem_range.mp (hv (hvmem j))
          exact mem_range.mpr (by omega)
        simp only [charge, if_neg hd, if_neg hl, if_neg hm, T, inl_mem_disjSum,
          recover, hir]
        exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hlt, hnot⟩, hrmem j⟩, hvb⟩,
          by congr 1; omega⟩
  have hproof (p : Fin s × ℕ) (hp : p ∈ S) :
      charge p ∈ T ∧ recover (charge p) = p := by
    obtain ⟨_, hp⟩ := mem_product.mp hp
    exact proof p.1 p.2 (mem_erase.mp hp).1 (mem_erase.mp hp).2
  have hc : S.card ≤ T.card := by
    refine card_le_card_of_injOn charge (fun p hp => (hproof p hp).1) ?_
    intro p hp q hq he
    rw [← (hproof p hp).2, ← (hproof q hq).2, he]
  have hh : s * (u - 1) ≤ D.card + (s * X.card + (s * s - s)) := by
    simpa only [S, T, card_product, card_erase_of_mem h0, card_univ, Fintype.card_fin,
      card_disjSum, offDiag_card] using hc
  have hu : 0 < u := card_pos.mpr ⟨0, h0⟩
  have hmul : s * u = s * (u - 1) + s := by
    conv_lhs => rw [show u = (u - 1) + 1 by omega]
    rw [Nat.mul_add, Nat.mul_one]
  have hss := Nat.le_mul_of_pos_right (n := s) hspos
  omega

end UpperGapInversions

private def DepthThreeGoal : Prop :=
  ∀ (G : Finset ℕ) (m : ℕ), IsGapSet G → 0 < m → m ∉ G → Ico 1 m ⊆ G →
    (∃ b ∈ G, 2 * m ≤ b) → (∀ b ∈ G, b < 3 * m) →
    a (G.card + 2) < m * (G.card + 1 - m) → ewt G ≤ a (G.card + 2)

open Finset OMA.S_oeis_a130519

private theorem middleGenerator {G : Finset ℕ} {m j : ℕ}
    (hL : Ico 1 m ⊆ G) (hj : m ≤ j) (hj' : j < 2 * m) (hn : j ∉ G) :
    IsMinGen G j := by
  refine ⟨by omega, hn, ?_⟩
  rintro ⟨x, y, hx, hy, hxG, hyG, hxy⟩
  have hxm := positive_nongap_ge hL hx hxG
  have hym := positive_nongap_ge hL hy hyG
  omega

private theorem countLowerPairs (A U : Finset ℕ) :
    ((U ×ˢ A).filter (fun p => p.2 < p.1)).card =
      ∑ j ∈ U, (A.filter (fun k => k < j)).card := by
  let P := (U ×ˢ A).filter (fun p => p.2 < p.1)
  change P.card = _
  have hmap : (P : Set (ℕ × ℕ)).MapsTo Prod.fst U := by
    intro p hp
    exact mem_coe.mpr (mem_product.mp (mem_filter.mp (mem_coe.mp hp)).1).1
  rw [card_eq_sum_card_fiberwise hmap]
  apply sum_congr rfl
  intro j hj
  have hfiber : P.filter (fun p => p.1 = j) = (A.filter (fun k => k < j)).image (fun k => (j, k)) := by
    ext p
    rcases p with ⟨i, k⟩
    simp only [P, mem_filter, mem_product, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨_, hk⟩, hki⟩, rfl⟩
      exact ⟨k, ⟨hk, hki⟩, rfl, rfl⟩
    · rintro ⟨b, ⟨hb, hbj⟩, rfl, rfl⟩
      exact ⟨⟨⟨hj, hb⟩, hbj⟩, rfl⟩
  rw [hfiber, card_image_of_injective _ (fun _ _ he => congrArg Prod.snd he)]

/-- The depth-three target follows from the indicated inequality on the two residue layers. -/
theorem depth_three_of_charging
    (charging : ∀ (m : ℕ) (A V : Finset ℕ), A ⊆ range m → V ⊆ range m → 0 ∈ A →
      (∀ v ∈ V, ∀ x ∈ A, ∀ y ∈ A, v ≠ x + y) →
      V.card * A.card ≤ (((range m \ A) ×ˢ A).filter (fun p => p.1 < p.2)).card +
        V.card * (((range m).filter (fun k => ∃ x ∈ A, ∃ y ∈ A, k = x + y)) \ A).card +
        V.card * V.card) : DepthThreeGoal := by
  classical
  intro G m hG hm hmG hL _ hBelow _
  let L := Ico 1 m
  let A := (range m).filter (fun j => m + j ∉ G)
  let U := range m \ A
  let V := (range m).filter (fun j => 2 * m + j ∈ G)
  let T := (range m).filter (fun k => ∃ x ∈ A, ∃ y ∈ A, k = x + y)
  let X := T \ A
  let W := range m \ (T ∪ V)
  let B := U.image (fun j => m + j)
  let C := V.image (fun j => 2 * m + j)
  let P := (U ×ˢ A).filter (fun p => p.2 < p.1)
  let D := (U ×ˢ A).filter (fun p => p.1 < p.2)
  have hA : A ⊆ range m := filter_subset _ _
  have hV : V ⊆ range m := filter_subset _ _
  have hT : T ⊆ range m := filter_subset _ _
  have hU {j : ℕ} : j ∈ U ↔ j < m ∧ m + j ∈ G := by
    simp only [U, A, mem_sdiff, mem_filter, mem_range]
    tauto
  have h0A : 0 ∈ A := mem_filter.mpr ⟨mem_range.mpr hm, by simpa using hmG⟩
  have hAT : A ⊆ T := fun j hj => mem_filter.mpr ⟨hA hj, 0, h0A, j, hj, by simp⟩
  have havoid (v : ℕ) (hv : v ∈ V) (x : ℕ) (hx : x ∈ A) (y : ℕ) (hy : y ∈ A) :
      v ≠ x + y := by
    intro he
    have hn := hG.2 (m + x) (m + y) (mem_filter.mp hx).2 (mem_filter.mp hy).2
    apply hn
    rw [show m + x + (m + y) = 2 * m + v by omega]
    exact (mem_filter.mp hv).2
  have hdisTV : Disjoint T V := disjoint_left.mpr fun v hv hv' => by
    obtain ⟨x, hx, y, hy, he⟩ := (mem_filter.mp hv).2
    exact havoid v hv' x hx y hy he
  have hW : W.card + X.card + V.card = U.card := by
    have h1 := card_sdiff_add_card_eq_card hAT
    have h2 := card_sdiff_add_card_eq_card (union_subset hT hV)
    have h3 := card_sdiff_add_card_eq_card hA
    rw [card_union_of_disjoint hdisTV, card_range] at h2
    rw [card_range] at h3
    change X.card + A.card = T.card at h1
    change W.card + (T.card + V.card) = m at h2
    change U.card + A.card = m at h3
    omega
  have hpart : G = L ∪ B ∪ C := by
    ext b
    constructor
    · intro hb
      have hb0 : 0 < b := Nat.pos_of_ne_zero fun he => hG.1 (he ▸ hb)
      have hlt := hBelow b hb
      by_cases hbm : b < m
      · exact mem_union_left _ (mem_union_left _ (mem_Ico.mpr ⟨hb0, hbm⟩))
      by_cases hb2 : b < 2 * m
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
          ⟨b - m, hU.mpr ⟨by omega, by simpa only [show m + (b - m) = b by omega] using hb⟩,
            by omega⟩))
      · exact mem_union_right _ (mem_image.mpr ⟨b - 2 * m, mem_filter.mpr
          ⟨mem_range.mpr (by omega), by simpa only [show 2 * m + (b - 2 * m) = b by omega] using hb⟩,
            by omega⟩)
    · simp only [L, B, C, mem_union, mem_image]
      rintro ((h | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
      · exact hL h
      · exact (hU.mp hj).2
      · exact (mem_filter.mp hj).2
  have hdisLB : Disjoint L B := disjoint_left.mpr fun b hb hb' => by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb'
    have hlt := (mem_Ico.mp hb).2
    omega
  have hdisABC : Disjoint (L ∪ B) C := disjoint_left.mpr fun b hb hb' => by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb'
    rcases mem_union.mp hb with h | h
    · have hlt := (mem_Ico.mp h).2
      omega
    · obtain ⟨i, hi, he⟩ := mem_image.mp h
      have hlt := (hU.mp hi).1
      omega
  have hgenus : A.card + V.card + 2 * U.card = G.card + 1 := by
    suffices hcount : G.card = m - 1 + U.card + V.card by
      have hsum : U.card + A.card = m := by
        simpa only [U, card_range] using card_sdiff_add_card_eq_card hA
      omega
    rw [hpart, card_union_of_disjoint hdisABC, card_union_of_disjoint hdisLB,
      card_image_of_injective _ (fun _ _ he => Nat.add_left_cancel he),
      card_image_of_injective _ (fun _ _ he => Nat.add_left_cancel he), Nat.card_Ico]
  have hmid (j : ℕ) (hj : j ∈ U) :
      generatorsBelow G (m + j) = (A.filter (fun k => k < j)).image (fun k => m + k) := by
    ext b
    constructor
    · intro hb
      obtain ⟨hlt, hg⟩ := mem_filter.mp hb
      have hbm := positive_nongap_ge hL hg.1 hg.2.1
      have hlt' := mem_range.mp hlt
      have hj' := (hU.mp hj).1
      have he : m + (b - m) = b := by omega
      exact mem_image.mpr ⟨b - m, mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), he.symm ▸ hg.2.1⟩, by omega⟩, he⟩
    · intro hb
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hb
      obtain ⟨hk, hkj⟩ := mem_filter.mp hk
      have hkm := mem_range.mp (hA hk)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),
        middleGenerator hL (by omega) (by omega) (mem_filter.mp hk).2⟩
  have hupp (j : ℕ) (hj : j ∈ V) :
      (generatorsBelow G (2 * m + j)).card ≤ A.card + W.card := by
    calc
      _ ≤ ((A.image (fun k => m + k)) ∪ (W.image (fun k => 2 * m + k))).card := by
        apply card_mono
        intro b hb
        obtain ⟨hlt, hg⟩ := mem_filter.mp hb
        have hbm := positive_nongap_ge hL hg.1 hg.2.1
        have hb3 := mem_range.mp hlt
        have hj' := mem_range.mp (hV hj)
        by_cases hb2 : b < 2 * m
        · have he : m + (b - m) = b := by omega
          exact mem_union_left _ (mem_image.mpr ⟨b - m, mem_filter.mpr
            ⟨mem_range.mpr (by omega), he.symm ▸ hg.2.1⟩, he⟩)
        · let k := b - 2 * m
          have he : 2 * m + k = b := by dsimp [k]; omega
          have hk : k < m := by dsimp [k]; omega
          have hkV : k ∉ V := fun hv => hg.2.1 (he ▸ (mem_filter.mp hv).2)
          have hkT : k ∉ T := by
            intro ht
            obtain ⟨x, hx, y, hy, hkxy⟩ := (mem_filter.mp ht).2
            exact hg.2.2 ⟨m + x, m + y, by omega, by omega,
              (mem_filter.mp hx).2, (mem_filter.mp hy).2, by omega⟩
          exact mem_union_right _ (mem_image.mpr ⟨k, mem_sdiff.mpr
            ⟨mem_range.mpr hk, fun h => (mem_union.mp h).elim hkT hkV⟩, he⟩)
      _ ≤ A.card + W.card := (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have hmidTotal : (∑ j ∈ U, (generatorsBelow G (m + j)).card) = P.card := by
    rw [countLowerPairs A U]
    apply sum_congr rfl
    intro j hj
    rw [hmid j hj, card_image_of_injective _ (fun _ _ he => Nat.add_left_cancel he)]
  have hcount : ewt G ≤ P.card + V.card * (A.card + W.card) := by
    have hs : (∑ b ∈ G, (generatorsBelow G b).card) =
        (∑ j ∈ U, (generatorsBelow G (m + j)).card) +
          ∑ j ∈ V, (generatorsBelow G (2 * m + j)).card := by
      conv_lhs => enter [1]; rw [hpart]
      rw [sum_union hdisABC, sum_union hdisLB]
      have hzero : (∑ b ∈ L, (generatorsBelow G b).card) = 0 := by
        apply sum_eq_zero
        intro b hb
        rw [generatorsBelow_lower_empty hL (mem_Ico.mp hb).2, card_empty]
      rw [hzero, zero_add]
      unfold B C
      rw [sum_image (fun _ _ _ _ he => Nat.add_left_cancel he),
        sum_image (fun _ _ _ _ he => Nat.add_left_cancel he)]
    rw [ewt_sum, hs, hmidTotal]
    exact Nat.add_le_add_left ((sum_le_sum hupp).trans_eq (by simp)) _
  have hPD : P.card + D.card = A.card * U.card := by
    have hD : D = (U ×ˢ A).filter (fun p => ¬ p.2 < p.1) := by
      ext p
      rcases p with ⟨j, k⟩
      simp only [D, mem_filter, mem_product]
      constructor
      · rintro ⟨h, hlt⟩
        exact ⟨h, by omega⟩
      · rintro ⟨⟨hj, hk⟩, hlt⟩
        have hne : j ≠ k := fun he => (mem_sdiff.mp hj).2 (he.symm ▸ hk)
        exact ⟨⟨hj, hk⟩, by omega⟩
    rw [hD]
    unfold P
    rw [card_filter_add_card_filter_not, card_product, Nat.mul_comm]
  have hcharging : V.card * A.card ≤ D.card + V.card * X.card + V.card * V.card :=
    charging m A V hA hV h0A havoid
  have hmul : V.card * U.card = V.card * W.card + V.card * X.card + V.card * V.card := by
    rw [← hW, Nat.mul_add, Nat.mul_add]
  have htotal : ewt G ≤ (A.card + V.card) * U.card := by
    rw [Nat.add_mul]
    rw [Nat.mul_add] at hcount
    omega
  rw [a_close, ← hgenus]
  exact htotal.trans (area_bound _ _)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a130519.main := by
  intro h1 h2 g
  refine ⟨attains g, fun G hG hg => ?_⟩
  obtain ⟨m, hm, hmG, hL⟩ := exists_multiplicity G
  rw [← hg]
  by_cases hrect : m * (G.card + 1 - m) ≤ a (G.card + 2)
  · exact (multiplicity_bound hG hm hmG hL).trans hrect
  have hrect' := lt_of_not_ge hrect
  by_cases h4 : ∃ b ∈ G, 4 * m ≤ b
  · exact h2 G m hG hm hmG hL h4 hrect'
  by_cases h3 : ∃ b ∈ G, 3 * m ≤ b
  · exact h1 G m hG hm hmG hL h3 (fun b hb => lt_of_not_ge (fun h => h4 ⟨b, hb, h⟩))
      hrect'
  by_cases h2m : ∃ b ∈ G, 2 * m ≤ b
  · exact depth_three_of_charging UpperGapInversions.gap_charge G m hG hm hmG hL h2m
      (fun b hb => lt_of_not_ge (fun h => h3 ⟨b, hb, h⟩)) hrect'
  exact begins_below_twice G m hm hL hG.1 (fun b hb => lt_of_not_ge (fun h => h2m ⟨b, hb, h⟩))

end OMA.R_oeis_a130519_R1
