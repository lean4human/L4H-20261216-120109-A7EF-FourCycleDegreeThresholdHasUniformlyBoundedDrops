import OneStep

open SimpleGraph

namespace Erdos85

private theorem cycle_in_left_or_right {n m : ℕ}
    {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    (inside : (cycleGraph 4).IsContained (G.sum H)) :
    (cycleGraph 4).IsContained G ∨ (cycleGraph 4).IsContained H := by
  obtain ⟨f⟩ := inside
  have sameSide (i : Fin 4) : (f 0).isLeft = (f i).isLeft := by
    have connected := (preconnected_cycleGraph (n := 4) 0 i).map f.toHom
    change (G.sum H).Reachable (f 0) (f i) at connected
    cases start : f 0 <;> cases finish : f i <;> rw [start, finish] at connected
    · rfl
    · exact (not_reachable_sum_inl_inr _ _ connected).elim
    · exact (not_reachable_sum_inl_inr _ _ connected.symm).elim
    · rfl
  classical
  cases start : f 0 with
  | inl x =>
    left
    have image (i : Fin 4) : ∃ v, f i = Sum.inl v := by
      cases hi : f i with
      | inl v => exact ⟨v, rfl⟩
      | inr v => have impossible := sameSide i; simp [start, hi] at impossible
    choose g hg using image
    refine ⟨{ toHom := ⟨g, ?_⟩, injective' := ?_ }⟩
    · intro i j edge
      have adj := f.toHom.map_adj edge
      change (G.sum H).Adj (f i) (f j) at adj
      rw [hg i, hg j] at adj
      exact sum_adj_inl.mp adj
    · intro i j eq
      apply f.injective
      change g i = g j at eq
      exact (hg i).trans ((congrArg Sum.inl eq).trans (hg j).symm)
  | inr x =>
    right
    have image (i : Fin 4) : ∃ v, f i = Sum.inr v := by
      cases hi : f i with
      | inl v => have impossible := sameSide i; simp [start, hi] at impossible
      | inr v => exact ⟨v, rfl⟩
    choose g hg using image
    refine ⟨{ toHom := ⟨g, ?_⟩, injective' := ?_ }⟩
    · intro i j edge
      have adj := f.toHom.map_adj edge
      change (G.sum H).Adj (f i) (f j) at adj
      rw [hg i, hg j] at adj
      exact sum_adj_inr.mp adj
    · intro i j eq
      apply f.injective
      change g i = g j at eq
      exact (hg i).trans ((congrArg Sum.inr eq).trans (hg j).symm)

/-- The disjoint sum of two witnesses preserves the smaller forcing threshold
    as a lower bound at the sum of the orders. -/
theorem threshold_le_at_sum {n m : ℕ} (npos : 0 < n) (mpos : 0 < m) :
    min (erdos85Threshold n) (erdos85Threshold m) ≤ erdos85Threshold (n + m) := by
  classical
  by_contra! lower
  let k := erdos85Threshold (n + m)
  obtain ⟨G, degG, freeG⟩ := (belowThresholdIffFourCycleFree npos).mp
    (lt_of_lt_of_le lower (min_le_left _ _))
  obtain ⟨H, degH, freeH⟩ := (belowThresholdIffFourCycleFree mpos).mp
    (lt_of_lt_of_le lower (min_le_right _ _))
  let _ : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, npos⟩⟩
  have sumDegree : k ≤ (G.sum H).minDegree := by
    apply le_minDegree_of_forall_le_degree
    rintro (v | v)
    · refine degG.trans ((G.minDegree_le_degree v).trans ?_)
      convert Copy.degree_le (Embedding.sumInl (G := G) (H := H)).toCopy v using 1
      exact congrArg (fun finite => @degree _ (G.sum H) (Sum.inl v) finite)
        (Subsingleton.elim _ _)
    · refine degH.trans ((H.minDegree_le_degree v).trans ?_)
      convert Copy.degree_le (Embedding.sumInr (G := G) (H := H)).toCopy v using 1
      exact congrArg (fun finite => @degree _ (G.sum H) (Sum.inr v) finite)
        (Subsingleton.elim _ _)
  let iso : G.sum H ≃g (G.sum H).map finSumFinEquiv.toEmbedding :=
    Iso.map finSumFinEquiv _
  have forced := erdos85ForcesAtThreshold (n + m) (by omega)
  have sumHas : (cycleGraph 4).IsContained (G.sum H) := by
    apply IsContained.trans _ ⟨iso.symm.toCopy⟩
    apply forced
    have bound := sumDegree.trans_eq iso.minDegree_eq
    convert bound using 1
    exact congrArg (fun decision => @minDegree _ ((G.sum H).map finSumFinEquiv.toEmbedding) _ decision)
      (Subsingleton.elim _ _)
  exact (cycle_in_left_or_right sumHas).elim freeG freeH

/-- Repeating a graph on disjoint vertex sets gives a later order with no drop. -/
theorem threshold_le_at_multiple {n copies : ℕ} (npos : 0 < n) (positive : 0 < copies) :
    erdos85Threshold n ≤ erdos85Threshold (copies * n) := by
  induction copies with
  | zero => omega
  | succ copies ih =>
    by_cases old : copies = 0
    · simp [old]
    · have copiesPos : 0 < copies := Nat.pos_of_ne_zero old
      have known := ih copiesPos
      rw [Nat.succ_mul]
      exact (le_min known le_rfl).trans (threshold_le_at_sum (Nat.mul_pos copiesPos npos) npos)

/-- Every sufficiently large order has a drop of at most one from order `a + 1`. -/
theorem threshold_le_add_one_of_large {a m : ℕ} (apos : 0 < a)
    (large : a * (a - 1) ≤ m) (mpos : 0 < m) :
    erdos85Threshold (a + 1) ≤ erdos85Threshold m + 1 := by
  let q := m / a
  let r := m % a
  have remainderLt : r < a := Nat.mod_lt _ apos
  have qGe : a - 1 ≤ q := (Nat.le_div_iff_mul_le apos).mpr (by rwa [Nat.mul_comm])
  have rq : r ≤ q := by omega
  have arithmetic : r * (a + 1) + (q - r) * a = m := by
    calc
      _ = (r + (q - r)) * a + r := by ring
      _ = q * a + r := by rw [Nat.add_sub_of_le rq]
      _ = m := by simpa [q, r, Nat.mul_comm] using Nat.div_add_mod m a
  have noBigDrop : min (erdos85Threshold a) (erdos85Threshold (a + 1))
      ≤ erdos85Threshold m := by
    by_cases rzero : r = 0
    · have qSubPos : 0 < q - r := by
        by_contra! h
        rw [Nat.eq_zero_of_le_zero h, rzero] at arithmetic
        simp at arithmetic
        omega
      have only : (q - r) * a = m := by simpa [rzero] using arithmetic
      exact (min_le_left _ _).trans (only ▸ threshold_le_at_multiple apos qSubPos)
    by_cases subZero : q - r = 0
    · have only : r * (a + 1) = m := by simpa [subZero] using arithmetic
      exact (min_le_right _ _).trans (only ▸ threshold_le_at_multiple (by omega) (Nat.pos_of_ne_zero rzero))
    · have first := threshold_le_at_multiple (n := a + 1) (by omega) (Nat.pos_of_ne_zero rzero)
      have second := threshold_le_at_multiple (n := a) apos (Nat.pos_of_ne_zero subZero)
      have combined := threshold_le_at_sum
        (Nat.mul_pos (Nat.pos_of_ne_zero rzero) (by omega : 0 < a + 1))
        (Nat.mul_pos (Nat.pos_of_ne_zero subZero) apos)
      rw [arithmetic] at combined
      exact (le_min ((min_le_right _ _).trans first) ((min_le_left _ _).trans second)).trans combined
  have adjacent := erdos85Threshold_succ_le apos
  omega

end Erdos85

#print axioms Erdos85.threshold_le_at_sum

#print axioms Erdos85.threshold_le_at_multiple

#print axioms Erdos85.threshold_le_add_one_of_large
