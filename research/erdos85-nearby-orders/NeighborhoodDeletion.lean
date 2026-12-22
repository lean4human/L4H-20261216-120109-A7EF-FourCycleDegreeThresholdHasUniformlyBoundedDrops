import OneStep

open SimpleGraph Finset
open scoped Classical

namespace FourCycleThreshold

private theorem common_neighbor_unique {V : Type*} {G : SimpleGraph V}
    (free : ¬ (cycleGraph 4).IsContained G) {u v x y : V} (uv : u ≠ v)
    (hx : x ∈ G.commonNeighbors u v) (hy : y ∈ G.commonNeighbors u v) :
    x = y := by
  by_contra distinct
  obtain ⟨ux, vx⟩ := (G.mem_commonNeighbors.mp hx)
  obtain ⟨uy, vy⟩ := (G.mem_commonNeighbors.mp hy)
  let vertices : Fin 4 → V := ![u, x, v, y]
  have injective : Function.Injective vertices := by
    intro i j equal
    fin_cases i <;> fin_cases j
    all_goals first | rfl | exfalso
    all_goals first
      | exact ux.ne equal
      | exact ux.ne equal.symm
      | exact vx.ne equal
      | exact vx.ne equal.symm
      | exact uy.ne equal
      | exact uy.ne equal.symm
      | exact vy.ne equal
      | exact vy.ne equal.symm
      | exact uv equal
      | exact uv equal.symm
      | exact distinct equal
      | exact distinct equal.symm
  have edges : ∀ i j : Fin 4, (cycleGraph 4).Adj i j → j = i + 1 ∨ i = j + 1 := by
    decide +kernel
  apply free
  refine ⟨⟨⟨vertices, ?_⟩, injective⟩⟩
  intro i j h
  rcases edges i j h with rfl | rfl
  · fin_cases i
    · exact ux
    · exact vx.symm
    · exact vy
    · exact uy.symm
  · fin_cases j
    · exact ux.symm
    · exact vx
    · exact vy.symm
    · exact uy

/-- Deleting a vertex and any subset of its neighbors costs at most two edges
at each surviving vertex in a graph with no four-cycle. -/
theorem degree_after_neighborhood_deletion {V W : Type*} [DecidableEq V] [Fintype V] [Fintype W]
    (G : SimpleGraph V) (free : ¬ (cycleGraph 4).IsContained G)
    (center : V) (removed : Finset V) (centerRemoved : center ∈ removed)
    (nearby : removed.erase center ⊆ G.neighborFinset center)
    (e : W ↪ V) (survives : ∀ v, v ∉ removed ↔ ∃ w, e w = v) (w : W) :
    G.degree (e w) ≤ (G.comap e).degree w + 2 := by
  let lost := G.neighborFinset (e w) ∩ removed
  let kept := ((G.comap e).neighborFinset w).map e
  have wKept : e w ∉ removed := (survives (e w)).mpr ⟨w, rfl⟩
  have lostNeighbors : (lost.erase center).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    have hxErase := mem_erase.mp hx
    have hyErase := mem_erase.mp hy
    have hxLost := mem_inter.mp hxErase.2
    have hyLost := mem_inter.mp hyErase.2
    apply common_neighbor_unique free (show e w ≠ center by
      intro eq
      exact wKept (eq.symm ▸ centerRemoved))
    · exact G.mem_commonNeighbors.mpr
        ⟨(G.mem_neighborFinset _ _).mp hxLost.1,
         (G.mem_neighborFinset _ _).mp (nearby (mem_erase.mpr ⟨hxErase.1, hxLost.2⟩))⟩
    · exact G.mem_commonNeighbors.mpr
        ⟨(G.mem_neighborFinset _ _).mp hyLost.1,
         (G.mem_neighborFinset _ _).mp (nearby (mem_erase.mpr ⟨hyErase.1, hyLost.2⟩))⟩
  have lostCover : lost ⊆ insert center (lost.erase center) := by
    intro v hv
    by_cases equal : v = center
    · exact mem_insert.mpr (Or.inl equal)
    · exact mem_insert_of_mem (mem_erase.mpr ⟨equal, hv⟩)
  have lostCount : lost.card ≤ 2 := calc
    _ ≤ (insert center (lost.erase center)).card := card_le_card lostCover
    _ ≤ (lost.erase center).card + 1 := card_insert_le _ _
    _ ≤ 2 := by omega
  have cover : G.neighborFinset (e w) ⊆ kept ∪ lost := by
    intro v hv
    by_cases deleted : v ∈ removed
    · exact mem_union_right _ (mem_inter.mpr ⟨hv, deleted⟩)
    · obtain ⟨u, rfl⟩ := (survives v).mp deleted
      apply mem_union_left
      apply mem_map.mpr
      refine ⟨u, (mem_neighborFinset _ _ _).mpr ?_, rfl⟩
      exact (G.mem_neighborFinset _ _).mp hv
  calc
    _ ≤ (kept ∪ lost).card := card_le_card cover
    _ ≤ kept.card + lost.card := card_union_le _ _
    _ ≤ _ := by simpa only [kept, card_map, card_neighborFinset_eq_degree] using
      Nat.add_le_add_left lostCount ((G.comap e).degree w)

/-- For nearby graph orders the later threshold exceeds the earlier one by at most two.
The argument follows ElonSG's reduction in the second topic issue. -/
theorem threshold_le_add_two_of_close {n m : ℕ} (positive : 0 < n) (later : n < m)
    (close : m - n ≤ erdos85Threshold m) :
    erdos85Threshold m ≤ erdos85Threshold n + 2 := by
  by_contra! big
  have mPos : 0 < m := by omega
  have below : erdos85Threshold m - 1 < erdos85Threshold m := by omega
  obtain ⟨G, highDegree, free⟩ := (belowThresholdIffFourCycleFree mPos).mp below
  let center : Fin m := ⟨0, mPos⟩
  have many : m - n - 1 ≤ (G.neighborFinset center).card := by
    rw [card_neighborFinset_eq_degree]
    exact (Nat.sub_le_sub_right close 1).trans (highDegree.trans (G.minDegree_le_degree _))
  obtain ⟨selected, selectedNearby, selectedCard⟩ := exists_subset_card_eq many
  have centerOutside : center ∉ selected := by
    intro member
    have loop := (G.mem_neighborFinset _ _).mp (selectedNearby member)
    exact loop.ne rfl
  let removed := insert center selected
  have exactCount : removed.card = m - n := by
    dsimp [removed]
    rw [card_insert_of_notMem centerOutside, selectedCard]
    omega
  have remaining : Fintype.card ↥(removedᶜ : Finset (Fin m)) = n := by
    rw [Fintype.card_coe, card_compl, Fintype.card_fin, exactCount]
    omega
  let index := (Fintype.equivFinOfCardEq remaining).symm
  let e : Fin n ↪ Fin m := index.toEmbedding.trans (Function.Embedding.subtype _)
  have rangeEq (v : Fin m) : v ∉ removed ↔ ∃ w, e w = v := by
    constructor
    · intro stays
      let u : ↥(removedᶜ : Finset (Fin m)) := ⟨v, mem_compl.mpr stays⟩
      obtain ⟨w, hw⟩ := index.surjective u
      exact ⟨w, congrArg Subtype.val hw⟩
    · rintro ⟨w, rfl⟩
      exact mem_compl.mp (index w).property
  let H := G.comap e
  have Hfree : ¬ (cycleGraph 4).IsContained H := by
    intro cycle
    exact free (cycle.trans ⟨(SimpleGraph.Embedding.comap e G).toCopy⟩)
  let : Nonempty (Fin n) := ⟨⟨0, positive⟩⟩
  have erasedNearby : removed.erase center ⊆ G.neighborFinset center := by
    intro w hw
    obtain ⟨different, deleted⟩ := mem_erase.mp hw
    exact selectedNearby ((mem_insert.mp deleted).resolve_left different)
  have Hlarge : erdos85Threshold n ≤ H.minDegree := by
    apply H.le_minDegree_of_forall_le_degree
    intro w
    have drop := degree_after_neighborhood_deletion G free center removed
      (mem_insert_self _ _) erasedNearby e rangeEq w
    change G.degree (e w) ≤ H.degree w + 2 at drop
    have original := G.minDegree_le_degree (e w)
    omega
  exact Hfree (erdos85ForcesAtThreshold n positive H Hlarge)

end FourCycleThreshold

#print axioms FourCycleThreshold.degree_after_neighborhood_deletion

#print axioms FourCycleThreshold.threshold_le_add_two_of_close
