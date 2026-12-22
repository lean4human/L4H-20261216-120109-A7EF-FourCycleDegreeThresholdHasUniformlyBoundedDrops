import Target

open SimpleGraph

theorem erdos85ForcesAtThreshold (n : ℕ) (hn : 0 < n) :
    erdos85ForcesFourCycle n (erdos85Threshold n) :=
  Nat.sInf_mem (erdos85ForcingDegrees_nonempty n hn)

open scoped Classical in
theorem degreeDeleteLast {n : ℕ} (G : SimpleGraph (Fin (n+1))) (v : Fin n) :
    G.degree v.castSucc ≤ (G.comap Fin.castSucc).degree v + 1 := by
  let H := G.comap Fin.castSucc
  let e : Fin n ↪ Fin (n+1) := ⟨Fin.castSucc,Fin.castSucc_injective n⟩
  let choices := (H.neighborFinset v).map e
  have hsubset : G.neighborFinset v.castSucc ⊆ insert (Fin.last n) choices := by
    intro w
    refine Fin.lastCases ?_ (fun u => ?_) w
    · intro _
      exact Finset.mem_insert_self _ _
    · intro hw
      refine Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u,?_,rfl⟩)
      rw [mem_neighborFinset] at hw ⊢
      exact hw
  calc
    _ ≤ (insert (Fin.last n) choices).card := Finset.card_le_card hsubset
    _ ≤ choices.card + 1 := Finset.card_insert_le _ _
    _ = _ := by simp [choices, H]

theorem erdos85Threshold_succ_le {n : ℕ} (hn : 0 < n) :
    erdos85Threshold (n+1) ≤ erdos85Threshold n + 1 := by
  classical
  apply Nat.sInf_le
  change erdos85ForcesFourCycle (n+1) _
  intro G hG
  let H := G.comap Fin.castSucc
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hmin : erdos85Threshold n ≤ H.minDegree := by
    apply H.le_minDegree_of_forall_le_degree
    intro v
    have hle := G.minDegree_le_degree v.castSucc
    have hdrop := degreeDeleteLast G v
    change G.degree v.castSucc ≤ H.degree v + 1 at hdrop
    omega
  have hcycle := erdos85ForcesAtThreshold n hn H hmin
  have e : H ↪g G := {
    toFun := Fin.castSucc
    inj' := Fin.castSucc_injective n
    map_rel_iff' := Iff.rfl }
  exact hcycle.trans ⟨e.toCopy⟩

#print axioms erdos85Threshold_succ_le

open scoped Classical in
theorem belowThresholdIffFourCycleFree {n k : ℕ} (hn : 0 < n) :
    k < erdos85Threshold n ↔
      ∃ G : SimpleGraph (Fin n), k ≤ G.minDegree ∧ ¬ (cycleGraph 4).IsContained G := by
  classical
  constructor
  · intro h
    by_contra! hnone
    have hforce : erdos85ForcesFourCycle n k := by
      intro G hmin
      exact hnone G hmin
    have hle : erdos85Threshold n ≤ k := Nat.sInf_le hforce
    omega
  · rintro ⟨G,hmin,hfree⟩
    by_contra! h
    exact hfree (erdos85ForcesAtThreshold n hn G (h.trans hmin))

#print axioms belowThresholdIffFourCycleFree
