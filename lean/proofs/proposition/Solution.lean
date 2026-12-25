import Target

-- The score is the negative weight crossing from A to its complement.
noncomputable def PartitionScore.value {N : ℕ} (a : Fin N → Fin N → ℝ)
    (A : Finset (Fin N)) : ℝ :=
  (∑ j ∈ A, ∑ i ∈ A, a i j) - ∑ j ∈ A, ∑ i, a i j

-- Inserting x adds both orientations of each new internal edge.
theorem PartitionScore.insert_value {N : ℕ} (a : Fin N → Fin N → ℝ)
    (hsym : ∀ i j, a i j = a j i) (hdiag : ∀ i, a i i = 0)
    (D : Finset (Fin N)) (x : Fin N) (hx : x ∉ D) :
    PartitionScore.value a (insert x D) =
      PartitionScore.value a D + 2 * (∑ i ∈ D, a i x) - ∑ i, a i x := by
  have hrow : (∑ j ∈ D, a x j) = ∑ i ∈ D, a i x :=
    Finset.sum_congr rfl fun j _ => hsym x j
  unfold PartitionScore.value
  simp only [Finset.sum_insert hx, hdiag, Finset.sum_add_distrib, hrow]
  ring

theorem wishpool_solution : wishpool_target_prop := by
  intro m n _hm _hn a hsym hdiag s t hs ht
  let U : Finset (Fin (m + n + 1)) := Finset.univ
  have hsize : m + 1 ≤ U.card := by
    simp only [U, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image (U.powersetCard (m + 1))
    (PartitionScore.value a) (Finset.powersetCard_nonempty.mpr hsize)
  have hcard : A.card = m + 1 := (Finset.mem_powersetCard.mp hA).2
  obtain ⟨x, hx, hxs⟩ := hs A hcard
  let D := A.erase x
  have hD : D.card = m := by
    rw [show D = A.erase x from rfl, Finset.card_erase_of_mem hx, hcard]
    omega
  have hc : Dᶜ.card = n + 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hD]
    omega
  obtain ⟨y, hy, hyt⟩ := ht Dᶜ hc
  have hxD : x ∉ D := Finset.notMem_erase _ _
  have hyD : y ∉ D := Finset.mem_compl.mp hy
  have hxA : insert x D = A := Finset.insert_erase hx
  have hxs' : (∑ i ∈ D, a i x) ≤ s := by
    rw [← hxA, Finset.sum_insert hxD, hdiag, zero_add] at hxs
    exact hxs
  have htrial : insert y D ∈ U.powersetCard (m + 1) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_insert_of_notMem hyD, hD]⟩
  have hcompare := hmax _ htrial
  rw [← hxA, PartitionScore.insert_value a hsym hdiag D y hyD,
    PartitionScore.insert_value a hsym hdiag D x hxD] at hcompare
  have hsplit := Finset.sum_add_sum_compl D (fun i => a i y)
  by_cases h : (∑ i, a i x) ≤ s + t
  · exact ⟨x, h⟩
  · exact ⟨y, by linarith only [h, hxs', hyt, hcompare, hsplit]⟩
