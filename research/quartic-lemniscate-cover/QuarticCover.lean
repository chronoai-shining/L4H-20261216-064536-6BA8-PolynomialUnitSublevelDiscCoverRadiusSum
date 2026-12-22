import RootCover

open scoped BigOperators

namespace QuarticCover

private theorem product_gt_one {r s t u : ℝ}
    (hr : 1 / 2 < r) (hrs : r ≤ s) (hst : s ≤ t) (htu : t ≤ u)
    (hPair : 19 / 10 - r ≤ s) (hTriple : 16 / 15 ≤ t) :
    1 < r * s * t * u := by
  have combined (a : ℝ) (ha : a ≤ r) (hHalf : r ≤ 19 / 20) :
      a * (19 / 10 - a) ≤ r * s := by
    calc
      a * (19 / 10 - a) ≤ r * (19 / 10 - r) := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr ha)
          (show 0 ≤ 19 / 10 - r - a by linarith)]
      _ ≤ r * s := mul_le_mul_of_nonneg_left hPair (by linarith)
  by_cases hFirst : r ≤ 27 / 40
  · have hTail : (49 / 40 : ℝ) ≤ t := by linarith
    have hHead := combined (1 / 2) (by linarith) (by linarith)
    calc
      (1 : ℝ) < (1 / 2 * (19 / 10 - 1 / 2)) * (49 / 40) * (49 / 40) := by norm_num
      _ ≤ r * s * t * u := by
        gcongr
        linarith
  by_cases hSecond : r ≤ 4 / 5
  · have hTail : (11 / 10 : ℝ) ≤ t := by linarith
    have hHead := combined (27 / 40) (by linarith) (by linarith)
    calc
      (1 : ℝ) < (27 / 40 * (19 / 10 - 27 / 40)) * (11 / 10) * (11 / 10) := by norm_num
      _ ≤ r * s * t * u := by
        gcongr
        linarith
  by_cases hThird : r ≤ 19 / 20
  · have hHead := combined (4 / 5) (by linarith) hThird
    calc
      (1 : ℝ) < (4 / 5 * (19 / 10 - 4 / 5)) * (16 / 15) * (16 / 15) := by norm_num
      _ ≤ r * s * t * u := by
        gcongr
        linarith
  · have hr0 : 0 ≤ r := by linarith
    have hs0 : 0 ≤ s := hr0.trans hrs
    have ht0 : 0 ≤ t := hs0.trans hst
    calc
      (1 : ℝ) < (19 / 20) * (19 / 20) * (16 / 15) * (16 / 15) := by norm_num
      _ ≤ r * s * t * u := by gcongr <;> linarith

private theorem square_sum_three (x y w : ℂ) :
    ‖x - y‖ ^ 2 + ‖x - w‖ ^ 2 + ‖y - w‖ ^ 2 ≤
      3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖w‖ ^ 2) := by
  calc
    _ = 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖w‖ ^ 2) - ‖x + y + w‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im]
      ring
    _ ≤ _ := sub_le_self _ (sq_nonneg _)

theorem nearest_of_separated_four {z a b c d : ℂ}
    (hab : 19 / 10 ≤ dist a b) (hac : 19 / 10 ≤ dist a c) (hbc : 19 / 10 ≤ dist b c)
    (h₁ : ‖z - a‖ ≤ ‖z - b‖) (h₂ : ‖z - b‖ ≤ ‖z - c‖) (h₃ : ‖z - c‖ ≤ ‖z - d‖)
    (hProduct : ‖z - a‖ * ‖z - b‖ * ‖z - c‖ * ‖z - d‖ ≤ 1) :
    ‖z - a‖ ≤ 1 / 2 := by
  have hpair : 19 / 10 - ‖z - a‖ ≤ ‖z - b‖ := by
    have hTri := dist_triangle a z b
    rw [dist_comm a z, dist_eq_norm z a, dist_eq_norm z b] at hTri
    linarith
  have hTriple : 16 / 15 ≤ ‖z - c‖ := by
    by_contra! h
    have hGeom := square_sum_three (z - a) (z - b) (z - c)
    have normDiff (x y : ℂ) : ‖(z - x) - (z - y)‖ = dist x y := by
      rw [show (z - x) - (z - y) = y - x by ring, ← dist_eq_norm, dist_comm]
    simp only [normDiff] at hGeom
    have haSq : ‖z - a‖ ^ 2 ≤ (16 / 15 : ℝ) ^ 2 := by
      gcongr
      exact (h₁.trans h₂).trans h.le
    have hbSq : ‖z - b‖ ^ 2 ≤ (16 / 15 : ℝ) ^ 2 := by
      gcongr
      exact h₂.trans h.le
    have hcSq : ‖z - c‖ ^ 2 ≤ (16 / 15 : ℝ) ^ 2 := by gcongr
    have habSq : (19 / 10 : ℝ) ^ 2 ≤ dist a b ^ 2 := by gcongr
    have hacSq : (19 / 10 : ℝ) ^ 2 ≤ dist a c ^ 2 := by gcongr
    have hbcSq : (19 / 10 : ℝ) ^ 2 ≤ dist b c ^ 2 := by gcongr
    nlinarith only [hGeom, haSq, hbSq, hcSq, habSq, hacSq, hbcSq]
  by_contra! h
  exact (product_gt_one h h₁ h₂ h₃ hpair hTriple).not_ge hProduct

theorem mem_near_root {p : Polynomial ℂ} (hMonic : p.Monic) (hDegree : p.natDegree = 4)
    (hDistinct : p.roots.Nodup)
    (hSeparate : ∀ a ∈ p.roots, ∀ b ∈ p.roots, a ≠ b → 19 / 10 ≤ dist a b)
    {z : ℂ} (hz : ‖p.eval z‖ ≤ 1) :
    ∃ a ∈ p.roots, z ∈ Metric.closedBall a (1 / 2 : ℝ) := by
  classical
  let roots := p.roots
  have hCard : roots.card = 4 :=
    (IsAlgClosed.splits p).natDegree_eq_card_roots.symm.trans hDegree
  have chooseNearest (s : Multiset ℂ) (hs : 0 < s.card) :
      ∃ a ∈ s, ∀ b ∈ s, ‖z - a‖ ≤ ‖z - b‖ := by
    obtain ⟨candidate, hCandidate⟩ := Multiset.card_pos_iff_exists_mem.mp hs
    obtain ⟨a, ha, hMin⟩ := Finset.exists_min_image s.toFinset
      (fun a => ‖z - a‖) ⟨candidate, Multiset.mem_toFinset.mpr hCandidate⟩
    exact ⟨a, Multiset.mem_toFinset.mp ha, fun b hb => hMin b (Multiset.mem_toFinset.mpr hb)⟩
  obtain ⟨a, ha, hNearA⟩ := chooseNearest roots (by omega)
  let restA := roots.erase a
  have hRestA : restA.card = 3 := by
    rw [Multiset.card_erase_of_mem ha, hCard]
    rfl
  obtain ⟨b, hb, hNearB⟩ := chooseNearest restA (by omega)
  let restB := restA.erase b
  have hRestB : restB.card = 2 := by
    rw [Multiset.card_erase_of_mem hb, hRestA]
    rfl
  obtain ⟨c, hc, hNearC⟩ := chooseNearest restB (by omega)
  let restC := restB.erase c
  have hRestC : restC.card = 1 := by
    rw [Multiset.card_erase_of_mem hc, hRestB]
    rfl
  obtain ⟨d, hd⟩ := Multiset.card_eq_one.mp hRestC
  have hEq : roots = a ::ₘ b ::ₘ c ::ₘ {d} := by
    calc
      roots = a ::ₘ restA := (Multiset.cons_erase ha).symm
      _ = a ::ₘ b ::ₘ restB := congrArg (Multiset.cons a) (Multiset.cons_erase hb).symm
      _ = a ::ₘ b ::ₘ c ::ₘ restC :=
        congrArg (fun s => a ::ₘ b ::ₘ s) (Multiset.cons_erase hc).symm
      _ = _ := by rw [hd]
  have hbRoot : b ∈ roots := Multiset.mem_of_mem_erase hb
  have hcRestA : c ∈ restA := Multiset.mem_of_mem_erase hc
  have hcRoot : c ∈ roots := Multiset.mem_of_mem_erase hcRestA
  have hdRestC : d ∈ restC := by rw [hd]; simp
  have hdRestB : d ∈ restB := Multiset.mem_of_mem_erase hdRestC
  have hDistinctRoots : roots.Nodup := hDistinct
  rw [hEq] at hDistinctRoots
  have hAB : a ≠ b := by
    intro h
    exact hDistinctRoots.notMem (by simp [h])
  have hAC : a ≠ c := by
    intro h
    exact hDistinctRoots.notMem (by simp [h])
  have hBC : b ≠ c := by
    intro h
    exact (Multiset.nodup_cons.mp hDistinctRoots).2.notMem (by simp [h])
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots z, hMonic.leadingCoeff, one_mul,
    lemniscate_norm_prod] at hz
  change (roots.map (fun x => ‖z - x‖)).prod ≤ 1 at hz
  rw [hEq] at hz
  simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.map_singleton,
    Multiset.prod_singleton] at hz
  have hProduct : ‖z - a‖ * ‖z - b‖ * ‖z - c‖ * ‖z - d‖ ≤ 1 := by
    simpa only [mul_assoc] using hz
  refine ⟨a, ha, Metric.mem_closedBall.mpr ?_⟩
  rw [dist_eq_norm]
  exact nearest_of_separated_four (hSeparate a ha b hbRoot hAB) (hSeparate a ha c hcRoot hAC)
    (hSeparate b hbRoot c hcRoot hBC) (hNearA b hbRoot) (hNearB c hcRestA)
    (hNearC d hdRestB) hProduct

theorem cover_of_separation {p : Polynomial ℂ} (hMonic : p.Monic) (hDegree : p.natDegree = 4)
    (hDistinct : p.roots.Nodup)
    (hSeparate : ∀ a ∈ p.roots, ∀ b ∈ p.roots, a ≠ b → 19 / 10 ≤ dist a b) :
    ∃ center : Fin 4 → ℂ,
      ({z : ℂ | ‖p.eval z‖ ≤ 1} ⊆ ⋃ i, Metric.closedBall (center i) (1 / 2 : ℝ)) ∧
      (∑ _i : Fin 4, (1 / 2 : ℝ)) = 2 := by
  classical
  let R := p.roots.toFinset
  have hCard : R.card = 4 := (Multiset.toFinset_card_of_nodup hDistinct).trans
    ((IsAlgClosed.splits p).natDegree_eq_card_roots.symm.trans hDegree)
  let e : ↥R ≃ Fin 4 := Fintype.equivFinOfCardEq ((Fintype.card_coe R).trans hCard)
  refine ⟨fun i => (e.symm i).val, ?_, by norm_num⟩
  intro z hz
  obtain ⟨a, ha, hzBall⟩ := mem_near_root hMonic hDegree hDistinct hSeparate hz
  refine Set.mem_iUnion.mpr ⟨e ⟨a, Multiset.mem_toFinset.mpr ha⟩, ?_⟩
  simpa using hzBall

end QuarticCover
