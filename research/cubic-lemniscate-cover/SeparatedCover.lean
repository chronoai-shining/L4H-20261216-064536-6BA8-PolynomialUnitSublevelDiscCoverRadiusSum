import RootCover

open scoped BigOperators

private theorem count_le_pow_two (k : ℕ) : (k : ℝ) + 1 ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.cast_succ, pow_succ]
    linarith [show (0 : ℝ) ≤ k by positivity]

/-- A point in the unit sublevel set cannot lie in this annulus about a nearest root. -/
private theorem separated_annulus {m : ℕ} (hm : 2 ≤ m) {t : ℝ}
    (hlt : (1 / 2 ^ (m - 1) : ℝ) < t) (ht : t < 1) :
    1 < t * (2 - t) ^ m := by
  have htpos : 0 < t := lt_trans (by positivity) hlt
  by_cases small : (m : ℝ) * t ≤ 1
  · have hBernoulli := one_add_mul_le_pow (a := -t / 2) (by linarith) m
    have hhalf : (1 / 2 : ℝ) ≤ (1 - t / 2) ^ m := by
      calc
        (1 / 2 : ℝ) ≤ 1 + (m : ℝ) * (-t / 2) := by linarith
        _ ≤ (1 - t / 2) ^ m := by simpa [sub_eq_add_neg, neg_div] using hBernoulli
    have lower : (2 : ℝ) ^ (m - 1) ≤ (2 - t) ^ m := by
      conv_rhs => rw [show (2 : ℝ) - t = 2 * (1 - t / 2) by ring, mul_pow]
      have heq : (2 : ℝ) ^ m = 2 ^ (m - 1) * 2 := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      rw [heq, mul_assoc]
      exact le_mul_of_one_le_right (by positivity) (by linarith)
    have hs := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ (m - 1))).mp hlt
    calc
      1 < t * 2 ^ (m - 1) := by simpa [mul_comm] using hs
      _ ≤ t * (2 - t) ^ m := mul_le_mul_of_nonneg_left lower htpos.le
  · have hBernoulli := one_add_mul_le_pow (a := 1 - t) (by linarith) m
    have shape := mul_pos (sub_pos.mpr ht) (sub_pos.mpr (lt_of_not_ge small))
    calc
      (1 : ℝ) < t * (1 + (m : ℝ) * (1 - t)) := by nlinarith only [shape]
      _ ≤ t * (2 - t) ^ m := by
        apply mul_le_mul_of_nonneg_left _ htpos.le
        convert hBernoulli using 1
        ring

private theorem unit_antipodes {z a b : ℂ}
    (ha : ‖z - a‖ = 1) (hb : ‖z - b‖ = 1) (hab : 2 ≤ dist a b) :
    (z - a) + (z - b) = 0 := by
  have h := parallelogram_law_with_norm ℝ (z - a) (z - b)
  have hd : ‖(z - a) - (z - b)‖ = dist a b := by
    rw [show (z - a) - (z - b) = b - a by ring, ← dist_eq_norm, dist_comm]
  rw [ha, hb, hd] at h
  apply norm_eq_zero.mp
  nlinarith only [hab, h, norm_nonneg ((z - a) + (z - b))]

theorem lemniscate_mem_separated_root_disc {p : Polynomial ℂ}
    (monic : p.Monic) (degree : 3 ≤ p.natDegree) (unrepeated : p.roots.Nodup)
    (separate : ∀ a ∈ p.roots, ∀ b ∈ p.roots, a ≠ b → 2 ≤ dist a b)
    {z : ℂ} (hz : ‖p.eval z‖ ≤ 1) :
    ∃ a ∈ p.roots, z ∈ Metric.closedBall a (1 / 2 ^ (p.natDegree - 2) : ℝ) := by
  classical
  have cardRoots := (IsAlgClosed.splits p).natDegree_eq_card_roots
  obtain ⟨b, hb, hzb⟩ := lemniscate_mem_root_unit_disc monic (by omega) hz
  obtain ⟨a, ha, least⟩ := Finset.exists_min_image p.roots.toFinset
    (fun a => ‖z - a‖) ⟨b, Multiset.mem_toFinset.mpr hb⟩
  have haRoot := Multiset.mem_toFinset.mp ha
  have leastRoot (u : ℂ) (hu : u ∈ p.roots) : ‖z - a‖ ≤ ‖z - u‖ :=
    least u (Multiset.mem_toFinset.mpr hu)
  have atMostOne : ‖z - a‖ ≤ 1 := by
    have h := Metric.mem_closedBall.mp hzb
    rw [dist_eq_norm] at h
    exact (leastRoot b hb).trans h
  have product : (p.roots.map (fun u => ‖z-u‖)).prod ≤ 1 := by
    rw [(IsAlgClosed.splits p).eval_eq_prod_roots z, monic.leadingCoeff, one_mul,
      lemniscate_norm_prod] at hz
    exact hz
  let rest := p.roots.erase a
  have erase_a : a ::ₘ rest = p.roots := Multiset.cons_erase haRoot
  have cardRest : rest.card = p.natDegree - 1 := by
    rw [cardRoots, Multiset.card_erase_of_mem haRoot, Nat.pred_eq_sub_one]
  have restRoot (u : ℂ) (hu : u ∈ rest) : u ∈ p.roots :=
    Multiset.mem_of_mem_erase hu
  have aNe (u : ℂ) (hu : u ∈ rest) : a ≠ u := by
    rintro rfl
    exact unrepeated.notMem_erase hu
  have strictOne : ‖z - a‖ < 1 := by
    by_contra! h
    have allAtLeast (u : ℂ) (hu : u ∈ p.roots) : 1 ≤ ‖z-u‖ :=
      h.trans (leastRoot u hu)
    have allOne (u : ℂ) (hu : u ∈ p.roots) : ‖z-u‖ = 1 := by
      have lower : 1 ≤ ((p.roots.erase u).map fun v => ‖z-v‖).prod := by
        simpa using (Multiset.prod_map_le_prod_map₀ (s := p.roots.erase u)
          (fun _ => (1 : ℝ)) (fun v => ‖z-v‖) (fun _ _ => zero_le_one)
          (fun v hv => allAtLeast v (Multiset.mem_of_mem_erase hv)))
      have upper := product
      rw [← Multiset.cons_erase hu, Multiset.map_cons, Multiset.prod_cons] at upper
      exact le_antisymm ((le_mul_of_one_le_right (norm_nonneg _) lower).trans upper)
        (allAtLeast u hu)
    obtain ⟨v, hv⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < rest.card by omega)
    have restNodup := (Multiset.nodup_cons.mp (erase_a ▸ unrepeated :
      (a ::ₘ rest).Nodup)).2
    have cardErase : (rest.erase v).card = rest.card - 1 :=
      Multiset.card_erase_of_mem hv
    obtain ⟨w, hw'⟩ := Multiset.card_pos_iff_exists_mem.mp
      (show 0 < (rest.erase v).card by omega)
    have hw : w ∈ rest := Multiset.mem_of_mem_erase hw'
    have vNeW : v ≠ w := by
      rintro rfl
      exact restNodup.notMem_erase hw'
    have hvOpp := unit_antipodes (allOne a haRoot) (allOne v (restRoot v hv))
      (separate a haRoot v (restRoot v hv) (aNe v hv))
    have hwOpp := unit_antipodes (allOne a haRoot) (allOne w (restRoot w hw))
      (separate a haRoot w (restRoot w hw) (aNe w hw))
    exact vNeW (by linear_combination hwOpp - hvOpp)
  have far (u : ℂ) (hu : u ∈ rest) : 2 - ‖z-a‖ ≤ ‖z-u‖ := by
    have tri := dist_triangle a z u
    rw [dist_comm a z, dist_eq_norm z a, dist_eq_norm z u] at tri
    linarith [separate a haRoot u (restRoot u hu) (aNe u hu)]
  have compare : (2 - ‖z-a‖) ^ (p.natDegree - 1) ≤
      (rest.map fun u => ‖z-u‖).prod := by
    rw [← cardRest]
    simpa using (Multiset.prod_map_le_prod_map₀ (s := rest)
      (fun _ => 2 - ‖z-a‖) (fun u => ‖z-u‖) (fun _ _ => by linarith) far)
  refine ⟨a, haRoot, Metric.mem_closedBall.mpr ?_⟩
  rw [dist_eq_norm]
  by_contra! greater
  have exponent : p.natDegree - 1 - 1 = p.natDegree - 2 := by omega
  have strict := separated_annulus (m := p.natDegree - 1) (by omega)
    (by simpa only [exponent] using greater) strictOne
  rw [← erase_a, Multiset.map_cons, Multiset.prod_cons] at product
  exact (strict.trans_le (mul_le_mul_of_nonneg_left compare (norm_nonneg _))).not_ge product

theorem lemniscate_cover_separated_two {p : Polynomial ℂ}
    (monic : p.Monic) (degree : 3 ≤ p.natDegree) (unrepeated : p.roots.Nodup)
    (separate : ∀ a ∈ p.roots, ∀ b ∈ p.roots, a ≠ b → 2 ≤ dist a b) :
    ∃ (k : ℕ) (center : Fin k → ℂ) (radius : Fin k → ℝ),
      k = p.natDegree ∧ (∀ i, radius i = (1 / 2 ^ (p.natDegree - 2) : ℝ)) ∧
      (∀ i, 0 < radius i) ∧
      ({z : ℂ | ‖p.eval z‖ ≤ 1} ⊆ ⋃ i, Metric.closedBall (center i) (radius i)) ∧
      (∑ i, radius i) = (p.natDegree : ℝ) / 2 ^ (p.natDegree - 2) := by
  classical
  let R := p.roots.toFinset
  have card : R.card = p.natDegree :=
    (Multiset.toFinset_card_of_nodup unrepeated).trans
      (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
  let e : ↥R ≃ Fin p.natDegree := Fintype.equivFinOfCardEq
    ((Fintype.card_coe R).trans card)
  refine ⟨p.natDegree, fun i => (e.symm i).val, fun _ => _, rfl, fun _ => rfl,
    fun _ => by positivity, ?_, ?_⟩
  · intro z hz
    obtain ⟨a, ha, ball⟩ := lemniscate_mem_separated_root_disc
      monic degree unrepeated separate hz
    refine Set.mem_iUnion.mpr ⟨e ⟨a, Multiset.mem_toFinset.mpr ha⟩, ?_⟩
    simpa using ball
  · simp [div_eq_mul_inv]

theorem lemniscate_separated_total_bound {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ) / 2 ^ (n - 2) ≤ if n = 3 then 3 / 2 else 1 := by
  split_ifs with h
  · norm_num [h]
  · apply (div_le_one (by positivity)).mpr
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    rw [show k + 4 - 2 = k + 2 by omega, pow_add]
    norm_num
    linarith [count_le_pow_two k, show (0 : ℝ) ≤ k by positivity]

#print axioms lemniscate_cover_separated_two
#print axioms lemniscate_separated_total_bound
