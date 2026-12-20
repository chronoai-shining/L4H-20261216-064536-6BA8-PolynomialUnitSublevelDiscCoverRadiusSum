import RootCover

namespace LemniscateCentroid

private theorem multiset_prod_lower {t : ℝ} (ht : 0 ≤ t) (s : Multiset ℝ)
    (lower : ∀ x ∈ s, t ≤ x) :
    t^(s.card-1) * (s.sum - (s.card-1 : ℕ)*t) ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hx := lower x (Multiset.mem_cons_self _ _)
    have hs (y : ℝ) (hy : y ∈ s) : t ≤ y := lower y (Multiset.mem_cons_of_mem hy)
    by_cases empty : s = 0
    · subst s
      simp
    have cardPos : 0 < s.card := Multiset.card_pos.mpr empty
    have powerLower : t^s.card ≤ s.prod := by
      simpa using (Multiset.prod_map_le_prod_map₀ (s := s)
        (fun _ => t) (fun y => y) (fun _ _ => ht) hs)
    have first := mul_le_mul_of_nonneg_left (ih hs) ht
    have second := mul_le_mul_of_nonneg_left powerLower (sub_nonneg.mpr hx)
    have nextPow : t * t^(s.card-1) = t^s.card := by
      rw [← pow_succ', show s.card - 1 + 1 = s.card by omega]
    have cardCast : ((s.card-1 : ℕ) : ℝ) = (s.card : ℝ)-1 :=
      by exact_mod_cast Nat.cast_sub (show 1 ≤ s.card by omega)
    simp only [Multiset.card_cons, Nat.add_sub_cancel, Multiset.sum_cons, Multiset.prod_cons]
    rw [← mul_assoc, nextPow, cardCast] at first
    calc
      t^s.card * (x + s.sum - (s.card : ℝ)*t) =
        t^s.card * (s.sum - ((s.card : ℝ)-1)*t) + (x-t)*t^s.card := by ring
      _ ≤ t*s.prod + (x-t)*s.prod := add_le_add first second
      _ = x*s.prod := by ring

private theorem sum_distances_lower (s : Multiset ℂ) (z center : ℂ)
    (balance : (s.map (fun a => a-center)).sum = 0) :
    (s.card : ℝ) * dist z center ≤ (s.map (fun a => dist z a)).sum := by
  have eq : (s.map (fun a => z-a)).sum = (s.card : ℂ)*(z-center) := by
    have ids : (fun a : ℂ => z-a) = fun a => (z-center) + -(a-center) := by
      funext a
      ring
    rw [ids, Multiset.sum_map_add, Multiset.sum_map_neg, balance]
    simp [nsmul_eq_mul]
  have bound := norm_multiset_sum_le (s.map (fun a => z-a))
  rw [eq, norm_mul, Complex.norm_natCast] at bound
  simpa [dist_eq_norm] using bound

theorem cover_of_centroid_product_bound {p : Polynomial ℂ} (monic : p.Monic)
    (degree : 0 < p.natDegree) {center : ℂ} {t : ℝ} (ht : 0 < t)
    (balance : (p.roots.map (fun a => a-center)).sum = 0)
    (cluster : ∀ a ∈ p.roots, dist a center ≤ 2-t)
    (threshold : 1 ≤ t^(p.natDegree-1) *
      (2*(p.natDegree : ℝ) - (p.natDegree-1 : ℕ)*t)) :
    {z : ℂ | ‖p.eval z‖ ≤ 1} ⊆ Metric.closedBall center 2 := by
  intro z hz
  apply Metric.mem_closedBall.mpr
  by_contra! outside
  let dists := p.roots.map (fun a => dist z a)
  have lower : ∀ x ∈ dists, t ≤ x := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
    have h := dist_triangle z a center
    have hcluster := cluster a ha
    linarith
  have card : dists.card = p.natDegree := by
    rw [Multiset.card_map, ← (IsAlgClosed.splits p).natDegree_eq_card_roots]
  have size : 2 * (p.natDegree : ℝ) < dists.sum := by
    have hs := sum_distances_lower p.roots z center balance
    rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots] at hs
    have hp := mul_lt_mul_of_pos_left outside (show 0 < (p.natDegree : ℝ) by exact_mod_cast degree)
    simpa only [mul_comm (p.natDegree : ℝ) 2] using hp.trans_le hs
  have prod := multiset_prod_lower ht.le dists lower
  rw [card] at prod
  have powerPos : 0 < t^(p.natDegree-1) := pow_pos ht _
  have step := mul_lt_mul_of_pos_left
    (sub_lt_sub_right size ((p.natDegree-1 : ℕ)*t)) powerPos
  have tooLarge : 1 < dists.prod := threshold.trans_lt (step.trans_le prod)
  have prev : ‖p.eval z‖ ≤ 1 := hz
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots z, monic.leadingCoeff, one_mul,
    lemniscate_norm_prod] at prev
  exact tooLarge.not_ge (by simpa [dists, dist_eq_norm] using prev)

theorem cover_of_centroid_radius {p : Polynomial ℂ} (monic : p.Monic)
    (degree : 2 ≤ p.natDegree) {center : ℂ}
    (balance : (p.roots.map (fun a => a-center)).sum = 0)
    (cluster : ∀ a ∈ p.roots, dist a center ≤ 1 + 1/(p.natDegree : ℝ)) :
    {z : ℂ | ‖p.eval z‖ ≤ 1} ⊆ Metric.closedBall center 2 := by
  let n := p.natDegree
  let t : ℝ := 1 - 1/(n : ℝ)
  have hn : 0 < (n : ℝ) := by
    have h : 0 < n := by omega
    exact_mod_cast h
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast degree
  have ht : 0 < t := by
    dsimp [t]
    have h := (div_lt_one (by positivity : (0 : ℝ) < n)).2 (show (1 : ℝ) < n by linarith)
    linarith
  have htUpper : t ≤ 1 := sub_le_self _ (by positivity)
  apply cover_of_centroid_product_bound monic (by omega) ht balance
  · intro a ha
    have cl := cluster a ha
    dsimp [t, n]
    linarith
  change 1 ≤ t^(n-1) * (2*(n : ℝ) - (n-1 : ℕ)*t)
  have cast : ((n-1 : ℕ) : ℝ) = (n : ℝ)-1 := by
    exact_mod_cast Nat.cast_sub (show 1 ≤ n by omega)
  have bernoulli := one_add_mul_sub_le_pow (a := t) (by linarith : -1 ≤ t) (n-1)
  have linear : (1 : ℝ) + ((n-1 : ℕ) : ℝ)*(t-1) = 1/(n : ℝ) := by
    rw [cast]
    dsimp [t]
    field_simp
    ring
  rw [linear] at bernoulli
  have wide : (n : ℝ) ≤ 2*(n : ℝ) - (n-1 : ℕ)*t := by
    rw [cast]
    nlinarith only [mul_nonneg (sub_nonneg.mpr htUpper) (show 0 ≤ (n : ℝ)-1 by linarith), hn]
  calc
    1 = (1/(n : ℝ)) * n := by field_simp
    _ ≤ t^(n-1) * (2*(n : ℝ) - (n-1 : ℕ)*t) :=
      mul_le_mul bernoulli wide hn.le (pow_nonneg ht.le _)

noncomputable def rootCentroid (p : Polynomial ℂ) : ℂ :=
  p.roots.sum / (p.natDegree : ℂ)

theorem cover_at_rootCentroid {p : Polynomial ℂ} (monic : p.Monic)
    (degree : 2 ≤ p.natDegree)
    (cluster : ∀ a ∈ p.roots, dist a (rootCentroid p) ≤ 1 + 1/(p.natDegree : ℝ)) :
    {z : ℂ | ‖p.eval z‖ ≤ 1} ⊆ Metric.closedBall (rootCentroid p) 2 := by
  apply cover_of_centroid_radius monic degree _ cluster
  have convert : (fun a : ℂ => a - rootCentroid p) = fun a => a + -rootCentroid p := by
    funext a
    rw [sub_eq_add_neg]
  rw [convert, Multiset.sum_map_add]
  simp only [Multiset.map_id', Multiset.map_const', Multiset.sum_replicate,
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots, nsmul_eq_mul, rootCentroid]
  have nonzero : (p.natDegree : ℂ) ≠ 0 := by
    exact_mod_cast (show p.natDegree ≠ 0 by omega)
  field_simp
  ring

#print axioms cover_of_centroid_product_bound
#print axioms cover_of_centroid_radius
#print axioms cover_at_rootCentroid

end LemniscateCentroid
