import Target

private theorem midpoint_pair_bound {a b z : ℂ} (pair : dist a b ≤ 2)
    (value : ‖(z - a) * (z - b)‖ ≤ 1) :
    z ∈ Metric.closedBall ((a + b) / 2) ((3 : ℝ) / 2) := by
  have half : ‖(a - b) / 2‖ ≤ 1 := by
    rw [dist_eq_norm] at pair
    rw [norm_div]
    norm_num
    linarith
  have squares : (z - (a + b) / 2) ^ 2 =
      (z - a) * (z - b) + ((a - b) / 2) ^ 2 := by ring
  have triangle := norm_add_le ((z - a) * (z - b)) (((a - b) / 2) ^ 2)
  rw [← squares, norm_pow, norm_pow] at triangle
  have halfSquare : ‖(a - b) / 2‖ ^ 2 ≤ 1 := by
    calc
      _ ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) half _
      _ = 1 := by simp
  rw [Metric.mem_closedBall, dist_eq_norm]
  nlinarith [sq_nonneg (‖z - (a + b) / 2‖ - 3 / 2)]

theorem cubic_pair_and_isolated_root {a b c : ℂ}
    (pair : dist a b ≤ 2) (aloneA : 2 ≤ dist c a) (aloneB : 2 ≤ dist c b) :
    ∃ (k : ℕ) (center : Fin k → ℂ) (radius : Fin k → ℝ),
      (∀ i, 0 < radius i) ∧
      ({z : ℂ | ‖(((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)) *
        (Polynomial.X - Polynomial.C c)).eval z‖ ≤ 1} ⊆
          ⋃ i, Metric.closedBall (center i) (radius i)) ∧
      (∑ i, radius i) ≤ 2 := by
  let center : Fin 2 → ℂ := ![(a + b) / 2, c]
  let radius : Fin 2 → ℝ := ![(3 : ℝ) / 2, (1 : ℝ) / 2]
  refine ⟨2, center, radius, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [radius]
  · intro z hz
    simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, norm_mul] at hz
    by_cases nearC : ‖z - c‖ ≤ (1 : ℝ) / 2
    · exact Set.mem_iUnion.mpr ⟨1, by simpa [center, radius, Metric.mem_closedBall, dist_eq_norm] using nearC⟩
    by_cases farC : 1 ≤ ‖z - c‖
    · have hx : ‖(z - a) * (z - b)‖ ≤ 1 := by
        rw [norm_mul]
        exact (le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) farC).trans hz
      exact Set.mem_iUnion.mpr ⟨0, midpoint_pair_bound pair hx⟩
    exfalso
    let r := ‖z - c‖
    have rHalf : (1 : ℝ) / 2 < r := lt_of_not_ge nearC
    have rOne : r < 1 := lt_of_not_ge farC
    have aTriangle := dist_triangle c z a
    have bTriangle := dist_triangle c z b
    rw [dist_comm c z, dist_eq_norm z c, dist_eq_norm z a] at aTriangle
    rw [dist_comm c z, dist_eq_norm z c, dist_eq_norm z b] at bTriangle
    have aLower : 2 - r ≤ ‖z - a‖ := by
      change 2 - ‖z-c‖ ≤ _
      linarith
    have bLower : 2 - r ≤ ‖z - b‖ := by
      change 2 - ‖z-c‖ ≤ _
      linarith
    have both : (2-r) * (2-r) ≤ ‖z-a‖ * ‖z-b‖ :=
      mul_le_mul aLower bLower (by linarith) (norm_nonneg _)
    have positive : 0 < r * (3-r) - 1 := by
      have h := mul_pos (show 0 < r by linarith) (show 0 < 1-r by linarith)
      nlinarith
    have factor := mul_pos (show 0 < 1-r by linarith) positive
    have tooLarge : 1 < (2-r)*(2-r)*r := by nlinarith
    exact (tooLarge.not_ge ((mul_le_mul_of_nonneg_right both (norm_nonneg _)).trans hz))
  · norm_num [radius, Fin.sum_univ_two]

#print axioms cubic_pair_and_isolated_root

private lemma cubic_centroid_dist (a b c : ℂ) (ab : dist a b ≤ 7 / 3) (ac : dist a c ≤ 7 / 3) :
    dist a ((a+b+c)/3) ≤ (14 : ℝ)/9 := by
  rw [dist_eq_norm] at ab ac ⊢
  have same : a - (a+b+c)/3 = ((a-b)+(a-c))/3 := by ring
  rw [same, norm_div]
  have upper := norm_add_le (a-b) (a-c)
  norm_num
  linarith

theorem cubic_roots_of_diameter_at_most_seven_thirds {a b c : ℂ}
    (ab : dist a b ≤ 7 / 3) (ac : dist a c ≤ 7 / 3) (bc : dist b c ≤ 7 / 3) :
    ∃ (k : ℕ) (center : Fin k → ℂ) (radius : Fin k → ℝ),
      (∀ i, 0 < radius i) ∧
      ({z : ℂ | ‖(((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)) *
        (Polynomial.X - Polynomial.C c)).eval z‖ ≤ 1} ⊆
          ⋃ i, Metric.closedBall (center i) (radius i)) ∧
      (∑ i, radius i) ≤ 2 := by
  let mid : ℂ := (a+b+c)/3
  refine ⟨1, fun _ => mid, fun _ => 2, fun _ => by norm_num, ?_, by simp⟩
  intro z hz
  refine Set.mem_iUnion.mpr ⟨0, Metric.mem_closedBall.mpr ?_⟩
  change dist z mid ≤ 2
  by_contra! outside
  have aRadius : dist a mid ≤ (14 : ℝ)/9 := cubic_centroid_dist a b c ab ac
  have bRadius : dist b mid ≤ (14 : ℝ)/9 := by
    have h := cubic_centroid_dist b a c (by rwa [dist_comm]) bc
    simpa [mid, add_comm b a] using h
  have cRadius : dist c mid ≤ (14 : ℝ)/9 := by
    have h := cubic_centroid_dist c a b (by rwa [dist_comm]) (by rwa [dist_comm])
    have eq : (c+a+b)/3 = mid := by dsimp [mid]; ring
    rwa [eq] at h
  have ds (x : ℂ) (close : dist x mid ≤ (14 : ℝ) / 9) : (4 : ℝ) / 9 ≤ ‖z-x‖ := by
    have h := dist_triangle z x mid
    rw [dist_eq_norm z x] at h
    linarith
  have ha := ds a aRadius
  have hb := ds b bRadius
  have hc := ds c cRadius
  have sum : 6 ≤ ‖z-a‖ + ‖z-b‖ + ‖z-c‖ := by
    have expr : 3 * (z-mid) = ((z-a)+(z-b))+(z-c) := by dsimp [mid]; ring
    have pairNorm := norm_add_le (z-a) (z-b)
    have whole := norm_add_le ((z-a)+(z-b)) (z-c)
    rw [← expr, norm_mul, ← dist_eq_norm] at whole
    norm_num at whole
    linarith
  have lower :
      ((4 : ℝ)/9)^2 * (‖z-a‖ + ‖z-b‖ + ‖z-c‖ - 2*((4 : ℝ)/9)) ≤
        ‖z-a‖ * ‖z-b‖ * ‖z-c‖ := by
    have ax := sub_nonneg.mpr ha
    have bx := sub_nonneg.mpr hb
    have cx := sub_nonneg.mpr hc
    nlinarith only [mul_nonneg ax bx, mul_nonneg ax cx, mul_nonneg bx cx,
      mul_nonneg (mul_nonneg ax bx) cx]
  simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, norm_mul] at hz
  nlinarith only [sum, lower, hz]

#print axioms cubic_roots_of_diameter_at_most_seven_thirds
