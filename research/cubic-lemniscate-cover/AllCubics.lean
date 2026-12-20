import CubicPairCover
import RootCover

open scoped BigOperators

namespace CubicRadius

def Claim (a b c : ℂ) : Prop :=
  ∃ (k : ℕ) (center : Fin k → ℂ) (radius : Fin k → ℝ),
    (∀ i, 0 < radius i) ∧
      ({z : ℂ | dist z a * dist z b * dist z c ≤ 1} ⊆
        ⋃ i, Metric.closedBall (center i) (radius i)) ∧
      (∑ i, radius i) ≤ 2

private theorem oneBall {a b c center : ℂ}
    (h : ∀ z, dist z a * dist z b * dist z c ≤ 1 → dist z center ≤ 2) :
    Claim a b c := by
  refine ⟨1, fun _ => center, fun _ => 2, fun _ => by norm_num, ?_, by simp⟩
  exact fun z hz => Set.mem_iUnion.mpr ⟨0, Metric.mem_closedBall.mpr (h z hz)⟩

private theorem twoBalls {a b c left right : ℂ}
    (h : ∀ z, dist z a * dist z b * dist z c ≤ 1 →
      dist z left ≤ 3 / 2 ∨ dist z right ≤ 1 / 2) :
    Claim a b c := by
  let center : Fin 2 → ℂ := ![left, right]
  let radius : Fin 2 → ℝ := ![3 / 2, 1 / 2]
  refine ⟨2, center, radius, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [radius]
  · intro z hz
    rcases h z hz with hl | hr
    · exact Set.mem_iUnion.mpr ⟨0, Metric.mem_closedBall.mpr hl⟩
    · exact Set.mem_iUnion.mpr ⟨1, Metric.mem_closedBall.mpr hr⟩
  · norm_num [radius, Fin.sum_univ_two]

private theorem smallDiameter {a b c : ℂ} (ab : dist a b ≤ 7 / 3)
    (ac : dist a c ≤ 7 / 3) (bc : dist b c ≤ 7 / 3) :
    Claim a b c := by
  simpa only [Claim, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, norm_mul, dist_eq_norm] using
      cubic_roots_of_diameter_at_most_seven_thirds ab ac bc

private theorem nearMiddle {a b c : ℂ} (ab : dist a b ≤ 5 / 3)
    (bc : dist b c ≤ 5 / 3) (ac : 7 / 3 ≤ dist a c) :
    Claim a b c := by
  apply oneBall (center := b)
  intro z hz
  by_contra! outside
  have ha : (1 : ℝ) / 3 ≤ dist z a := by
    have h := dist_triangle z a b
    linarith
  have hc : (1 : ℝ) / 3 ≤ dist z c := by
    have h := dist_triangle z c b
    rw [dist_comm c b] at h
    linarith
  have lowerSum : (7 : ℝ) / 3 ≤ dist z a + dist z c := by
    have h := dist_triangle a z c
    rw [dist_comm a z] at h
    linarith
  have product : (2 : ℝ) / 3 ≤ dist z a * dist z c := by
    nlinarith only [lowerSum, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hc)]
  have large := mul_le_mul_of_nonneg_right product (dist_nonneg (x := z) (y := b))
  nlinarith only [large, hz, outside]

private theorem pairMidpoint {a b z : ℂ} (ab : dist a b ≤ 2)
    (h : dist z a * dist z b ≤ 5 / 4) : dist z ((a+b)/2) ≤ 3 / 2 := by
  rw [dist_eq_norm] at ab ⊢
  simp only [dist_eq_norm] at h
  have half : ‖(a-b)/2‖ ≤ 1 := by
    rw [norm_div]
    norm_num
    linarith
  have halfSq : ‖(a-b)/2‖ ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) half 2
  have eq : (z-(a+b)/2)^2 = (z-a)*(z-b)+((a-b)/2)^2 := by ring
  have bound := norm_add_le ((z-a)*(z-b)) (((a-b)/2)^2)
  rw [← eq, norm_pow, norm_pow, norm_mul] at bound
  nlinarith only [bound, halfSq, h, norm_nonneg (z-(a+b)/2)]

private theorem noMiddleAnnulus {r : ℝ} (hl : 1 / 2 ≤ r) (hu : r ≤ 4 / 5) :
    1 < r * (5/3-r) * (7/3-r) := by
  have shape := mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu))
    (show 0 ≤ 27/10-r by linarith)
  nlinarith only [shape, hu]

private theorem pairAndThird {a b c : ℂ} (ab : dist a b ≤ 2)
    (bc : 5 / 3 ≤ dist b c) (ac : 7 / 3 ≤ dist a c) : Claim a b c := by
  apply twoBalls (left := (a+b)/2) (right := c)
  intro z hz
  by_cases near : dist z c ≤ 1 / 2
  · exact Or.inr near
  by_cases far : 4 / 5 ≤ dist z c
  · apply Or.inl (pairMidpoint ab ?_)
    have upper := (mul_le_mul_of_nonneg_left far (mul_nonneg dist_nonneg dist_nonneg)).trans hz
    linarith
  · exfalso
    have hl : (1 : ℝ) / 2 ≤ dist z c := by linarith
    have hu : dist z c ≤ 4 / 5 := by linarith
    have lowerA : (7 : ℝ) / 3 - dist z c ≤ dist z a := by
      have h := dist_triangle a z c
      rw [dist_comm a z] at h
      linarith
    have lowerB : (5 : ℝ) / 3 - dist z c ≤ dist z b := by
      have h := dist_triangle b z c
      rw [dist_comm b z] at h
      linarith
    have lower := mul_le_mul_of_nonneg_right
      (mul_le_mul lowerA lowerB (by linarith) dist_nonneg)
      (dist_nonneg (x := z) (y := c))
    have contradiction := noMiddleAnnulus hl hu
    nlinarith only [lower, contradiction, hz]

private theorem separated {a b c : ℂ} (ab : 2 < dist a b)
    (ac : 2 < dist a c) (bc : 2 < dist b c) : Claim a b c := by
  have close {x y w z : ℂ} (xy : 2 < dist x y) (xw : 2 < dist x w)
      (hz : dist z x * dist z y * dist z w ≤ 1) (nearest : dist z x ≤ 1) :
      dist z x ≤ 1 / 2 := by
    by_contra! outside
    let r := dist z x
    have ty := dist_triangle x z y
    have tw := dist_triangle x z w
    rw [dist_comm x z] at ty tw
    have ay : 2-r < dist z y := by dsimp [r]; linarith
    have aw : 2-r < dist z w := by dsimp [r]; linarith
    have lo : (1 : ℝ)/2 < r := outside
    have hi : r ≤ 1 := nearest
    have rr : 0 < r := by linarith
    have linear : 0 < 2-r := by linarith
    have prod : (2-r)^2 < dist z y * dist z w := by
      rw [pow_two]
      calc
        (2-r) * (2-r) ≤ dist z y * (2-r) := mul_le_mul_of_nonneg_right ay.le linear.le
        _ < dist z y * dist z w := mul_lt_mul_of_pos_left aw (linear.trans ay)
    have interior : (1 : ℝ) ≤ r * (2-r)^2 := by
      have extra : 0 ≤ r*(3-r)-1 := by
        nlinarith only [mul_nonneg rr.le (show 0 ≤ 1-r by linarith), lo]
      nlinarith only [mul_nonneg (show 0 ≤ 1-r by linarith) extra]
    have bigger := mul_lt_mul_of_pos_left prod rr
    change r * dist z y * dist z w ≤ 1 at hz
    nlinarith only [bigger, interior, hz]
  let center : Fin 3 → ℂ := ![a, b, c]
  refine ⟨3, center, fun _ => 1/2, fun _ => by norm_num, ?_, by norm_num⟩
  intro z hz
  change dist z a * dist z b * dist z c ≤ 1 at hz
  by_cases ha : dist z a ≤ 1
  · exact Set.mem_iUnion.mpr ⟨0, Metric.mem_closedBall.mpr (close ab ac hz ha)⟩
  by_cases hb : dist z b ≤ 1
  · have h := close (x := b) (y := a) (w := c)
      (by rwa [dist_comm]) bc (by simpa only [mul_comm (dist z b) (dist z a)] using hz) hb
    exact Set.mem_iUnion.mpr ⟨1, Metric.mem_closedBall.mpr h⟩
  by_cases hc : dist z c ≤ 1
  · have h := close (x := c) (y := a) (w := b) (by rwa [dist_comm])
      (by rwa [dist_comm]) (by simpa only [mul_comm, mul_left_comm, mul_assoc] using hz) hc
    exact Set.mem_iUnion.mpr ⟨2, Metric.mem_closedBall.mpr h⟩
  exfalso
  have pair : (1 : ℝ) < dist z a * dist z b :=
    (show (1 : ℝ) < dist z a by linarith).trans_le
      (le_mul_of_one_le_right dist_nonneg (by linarith))
  have all : (1 : ℝ) < dist z a * dist z b * dist z c :=
    pair.trans_le
      (le_mul_of_one_le_right (mul_nonneg dist_nonneg dist_nonneg) (by linarith))
  exact all.not_ge hz

private theorem sortedCover (a b c : ℂ)
    (hs : dist a b ≤ dist b c) (ht : dist b c ≤ dist a c) :
    Claim a b c := by
  by_cases small : dist a c ≤ 7/3
  · exact smallDiameter (hs.trans (ht.trans small)) small (ht.trans small)
  by_cases close : dist a b ≤ 2
  · by_cases middle : dist b c ≤ 5/3
    · exact nearMiddle (hs.trans middle) middle (by linarith)
    · exact pairAndThird close (by linarith) (by linarith)
  · exact separated (by linarith) (by linarith) (by linarith)

theorem allRoots (a b c : ℂ) : Claim a b c := by
  by_cases hab : dist a b ≤ dist b c
  · by_cases hbc : dist b c ≤ dist a c
    · exact sortedCover a b c hab hbc
    by_cases hac : dist a b ≤ dist a c
    · have h := sortedCover b a c (by rwa [dist_comm b a]) (by linarith)
      simpa only [Claim, mul_comm, mul_left_comm, mul_assoc] using h
    · have h := sortedCover c a b (by rw [dist_comm c a]; linarith)
        (by rwa [dist_comm c b])
      simpa only [Claim, mul_comm, mul_left_comm, mul_assoc] using h
  · by_cases hac : dist a b ≤ dist a c
    · have h := sortedCover c b a (by rw [dist_comm c b, dist_comm b a]; linarith)
        (by rwa [dist_comm b a, dist_comm c a])
      simpa only [Claim, mul_comm, mul_left_comm, mul_assoc] using h
    by_cases hbc : dist b c ≤ dist a c
    · have h := sortedCover b c a (by rwa [dist_comm c a])
        (by rw [dist_comm c a, dist_comm b a]; linarith)
      simpa only [Claim, mul_comm, mul_left_comm, mul_assoc] using h
    · have h := sortedCover a c b (by rw [dist_comm c b]; linarith)
        (by rw [dist_comm c b]; linarith)
      simpa only [Claim, mul_comm, mul_left_comm, mul_assoc] using h

theorem monicCubic {p : Polynomial ℂ} (monic : p.Monic) (degree : p.natDegree = 3) :
    ∃ (k : ℕ) (center : Fin k → ℂ) (radius : Fin k → ℝ),
      (∀ i, 0 < radius i) ∧
      ({z : ℂ | ‖p.eval z‖ ≤ 1} ⊆ ⋃ i, Metric.closedBall (center i) (radius i)) ∧
      (∑ i, radius i) ≤ 2 := by
  have split := IsAlgClosed.splits p
  have num : p.roots.card = 3 := split.natDegree_eq_card_roots.symm.trans degree
  obtain ⟨a, b, c, roots⟩ := Multiset.card_eq_three.mp num
  obtain ⟨k, center, radius, positive, cover, total⟩ := allRoots a b c
  refine ⟨k, center, radius, positive, ?_, total⟩
  intro z hz
  apply cover
  have h : ‖p.eval z‖ ≤ 1 := hz
  rw [split.eval_eq_prod_roots z, monic.leadingCoeff, one_mul, roots, lemniscate_norm_prod] at h
  simpa [dist_eq_norm, mul_assoc] using h

#print axioms monicCubic

end CubicRadius
