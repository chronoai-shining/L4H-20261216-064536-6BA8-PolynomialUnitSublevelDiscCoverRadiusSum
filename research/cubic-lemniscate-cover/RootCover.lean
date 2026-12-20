import Mathlib

theorem lemniscate_norm_prod (z : ℂ) (roots : Multiset ℂ) :
    ‖(roots.map (fun a => z-a)).prod‖ = (roots.map (fun a => ‖z-a‖)).prod := by
  induction roots using Multiset.induction_on with
  | empty => simp
  | cons a roots ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons,norm_mul,ih]

theorem lemniscate_mem_root_unit_disc {p : Polynomial ℂ}
    (monic : p.Monic) (degree : p.natDegree ≠ 0) {z : ℂ} (hz : ‖p.eval z‖ ≤ 1) :
    ∃ a ∈ p.roots, z ∈ Metric.closedBall a (1 : ℝ) := by
  have split := IsAlgClosed.splits p
  have nonempty : p.roots ≠ 0 := by
    intro h
    rw [split.natDegree_eq_card_roots,h,Multiset.card_zero] at degree
    exact degree rfl
  by_contra! hn
  have strict (a : ℂ) (ha : a ∈ p.roots) : 1 < ‖z-a‖ := by
    have h := hn a ha
    rw [Metric.mem_closedBall,dist_eq_norm] at h
    exact lt_of_not_ge h
  have hprod := Multiset.prod_map_lt_prod_map nonempty (fun _ => (1 : ℝ))
    (fun a => ‖z-a‖) (fun _ _ => zero_lt_one) strict
  have hOne : (p.roots.map (fun _ => (1 : ℝ))).prod = 1 := by simp
  rw [hOne] at hprod
  rw [split.eval_eq_prod_roots z,monic.leadingCoeff,one_mul, lemniscate_norm_prod] at hz
  exact (not_lt_of_ge hz) hprod

theorem lemniscate_cover_by_distinct_roots {p : Polynomial ℂ}
    (monic : p.Monic) (degree : p.natDegree ≠ 0) :
    ∃ (k : ℕ) (center : Fin k → ℂ) (radius : Fin k → ℝ),
      (∀ i, 0 < radius i) ∧
      ({z : ℂ | ‖p.eval z‖ ≤ 1} ⊆ ⋃ i, Metric.closedBall (center i) (radius i)) ∧
      (∑ i, radius i) ≤ (p.roots.toFinset.card : ℝ) := by
  classical
  let R := p.roots.toFinset
  let equiv : ↥R ≃ Fin R.card := Fintype.equivFinOfCardEq (Fintype.card_coe R)
  refine ⟨R.card,fun i => (equiv.symm i).val,fun _ => 1,fun _ => zero_lt_one,?_,?_⟩
  · intro z hz
    obtain ⟨a,ha,ball⟩ := lemniscate_mem_root_unit_disc monic degree hz
    have ha' : a ∈ R := Multiset.mem_toFinset.mpr ha
    refine Set.mem_iUnion.mpr ⟨equiv ⟨a,ha'⟩,?_⟩
    simpa using ball
  · simp [R]

theorem lemniscate_cover_at_most_two_roots {p : Polynomial ℂ}
    (monic : p.Monic) (degree : p.natDegree ≠ 0) (few : p.roots.toFinset.card ≤ 2) :
    ∃ (k : ℕ) (center : Fin k → ℂ) (radius : Fin k → ℝ),
      (∀ i, 0 < radius i) ∧
      ({z : ℂ | ‖p.eval z‖ ≤ 1} ⊆ ⋃ i, Metric.closedBall (center i) (radius i)) ∧
      (∑ i, radius i) ≤ 2 := by
  obtain ⟨k,c,r,positive,cover,bound⟩ := lemniscate_cover_by_distinct_roots monic degree
  exact ⟨k,c,r,positive,cover,bound.trans (by exact_mod_cast few)⟩

theorem lemniscate_cover_cluster {p : Polynomial ℂ}
    (monic : p.Monic) (degree : p.natDegree ≠ 0)
    (center : ℂ) (R : ℝ)
    (cluster : ∀ a ∈ p.roots, dist a center ≤ R) :
    {z : ℂ | ‖p.eval z‖ ≤ 1} ⊆ Metric.closedBall center (1+R) := by
  intro z hz
  obtain ⟨a,ha,hza⟩ := lemniscate_mem_root_unit_disc monic degree hz
  exact Metric.mem_closedBall.mpr ((dist_triangle z a center).trans
    (add_le_add (Metric.mem_closedBall.mp hza) (cluster a ha)))

theorem lemniscate_cover_separated_dist {p : Polynomial ℂ}
    (monic : p.Monic) (degree : p.natDegree ≠ 0) (unrepeated : p.roots.Nodup)
    (separate : ∀ a ∈ p.roots, ∀ b ∈ p.roots, a ≠ b → 3 ≤ dist a b)
    {z : ℂ} (hz : ‖p.eval z‖ ≤ 1) :
    ∃ a ∈ p.roots, z ∈ Metric.closedBall a ((2 : ℝ)^(p.natDegree-1))⁻¹ := by
  classical
  obtain ⟨a,ha,hza⟩ := lemniscate_mem_root_unit_disc monic degree hz
  let remaining := p.roots.erase a
  have partition : a ::ₘ remaining = p.roots := Multiset.cons_erase ha
  have neq (b : ℂ) (hb : b ∈ remaining) : a ≠ b := by
    rintro rfl
    have n := unrepeated
    rw [← partition,Multiset.nodup_cons] at n
    exact n.1 hb
  have far (b : ℂ) (hb : b ∈ remaining) : (2 : ℝ) ≤ ‖z-b‖ := by
    have hprime := separate a ha b (Multiset.mem_of_mem_erase hb) (neq b hb)
    have hTriangle := dist_triangle a z b
    rw [dist_comm a z] at hTriangle
    rw [← dist_eq_norm]
    have hd := Metric.mem_closedBall.mp hza
    linarith
  have hPower : (2 : ℝ)^(p.natDegree-1) ≤ (remaining.map (fun b => ‖z-b‖)).prod := by
    have hCard : remaining.card = p.natDegree-1 := by
      rw [(IsAlgClosed.splits p).natDegree_eq_card_roots]
      exact Multiset.card_erase_of_mem ha
    have hMap : (remaining.map (fun _ => (2 : ℝ))).prod =
        (2 : ℝ)^remaining.card := by simp
    rw [← hCard,← hMap]
    exact Multiset.prod_map_le_prod_map₀ (fun _ => (2 : ℝ)) (fun b => ‖z-b‖) (fun _ _ => by norm_num) far
  have bound : ‖z-a‖ * (remaining.map (fun b => ‖z-b‖)).prod ≤ 1 := by
    rw [(IsAlgClosed.splits p).eval_eq_prod_roots z,monic.leadingCoeff,one_mul,
      lemniscate_norm_prod,← partition,Multiset.map_cons,Multiset.prod_cons] at hz
    exact hz
  refine ⟨a,ha,Metric.mem_closedBall.mpr ?_⟩
  rw [dist_eq_norm,inv_eq_one_div]
  apply (le_div_iff₀ (by positivity)).mpr
  exact (mul_le_mul_of_nonneg_left hPower (norm_nonneg _)).trans bound

theorem lemniscate_cover_separated {p : Polynomial ℂ}
    (monic : p.Monic) (degree : p.natDegree ≠ 0) (unrepeated : p.roots.Nodup)
    (separate : ∀ a ∈ p.roots, ∀ b ∈ p.roots, a ≠ b → 3 ≤ dist a b) :
    ∃ (k : ℕ) (center : Fin k → ℂ) (radius : Fin k → ℝ),
      (∀ i, 0 < radius i) ∧
      ({z : ℂ | ‖p.eval z‖ ≤ 1} ⊆ ⋃ i, Metric.closedBall (center i) (radius i)) ∧
      (∑ i, radius i) ≤ 1 := by
  classical
  let R := p.roots.toFinset
  let equiv : ↥R ≃ Fin R.card := Fintype.equivFinOfCardEq (Fintype.card_coe R)
  let rad := ((2 : ℝ)^(p.natDegree-1))⁻¹
  refine ⟨R.card,fun i => (equiv.symm i).val,fun _ => rad,fun _ => by dsimp [rad]; positivity,?_,?_⟩
  · intro z hz
    obtain ⟨a,ha,ball⟩ := lemniscate_cover_separated_dist monic degree unrepeated separate hz
    have ha' : a ∈ R := Multiset.mem_toFinset.mpr ha
    refine Set.mem_iUnion.mpr ⟨equiv ⟨a,ha'⟩,?_⟩
    simpa using ball
  · have count : R.card = p.natDegree :=
      (Multiset.toFinset_card_of_nodup unrepeated).trans (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
    have powCount (d : ℕ) : d+1 ≤ 2^d := by
      induction d with
      | zero => simp
      | succ d ih => rw [pow_succ]; omega
    have hh := powCount (p.natDegree-1)
    have hle : p.natDegree ≤ 2^(p.natDegree-1) := by omega
    have sum : (∑ _i : Fin R.card, rad) = (R.card : ℝ)*rad := by simp
    rw [sum,count,show rad = 1/(2 : ℝ)^(p.natDegree-1) by dsimp [rad]; rw [inv_eq_one_div]]
    rw [mul_one_div]
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast hle)
