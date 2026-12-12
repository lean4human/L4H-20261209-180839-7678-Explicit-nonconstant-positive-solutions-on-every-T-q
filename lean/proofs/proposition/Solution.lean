import Target

open SpineVert

-- Orient the spine towards increasing indices and each branch away from its root.
def wpParent {q : ℕ} : SpineVert q → SpineVert q
  | .spine n => .spine (n - 1)
  | .branch n _ [] => .spine n
  | .branch n k (_ :: w) => .branch n k w

def wpHeight {q : ℕ} : SpineVert q → ℤ
  | .spine n => n
  | .branch n _ w => n + w.length + 1

lemma wp_height_parent {q : ℕ} (v : SpineVert q) :
    wpHeight (wpParent v) = wpHeight v - 1 := by
  cases v with
  | spine => rfl
  | branch n k w =>
    cases w <;> simp [wpHeight, wpParent]
    omega

lemma wp_rel {q : ℕ} (u v : SpineVert q) :
    spineRel q u v ↔ wpParent v = u := by
  cases v with
  | spine m =>
    cases u <;> simp [spineRel, wpParent, sub_eq_iff_eq_add]
  | branch m j w =>
    cases w <;> cases u <;> simp [spineRel, wpParent]

lemma wp_parent_adj {q : ℕ} (v : SpineVert q) : (spineGraph q).Adj (wpParent v) v := by
  refine ⟨?_, Or.inl ((wp_rel _ _).mpr rfl)⟩
  intro h
  have e := wp_height_parent v
  rw [h] at e
  omega

lemma wp_adj {q : ℕ} (u v : SpineVert q) :
    (spineGraph q).Adj u v ↔ wpParent v = u ∨ wpParent u = v := by
  constructor
  · intro h
    exact h.2.imp (wp_rel u v).mp (wp_rel v u).mp
  · rintro (rfl | rfl)
    · exact wp_parent_adj _
    · exact (wp_parent_adj _).symm

lemma wp_spine_step (q : ℕ) (n : ℤ) :
    (spineGraph q).Adj (.spine n) (.spine (n + 1)) :=
  (wp_adj _ _).mpr (Or.inl (by simp [wpParent]))

lemma wp_reach_spine (q : ℕ) (n : ℤ) :
    (spineGraph q).Reachable (.spine 0) (.spine n) := by
  induction n using Int.induction_on with
  | zero => exact .rfl
  | succ n ih => exact ih.trans (wp_spine_step q _).reachable
  | pred n ih => exact ih.trans (wp_parent_adj (.spine (q := q) (-(n : ℤ)))).symm.reachable

lemma wp_connected (q : ℕ) : (spineGraph q).Connected := by
  refine (spineGraph q).connected_iff_exists_forall_reachable.mpr ⟨.spine 0, ?_⟩
  intro v
  cases v with
  | spine n => exact wp_reach_spine q n
  | branch n k w =>
    induction w with
    | nil => exact (wp_reach_spine q n).trans (wp_parent_adj (.branch n k [])).reachable
    | cons x w ih => exact ih.trans (wp_parent_adj (.branch n k (x :: w))).reachable

lemma wp_lower {q : ℕ} {v u : SpineVert q} (h : (spineGraph q).Adj v u)
    (hle : wpHeight u ≤ wpHeight v) : u = wpParent v := by
  rcases (wp_adj _ _).mp h with h | h
  · have e := wp_height_parent u
    rw [h] at e
    omega
  · exact h.symm

-- Rotate a putative cycle to a highest vertex. Both adjacent vertices must be its parent.
lemma wp_acyclic (q : ℕ) : (spineGraph q).IsAcyclic := by
  classical
  intro v c hc
  have hv : v ∈ c.support.toFinset := List.mem_toFinset.mpr c.start_mem_support
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image c.support.toFinset wpHeight ⟨v, hv⟩
  have hm := List.mem_toFinset.mp hu
  let p := c.rotate u hm
  have hp : p.IsCycle := hc.rotate hm
  have hl (i : ℕ) : wpHeight (p.getVert i) ≤ wpHeight u :=
    hmax _ (List.mem_toFinset.mpr ((c.mem_support_rotate_iff u hm).mp (p.getVert_mem_support i)))
  exact hp.snd_ne_penultimate ((wp_lower (p.adj_snd hp.not_nil) (hl 1)).trans
    (wp_lower (p.adj_penultimate hp.not_nil).symm (hl (p.length - 1))).symm)

lemma wp_spine_neighbors (q : ℕ) (n : ℤ) :
    (spineGraph q).neighborSet (.spine n) =
      insert (.spine (n - 1)) (insert (.spine (n + 1))
        (Set.range (fun k : Fin (q - 1) => branch (q := q) n k []))) := by
  ext v
  change (spineGraph q).Adj (.spine n) v ↔ _
  rw [wp_adj]
  cases v with
  | spine m =>
    simp [wpParent]
    omega
  | branch m j w => cases w <;> simp [wpParent, eq_comm]

lemma wp_branch_neighbors (q : ℕ) (n : ℤ) (k : Fin (q - 1)) (w : List (Fin q)) :
    (spineGraph q).neighborSet (.branch n k w) =
      insert (wpParent (.branch n k w))
        (Set.range (fun x : Fin q => branch n k (x :: w))) := by
  ext v
  change (spineGraph q).Adj (.branch n k w) v ↔ _
  rw [wp_adj, Set.mem_insert_iff, Set.mem_range, or_comm]
  apply or_congr eq_comm
  constructor
  · intro h
    cases v with
    | spine m => simp [wpParent] at h
    | branch m j z =>
      cases z with
      | nil => simp [wpParent] at h
      | cons x z =>
        change branch m j z = branch n k w at h
        obtain ⟨rfl, rfl, rfl⟩ := SpineVert.branch.inj h
        exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    rfl

lemma wp_roots_inj (q : ℕ) (n : ℤ) :
    Function.Injective (fun k : Fin (q - 1) => branch (q := q) n k []) := by
  intro k j h
  exact (SpineVert.branch.inj h).2.1

lemma wp_children_inj (q : ℕ) (n : ℤ) (k : Fin (q - 1)) (w : List (Fin q)) :
    Function.Injective (fun x : Fin q => branch n k (x :: w)) := by
  intro x y h
  exact (List.cons.inj (SpineVert.branch.inj h).2.2).1

lemma wp_parent_not_child (q : ℕ) (n : ℤ) (k : Fin (q - 1)) (w : List (Fin q)) :
    wpParent (.branch n k w) ∉ Set.range (fun x : Fin q => branch n k (x :: w)) := by
  rintro ⟨x, hx⟩
  have h := wp_height_parent (branch n k w)
  rw [← hx] at h
  simp [wpHeight] at h
  omega

lemma wp_prev_not_next (q : ℕ) (n : ℤ) :
    spine (q := q) (n - 1) ∉ insert (.spine (n + 1))
      (Set.range (fun k : Fin (q - 1) => branch n k [])) := by
  simp
  omega

lemma wp_next_not_root (q : ℕ) (n : ℤ) :
    spine (q := q) (n + 1) ∉ Set.range (fun k : Fin (q - 1) => branch n k []) := by
  simp

lemma wp_regular (q : ℕ) (hq : 2 ≤ q) : IsRegTree (spineGraph q) (q + 1) := by
  refine ⟨⟨wp_connected q, wp_acyclic q⟩, ?_⟩
  intro v
  cases v with
  | spine n =>
    rw [wp_spine_neighbors, Set.ncard_insert_of_notMem (wp_prev_not_next q n)
      ((Set.finite_range _).insert _),
      Set.ncard_insert_of_notMem (wp_next_not_root q n) (Set.finite_range _),
      Set.ncard_range_of_injective (wp_roots_inj q n), Nat.card_fin]
    omega
  | branch n k w =>
    rw [wp_branch_neighbors, Set.ncard_insert_of_notMem (wp_parent_not_child q n k w)
      (Set.finite_range _), Set.ncard_range_of_injective (wp_children_inj q n k w),
      Nat.card_fin]

lemma wp_spine_len (q : ℕ) (t r : ℝ) (n : ℤ) :
    spineLen q t r (.spine n) (.spine (n + 1)) =
      (r ^ 2 + 1) / (r + 1) * (t * r ^ n) := by
  rw [spineLen, min_eq_left (by omega : n ≤ n + 1)]

lemma wp_prev_len (q : ℕ) (t r : ℝ) (hr : 0 < r) (n : ℤ) :
    spineLen q t r (.spine n) (.spine (n - 1)) =
      (r ^ 2 + 1) / (r + 1) * (t * r ^ n) / r := by
  rw [spineLen, min_eq_right (by omega : n - 1 ≤ n), zpow_sub₀ hr.ne', zpow_one,
    ← mul_div_assoc, ← mul_div_assoc]

lemma wp_spine_sum (q : ℕ) (t r : ℝ) (hr : 0 < r) (n : ℤ) (f : ℝ → ℝ) :
    (∑ᶠ u ∈ (spineGraph q).neighborSet (.spine n), f (spineLen q t r (.spine n) u)) =
      f ((r ^ 2 + 1) / (r + 1) * (t * r ^ n) / r) +
        (f ((r ^ 2 + 1) / (r + 1) * (t * r ^ n)) +
          ((q - 1 : ℕ) : ℝ) * f (t * r ^ n)) := by
  rw [wp_spine_neighbors,
    finsum_mem_insert _ (wp_prev_not_next q n) ((Set.finite_range _).insert _),
    finsum_mem_insert _ (wp_next_not_root q n) (Set.finite_range _),
    wp_prev_len q t r hr, wp_spine_len, finsum_mem_range (wp_roots_inj q n),
    finsum_eq_sum_of_fintype]
  simp [spineLen, nsmul_eq_mul]

lemma wp_branch_sum (q : ℕ) (t r : ℝ) (n : ℤ) (k : Fin (q - 1)) (w : List (Fin q))
    (f : ℝ → ℝ) :
    (∑ᶠ u ∈ (spineGraph q).neighborSet (.branch n k w),
      f (spineLen q t r (.branch n k w) u)) = ((q : ℝ) + 1) * f (t * r ^ n) := by
  rw [wp_branch_neighbors, finsum_mem_insert _ (wp_parent_not_child q n k w)
    (Set.finite_range _), finsum_mem_range (wp_children_inj q n k w),
    finsum_eq_sum_of_fintype]
  simp [spineLen, nsmul_eq_mul, add_mul, add_comm]

lemma wp_factor {r : ℝ} (hr : 0 < r) :
    (r ^ 2 + 1) / (r + 1) * (r + 1) = r ^ 2 + 1 :=
  div_mul_cancel₀ _ (by positivity)

lemma wp_ratio_calc {a r s b : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hs : 0 < s) (hb : 0 ≤ b) (he : a * (r + 1) = r ^ 2 + 1) :
    ((a * s / r)⁻¹ + ((a * s)⁻¹ + b * s⁻¹)) /
      (((a * s / r) ^ 2)⁻¹ + (((a * s) ^ 2)⁻¹ + b * (s ^ 2)⁻¹)) = s := by
  apply (div_eq_iff (by positivity)).mpr
  calc
    _ = (r + 1) / (a * s) + b / s := by
      field_simp
      ring
    _ = s * ((r ^ 2 + 1) / (a * s) ^ 2 + b / s ^ 2) := by
      rw [← he]
      field_simp
    _ = _ := by
      field_simp
      ring

lemma wp_spine_ratio (q : ℕ) {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (n : ℤ) :
    treeR (spineGraph q) (spineLen q t r) (.spine n) = t * r ^ n := by
  unfold treeR treeC treeD
  rw [wp_spine_sum q t r hr n (fun x => x⁻¹),
      wp_spine_sum q t r hr n (fun x => (x ^ 2)⁻¹)]
  exact wp_ratio_calc (by positivity) hr (by positivity) (by positivity) (wp_factor hr)

lemma wp_equal_ratio {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    c * s⁻¹ / (c * (s ^ 2)⁻¹) = s := by
  apply (div_eq_iff (by positivity)).mpr
  field_simp

lemma wp_branch_ratio (q : ℕ) {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (n : ℤ) (k : Fin (q - 1)) (w : List (Fin q)) :
    treeR (spineGraph q) (spineLen q t r) (.branch n k w) = t * r ^ n := by
  unfold treeR treeC treeD
  rw [wp_branch_sum q t r n k w (fun x => x⁻¹),
      wp_branch_sum q t r n k w (fun x => (x ^ 2)⁻¹)]
  exact wp_equal_ratio (by positivity) (by positivity)

lemma wp_positive (q : ℕ) {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (u v : SpineVert q) :
    0 < spineLen q t r u v := by
  cases u <;> cases v <;> simp only [spineLen] <;> positivity

lemma wp_length_symm (q : ℕ) (t r : ℝ) (u v : SpineVert q) (h : (spineGraph q).Adj u v) :
    spineLen q t r u v = spineLen q t r v u := by
  cases u with
  | spine n =>
    cases v with
    | spine m => simp [spineLen, min_comm]
    | branch => rfl
  | branch n k w =>
    cases v with
    | spine => rfl
    | branch m j z =>
      have he : n = m := by
        rcases h.2 with h | h
        · exact h.1.symm
        · exact h.1
      rw [he]
      rfl

lemma wp_flat_residual {s : ℝ} (hs : 0 < s) :
    (s ^ 2 + s ^ 2) / s - s - s = 0 := by
  rw [sub_eq_zero, sub_eq_iff_eq_add, div_eq_iff hs.ne']
  ring

lemma wp_line_residual {s r a : ℝ} (hs : 0 < s) (ha : 0 < a)
    (he : a * (r + 1) = r ^ 2 + 1) :
    (s ^ 2 + (s * r) ^ 2) / (a * s) - s - s * r = 0 := by
  rw [sub_eq_zero, sub_eq_iff_eq_add, div_eq_iff (by positivity)]
  linear_combination -s ^ 2 * he

lemma wp_directed_residual (q : ℕ) {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (u v : SpineVert q) (h : spineRel q u v) :
    treeResidual (spineGraph q) (spineLen q t r) u v = 0 := by
  unfold treeResidual
  cases u with
  | spine n =>
    cases v with
    | spine m =>
      change m = n + 1 at h
      subst m
      rw [wp_spine_ratio q ht hr, wp_spine_ratio q ht hr, wp_spine_len,
        zpow_add₀ hr.ne', zpow_one, ← mul_assoc t]
      exact wp_line_residual (by positivity) (by positivity) (wp_factor hr)
    | branch m k w =>
      obtain ⟨rfl, _⟩ := (show m = n ∧ w = [] from h)
      rw [wp_spine_ratio q ht hr, wp_branch_ratio q ht hr, spineLen]
      exact wp_flat_residual (by positivity)
  | branch n k w =>
    cases v with
    | spine => exact False.elim h
    | branch m j z =>
      have he : m = n := h.1
      subst m
      rw [wp_branch_ratio q ht hr, wp_branch_ratio q ht hr, spineLen]
      exact wp_flat_residual (by positivity)

lemma wp_solution_edges (q : ℕ) {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    IsPosSolution (spineGraph q) (spineLen q t r) := by
  refine ⟨fun i j _ => wp_positive q ht hr i j, wp_length_symm q t r, ?_⟩
  intro i j hij
  rcases hij.2 with h | h
  · exact wp_directed_residual q ht hr i j h
  · have hv := wp_directed_residual q ht hr j i h
    unfold treeResidual at hv ⊢
    rw [wp_length_symm q t r i j hij, add_comm]
    rw [sub_right_comm]
    exact hv

lemma wp_not_constant (q : ℕ) (hq : 2 ≤ q) {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hne : r ≠ 1) :
    ∃ i j i' j', (spineGraph q).Adj i j ∧ (spineGraph q).Adj i' j' ∧
      spineLen q t r i j ≠ spineLen q t r i' j' := by
  let k : Fin (q - 1) := ⟨0, by omega⟩
  refine ⟨.spine 0, .branch 0 k [], .spine 0, .spine (0 + 1),
    wp_parent_adj (.branch 0 k []), wp_spine_step q 0, ?_⟩
  rw [wp_spine_len, spineLen, zpow_zero, mul_one]
  intro h
  have h₁ : (r ^ 2 + 1) / (r + 1) = 1 :=
    mul_right_cancel₀ ht.ne' (h.symm.trans (one_mul t).symm)
  have h₂ := wp_factor hr
  rw [h₁] at h₂
  apply hne
  apply mul_left_cancel₀ hr.ne'
  nlinarith

theorem wishpool_solution : wishpool_target_prop := by
  intro q hq t r ht hr hne
  refine ⟨wp_regular q hq, wp_solution_edges q ht hr, wp_spine_len q t r,
    ?_, wp_spine_ratio q ht hr, wp_branch_ratio q ht hr, wp_not_constant q hq ht hr hne⟩
  exact fun _ _ _ => ⟨rfl, fun _ => rfl⟩
