module

public import Supplement.SelectedRestorationCensusBounds

/-! The clipped restoration gates of Section 28 on every nonempty piece
multiset, including repeated pieces, at and above the baseline exponent. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Restoration.Census

noncomputable def assignedCap (a : ℝ) (i : Fin 33) : ℝ :=
  Real.exp (2*a*((data i).logCap:ℝ))

noncomputable def assignedMass (i : Fin 33) : ℝ := (data i).mass / (massScale:ℝ)

private theorem row_lower : ∀ i : Fin 33, 0 < (data i).logCap ∧
    2*expScale^2 ≤ (low false i)^2 ∧ massScale < (data i).mass := by decide +kernel

theorem assignedCap_ge_two (a : ℝ) (ha : (baseline:ℝ) ≤ a) (i : Fin 33) :
    2 ≤ assignedCap a i := by
  obtain ⟨hlog,hTwo,_⟩ := row_lower i
  have h : 2*(expScale:ℝ)^2 ≤ (low false i:ℝ)^2 := by exact_mod_cast hTwo
  have h0 : 0 < (expScale:ℝ)^2 := by norm_num [expScale]
  have hl : 2 ≤ cap false i := by nlinarith only [h.trans (cap_interval false i).1,h0]
  apply hl.trans
  apply Real.exp_le_exp.mpr
  change 2*(baseline:ℝ)*((data i).logCap:ℝ) ≤ 2*a*((data i).logCap:ℝ)
  exact mul_le_mul_of_nonneg_right (by linarith) (by exact_mod_cast hlog.le)

private theorem mass_gt_one (i : Fin 33) : 1 < assignedMass i := by
  rw [assignedMass,lt_div_iff₀ (by norm_num [massScale] : 0 < (massScale:ℝ)),one_mul]
  exact_mod_cast (row_lower i).2.2

private theorem tail_prod (f : Fin 33 → ℝ) (hf : ∀ i, 1 ≤ f i) (xs : List (Fin 33)) :
    1 ≤ (xs.map f).prod := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.map_cons,List.prod_cons]
    simpa only [mul_one] using
      mul_le_mul (hf i) ih (by norm_num : (0:ℝ) ≤ 1) (zero_le_one.trans (hf i))

/-- `C` may be any inflation of the assigned cap. The aggregate mass is the
product of the actual rounded nonroot factors. The conclusion is uniform in
the length, multiplicities, distortion price and chi-square price. -/
theorem nonempty_gates (a : ℝ) (ha : (baseline:ℝ) ≤ a) (i : Fin 33) (xs : List (Fin 33))
    (C M χ : ℝ) (hC : ((i::xs).map (assignedCap a)).prod ≤ C) (hM : 1 ≤ M) (hχ : 0 ≤ χ) :
    let h := ((i::xs).map assignedMass).prod-1
    2 ≤ C ∧ 0 < h ∧ 0 ≤ clipped C h ∧ clipped C h ≤ C/2 ∧
      0 ≤ gain C h M χ ∧ gain C h M χ < 1 := by
  let h := ((i::xs).map assignedMass).prod-1
  have hi := assignedCap_ge_two a ha
  have tc := tail_prod (assignedCap a) (fun j => (by linarith [hi j])) xs
  have tm := tail_prod assignedMass (fun j => (mass_gt_one j).le) xs
  have cap2 : 2 ≤ C := by
    apply le_trans _ hC
    simpa only [List.map_cons,List.prod_cons,mul_one] using
      mul_le_mul (hi i) tc (by norm_num : (0:ℝ) ≤ 1) (by linarith [hi i])
  have mass : 0 < h := by
    have hM' := mass_gt_one i
    have m := mul_le_mul_of_nonneg_left tm (by linarith : 0 ≤ assignedMass i)
    change 0 < assignedMass i * (xs.map assignedMass).prod - 1
    apply sub_pos.mpr
    exact hM'.trans_le (by simpa only [mul_one] using m)
  have strict : clipped C h < 1 := by
    exact max_lt (by norm_num) (sub_lt_self _ (mul_pos (by linarith) mass))
  obtain ⟨low,high⟩ := gain_range (h:=h) (by linarith : 0 ≤ C) hM hχ
  exact ⟨cap2,mass,le_max_left ..,strict.le.trans (by linarith),low,high.trans_lt strict⟩

end Sarkozy.RecordInduction.Selected.Restoration.Census
