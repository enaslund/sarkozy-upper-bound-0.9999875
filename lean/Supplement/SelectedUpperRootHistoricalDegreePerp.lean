module

public import Supplement.SelectedUpperRootHistoricalDegreeData

/-! The real constant and degree-perpendicular blocks of the physical LL22 cut. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.DegreeBounds
open HistoricalGrid Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Spectral Sarkozy.Labellings Sarkozy.InfluenceGlue
open scoped InnerProductSpace

variable (i : I) {p : ℕ} [Fact p.Prime] (hp : HistoricalGrid.floor (stage i)≤p)
  (paid : Paid .layer) (hp3 : p%4=3) (W : Target.Weil) (M : Target.MovingRoot) (F : Target.FourCycle)
  (hne : (injLabellings (ZMod p) (physical .layer).G).Nonempty)

include hp paid hp3 W M F in
theorem mean_error : ‖cutOp (physical .layer) hne (cutOne (physical .layer) hne) - cutOne (physical .layer) hne‖ ≤
      (mixed .layer (stage i):ℝ)*rp p := by
  let D := physical .layer
  let e := cutOne D hne
  let u := cutOp D hne e-e
  have hperp : ⟪u,e⟫_ℝ=0 := by
    rw [real_inner_comm]
    dsimp only [u,e]
    rw [inner_sub_right,cutOp_mean,real_inner_self_eq_norm_sq,norm_cutOne]
    norm_num
  have h := grid_mixed .layer (stage i) hp paid hp3 W M F hne u hperp
  have hu : cutOp D hne e=u+e := by dsimp only [u]; abel
  change |⟪u,cutOp D hne e⟫_ℝ|≤_*‖u‖ at h
  rw [hu,inner_add_right,hperp,add_zero,real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),pow_two] at h
  have hm : 0≤(mixed .layer (stage i):ℝ) := by cases i <;> norm_num [stage,mixed]
  have hr : 0≤rp p := by unfold rp; positivity
  change ‖u‖≤_
  rcases (norm_nonneg u).eq_or_lt with h0|h0
  · rw [←h0]; exact mul_nonneg hm hr
  · exact (mul_le_mul_iff_left₀ h0).mp h

include hp paid hp3 W M F in
theorem perpendicular (v : Space .layer p) (h1 : ⟪cutOne (physical .layer) hne,v⟫_ℝ=0)
    (hV : ∀ u ∈ Cx.realDegSpace ((physical .layer).halfLaw hne),⟪u,v⟫_ℝ=0) :
    |⟪v,cutOp (physical .layer) hne v⟫_ℝ| ≤ ((R .layer (stage i):ℝ)/(99999/100000)*rp p)*‖v‖^2 := by
  let D := physical .layer
  have h52 := (floor52 (stage i)).trans hp
  have hw := weilBound_of_target W p (by omega)
  have hf := DLK.fourCycleBound (p:=p) F (by omega)
  have hZ := normalizer .layer (stage i) hp paid hw hf hne hp3 W M
  have hs := Cx.starOp_perp_V D hne v v h1 hV h1 hV
  have he := HistoricalGrid.residual .layer (stage i) hp paid hw hf hne v v
  change |⟪v,cutOp D hne v⟫_ℝ|≤_
  rw [Cx.cutOp_eq_K0 D hne,inner_smul_right,abs_mul,abs_of_nonneg (inv_nonneg.mpr (by linarith)),
    Cx.K0_expansion D hne (by omega),h1,zero_smul,zero_add,inner_sub_right,inner_add_right,hs,zero_add,
    ←inner_sub_right]
  exact (mul_le_mul (inv_anti₀ (by norm_num : (0:ℝ)<99999/100000) hZ) he (abs_nonneg _) (by norm_num)).trans_eq
    (by ring)

omit [Fact p.Prime] in
include hp in
theorem perpendicular_price : (R .layer (stage i):ℝ)/(99999/100000)*rp p+
    ((mixed .layer (stage i):ℝ)*rp p)^2 ≤ (cbar i:ℝ)*rp p := by
  obtain ⟨_,_,_,_,_,h,_⟩ := checked i
  have h' := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at h'
  have hr : 0≤rp p := by unfold rp; positivity
  have hh := (add_le_add_right (mul_le_mul_of_nonneg_left (rate i hp) (sq_nonneg (mixed .layer (stage i):ℝ)))
    ((R .layer (stage i):ℝ)/(99999/100000))).trans h'
  nlinarith only [mul_le_mul_of_nonneg_right hh hr]

end Sarkozy.RecordInduction.UpperPrime.RootFrame.DegreeBounds
