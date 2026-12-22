module

public import Supplement.SelectedRestorationClipping
public import Sarkozy.Variance.Restoration

/-! The clipped gain used in the certificates is the restoration function
of the variance lemma. Replacing any of the four physical parameters by an
upper bound gives a lower bound for the gain, including at a sign change. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Restoration

theorem gain_eq_restorationF {C h M χ : ℝ} (hc : 0 ≤ C) (hM : 1 ≤ M) (hχ : 0 ≤ χ) :
    gain C h M χ = Variance.restorationF C h M χ := by
  by_cases raw : 0 < 1 - (C-1)*h
  · have first : 0 ≤ (1-(C-1)*h)/M := div_nonneg raw.le (by linarith)
    have pos : 0 ≤ Variance.restorationL0 (1-(C-1)*h) C M χ :=
      first.trans (le_max_left ..)
    simp only [Variance.restorationF,ite_eq_left raw,max_eq_right pos,gain,clipped,max_eq_right raw.le]
    rfl
  · rw [gain_zero hc hM hχ (le_of_not_gt raw),Variance.restorationF,ite_eq_right raw]

private noncomputable def denominator (t χ : ℝ) : ℝ :=
  2 + t*χ + Real.sqrt (χ*(4*(t-1)+t^2*χ))

private theorem denominator_mono {t T χ X : ℝ} (ht : 1 ≤ t) (htT : t ≤ T)
    (hc : 0 ≤ χ) (hcX : χ ≤ X) : denominator t χ ≤ denominator T X := by
  have h0 : 0 ≤ t := by linarith
  have h1 : 0 ≤ t-1 := by linarith
  unfold denominator
  gcongr <;> linarith

private theorem variance_scaled {l C χ : ℝ} (hl : 0 < l) :
    Variance.branchVar l C χ = 2*l / denominator (C/l) χ := by
  let t := C/l
  have hC : C = l*t := by dsimp [t]; field_simp
  have split : Real.sqrt (χ*(4*l*(C-l)+C^2*χ)) = l*Real.sqrt (χ*(4*(t-1)+t^2*χ)) := by
    rw [show χ*(4*l*(C-l)+C^2*χ) = l^2*(χ*(4*(t-1)+t^2*χ)) by rw [hC]; ring,
      Real.sqrt_mul (sq_nonneg l),Real.sqrt_sq hl.le]
  change Variance.branchVar l C χ = 2*l/denominator t χ
  unfold Variance.branchVar denominator
  rw [split,show 2*l+C*χ+l*Real.sqrt (χ*(4*(t-1)+t^2*χ)) =
      l*(2+t*χ+Real.sqrt (χ*(4*(t-1)+t^2*χ))) by rw [hC];ring]
  rw [div_mul_eq_div_div,show 2*l^2/l=2*l by field_simp]

private theorem variance_mono {l L C D χ X : ℝ} (hl : 0 < l) (hlL : l ≤ L)
    (hLC : L ≤ C) (hCD : C ≤ D) (hc : 0 ≤ χ) (hcX : χ ≤ X) :
    Variance.branchVar l D X ≤ Variance.branchVar L C χ := by
  have hL := hl.trans_le hlL
  have hC : 0 ≤ C := hL.le.trans hLC
  have t1 : 1 ≤ C/L := (one_le_div hL).mpr hLC
  have le : C/L ≤ D/l := (div_le_div_of_nonneg_left hC hl hlL).trans
    (div_le_div_of_nonneg_right hCD hl.le)
  have dpos : 0 < denominator (C/L) χ := by
    unfold denominator
    positivity
  rw [variance_scaled hl,variance_scaled hL]
  exact div_le_div₀ (by positivity) (by linarith) dpos (denominator_mono t1 le hc hcX)

/-- Certification may increase the selection cap, nonroot mass, pointwise
distortion and chi-square allowance simultaneously. -/
theorem gain_antitone {C D h k M N χ X : ℝ} (hC : 1 ≤ C) (hCD : C ≤ D)
    (hh : 0 ≤ h) (hhk : h ≤ k) (hM : 1 ≤ M) (hMN : M ≤ N)
    (hχ : 0 ≤ χ) (hχX : χ ≤ X) : gain D k N X ≤ gain C h M χ := by
  have cap0 : 0 ≤ C := zero_le_one.trans hC
  have rorder : 1-(D-1)*k ≤ 1-(C-1)*h := by
    apply sub_le_sub_left
    exact mul_le_mul (sub_le_sub_right hCD 1) hhk hh (by linarith)
  by_cases raw : 0 < 1-(D-1)*k
  · have pos := raw.trans_le rorder
    have top : 1-(C-1)*h ≤ C := by
      have := mul_nonneg (sub_nonneg.mpr hC) hh
      linarith
    simp only [gain,clipped,max_eq_right raw.le,max_eq_right pos.le]
    exact max_le_max (div_le_div₀ pos.le rorder (by linarith) hMN)
      (max_le_max (sub_le_sub rorder (mul_le_mul (by linarith) (Real.sqrt_le_sqrt hχX)
        (Real.sqrt_nonneg _) (by linarith))) (variance_mono raw rorder top hCD hχ hχX))
  · rw [gain_zero (cap0.trans hCD) (hM.trans hMN) (hχ.trans hχX) (le_of_not_gt raw)]
    exact (gain_range cap0 hM hχ).1

open Filter Topology in
/-- Joint continuity on the admissible domain, including the point where both
the clipped margin and the quadratic-branch denominator are zero. -/
theorem gain_tendsto {α : Type*} {f : Filter α} {C h M χ : α → ℝ} {c k m x : ℝ}
    (tC : Tendsto C f (𝓝 c)) (th : Tendsto h f (𝓝 k))
    (tM : Tendsto M f (𝓝 m)) (tχ : Tendsto χ f (𝓝 x))
    (hc : 0 ≤ c) (hm : 1 ≤ m) (hx : 0 ≤ x)
    (adm : ∀ᶠ z in f, 0 ≤ C z ∧ 1 ≤ M z ∧ 0 ≤ χ z) :
    Tendsto (fun z => gain (C z) (h z) (M z) (χ z)) f (𝓝 (gain c k m x)) := by
  let l z := clipped (C z) (h z)
  let l₀ := clipped c k
  have tl : Tendsto l f (𝓝 l₀) := by
    dsimp [l,l₀,clipped]
    exact tendsto_const_nhds.max (tendsto_const_nhds.sub ((tC.sub tendsto_const_nhds).mul th))
  by_cases pos : 0 < l₀
  · have m0 : m ≠ 0 := by linarith
    have den : 2*l₀+c*x+Real.sqrt (x*(4*l₀*(c-l₀)+c^2*x)) ≠ 0 :=
      ne_of_gt (by linarith only [pos,mul_nonneg hc hx,Real.sqrt_nonneg (x*(4*l₀*(c-l₀)+c^2*x))])
    change Tendsto (fun z => max (l z/M z) (max (l z-C z/2*Real.sqrt (χ z))
      (2*(l z)^2/(2*l z+C z*χ z+Real.sqrt (χ z*(4*l z*(C z-l z)+(C z)^2*χ z)))))) f
      (𝓝 (max (l₀/m) (max (l₀-c/2*Real.sqrt x)
        (2*l₀^2/(2*l₀+c*x+Real.sqrt (x*(4*l₀*(c-l₀)+c^2*x)))))))
    have two : Tendsto (fun _ : α => (2:ℝ)) f (𝓝 2) := tendsto_const_nhds
    have four : Tendsto (fun _ : α => (4:ℝ)) f (𝓝 4) := tendsto_const_nhds
    have rad := tχ.mul (((four.mul tl).mul (tC.sub tl)).add ((tC.pow 2).mul tχ))
    exact (tl.div tM m0).max ((tl.sub ((tC.div two (by norm_num)).mul tχ.sqrt)).max
      ((two.mul (tl.pow 2)).div (((two.mul tl).add (tC.mul tχ)).add rad.sqrt) den))
  · have zero : l₀ = 0 := le_antisymm (le_of_not_gt pos) (le_max_left ..)
    have g0 := gain_range (h:=k) hc hm hx
    have eq : gain c k m x = 0 := le_antisymm (g0.2.trans_eq zero) g0.1
    rw [eq]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (zero ▸ tl)
      (adm.mono fun _ a => (gain_range (h:=_) a.1 a.2.1 a.2.2).1)
      (adm.mono fun _ a => (gain_range (h:=_) a.1 a.2.1 a.2.2).2)

end Sarkozy.RecordInduction.Selected.Restoration
