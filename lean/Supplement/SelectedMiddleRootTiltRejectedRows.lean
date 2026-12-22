module

public import Supplement.SelectedMiddleRootTiltSoftRow

/-! The nine within-input coincidences in the row of the selected weighted
layer, including the two equal-unordered-pair spikes. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.Labellings Sarkozy.PositiveRoots Sarkozy.L20Cap
open Resummed.Prices
variable {p : ℕ} [Fact p.Prime]

/-- A repeated input coordinate against a distinct output pair cannot create
a large score. -/
private theorem diagonal_score (h3 : p%4=3) {a b : ZMod p} (hab : a≠b) (c : ZMod p) :
    |pairScore (a,b) (c,c)| ≤ 2/Real.sqrt (p:ℝ) := by
  let H (z : ZMod p) := chi (z-a)*chi (z-b)
  have e (z : ZMod p) : psiP (a,b) z*psiP (c,c) z = H z-(if z=c then H z else 0) := by
    change H z*(chi (z-c)*chi (z-c))=_
    rw [←sq,chi_sub_sq]
    by_cases hz : z=c
    · subst z; simp
    · simp [hz,Ne.symm hz]
  have Hc : |H c|≤1 := by
    unfold H; rw [abs_mul]
    exact (mul_le_mul (abs_chi_le_one _) (abs_chi_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hsum : ∑ z,H z= -1 := by
    unfold H; rw [sum_chi_mul_chi (by rw [ZMod.ringChar_zmod_n]; omega),ite_eq_right hab]
  rw [pairScore,ZMod.card,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  simp only [e,sum_sub_distrib,sum_ite_eq',mem_univ,↓reduceIte,hsum]
  exact (abs_sub _ _).trans (by norm_num; linarith only [Hc])

private theorem ordinary (h3 : p%4=3) (w : WeilBound (ZMod p)) (a b : ZMod p×ZMod p)
    (ha : a.1≠a.2) (he : ¬(b=a∨b=a.swap)) : |pairScore a b|≤2+1/Real.sqrt (p:ℝ) := by
  obtain ⟨a,b₀⟩ := a; obtain ⟨c,d⟩ := b
  by_cases hc : c=d
  · subst d
    have hs : 1≤Real.sqrt (p:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    apply (diagonal_score h3 ha c).trans
    have hp : 0<Real.sqrt (p:ℝ) := by linarith only [hs]
    rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']; linarith only [hs]
  have h := ordinary_score (by rw [ZMod.ringChar_zmod_n]; omega) w ha hc he
  simpa only [ZMod.card] using h

private theorem poly {H t u : ℝ} (ht : |H|≤t) (hu : 0≤u) : (1+u*H)^2≤1+2*u*t+u^2*t^2 := by
  have h₁ := mul_le_mul_of_nonneg_left ((le_abs_self H).trans ht) (by positivity : 0≤2*u)
  have h₂ := mul_le_mul_of_nonneg_left ((sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) ht 2)) (sq_nonneg u)
  linarith only [h₁,h₂]

/-- Uniformly on a six-distinct output, the absolute deleted one-component
row is bounded by the manuscript's `C_in q`, before dividing by the half mass. -/
theorem rejected_row (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) L21.cut.halfGraph).Nonempty) (j : Fin 3) (u : ℝ) (hu : 0≤u)
    (x : Chart (ZMod p)) (hx : good x) :
    (softLaw hn).expect (fun y => if good y then 0 else |oneComponent u j x y|) ≤
      inputCorrection u (1/(p:ℝ)) (1/Real.sqrt (p:ℝ))*(1/(p:ℝ)) := by
  let μ := softLaw hn
  let q := 1/(p:ℝ)
  let r := 1/Real.sqrt (p:ℝ)
  let F := rawWeight u r
  let D := 1+2*u*Real.sqrt (p:ℝ)+u^2*(p:ℝ)
  let bad (y : Chart (ZMod p)) : ℝ := if good y then 0 else 1
  let spike (y : Chart (ZMod p)) : ℝ := if labels j y=labels j x ∨ labels j y=(labels j x).swap then 1 else 0
  have hp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hr : 0≤r := by unfold r; positivity
  have hF : 0≤F := by unfold F rawWeight selected; positivity
  have hD : 0≤D := by unfold D; positivity
  have hp0 : 0<Real.sqrt (p:ℝ) := Real.sqrt_pos.mpr hp
  have hlabel : (labels j x).1≠(labels j x).2 := by
    intro e; apply (by decide +kernel : ∀ j : Fin 3,slot j.val≠slot (j.val+3)) j
    exact ((mem_injLabellings_iff_feasible _ _).1 hx).1 _ (mem_univ _) _ (mem_univ _) e
  have hnabs (y : Chart (ZMod p)) : |(phiEven x y-1)+(phiOdd x y-1)|≤127 := abs_le.mpr
    ⟨by unfold phiEven phiOdd;linarith only [phi_nonneg (charts x).1 (charts y).1,phi_nonneg (charts x).2 (charts y).2],
     by unfold phiEven phiOdd;linarith only [phi_le_64 (charts x).1 (charts y).1,phi_le_64 (charts x).2 (charts y).2]⟩
  have point (y : Chart (ZMod p)) :
      (if good y then 0 else |oneComponent u j x y|) ≤ 127*(F*bad y+D*spike y) := by
    have hsp : 0 ≤ spike y := by unfold spike; split <;> norm_num
    by_cases hy : good y
    · simp only [hy,bad,↓reduceIte,mul_zero,zero_add]; positivity
    simp only [hy,bad,↓reduceIte,mul_one]
    unfold oneComponent tiltFactor; rw [abs_mul,abs_of_nonneg (sq_nonneg (1+u*score j x y))]
    apply mul_le_mul (hnabs y) _ (sq_nonneg _) (by norm_num)
    by_cases he : labels j y=labels j x ∨ labels j y=(labels j x).swap
    · have h := poly (double_score _ _ hlabel he) hu
      rw [Real.sq_sqrt hp.le] at h
      rw [show spike y=1 from ite_eq_left he,mul_one]
      exact h.trans (le_add_of_nonneg_left hF)
    · rw [show spike y=0 from ite_eq_right he,mul_zero,add_zero]
      apply (poly (ordinary h3 w _ _ hlabel he) hu).trans_eq
      unfold F rawWeight selected r; ring
  have hbad : μ.expect bad≤9/(p:ℝ) := by
    have h := bad_mass hn
    rw [ZMod.card,sum_filter] at h
    apply le_trans _ h
    apply le_of_eq; unfold FiniteLaw.expect; apply sum_congr rfl;intro y _
    unfold bad; by_cases hg : good y <;> simp [hg,μ]
  have hsp := double_mass hn j (labels j x)
  apply (μ.expect_mono point).trans
  rw [FiniteLaw.expect_const_mul,FiniteLaw.expect_add,FiniteLaw.expect_const_mul,FiniteLaw.expect_const_mul]
  apply (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hbad hF)
    (mul_le_mul_of_nonneg_left hsp hD)) (by norm_num : (0:ℝ)≤127)).trans_eq
  change 127*(F*(9/(p:ℝ))+D*(2/(p:ℝ)^2))=inputCorrection u q r*q
  unfold F inputCorrection D q r
  field_simp
  ring_nf
  rw [Real.sq_sqrt hp.le]

end Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles
