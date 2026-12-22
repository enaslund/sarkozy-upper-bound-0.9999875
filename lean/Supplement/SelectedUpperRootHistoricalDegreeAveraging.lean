module

public import Supplement.SelectedUpperRootHistoricalDegreeVariance

/-! The physical mean-square column error follows from the per-site local
completion variance, the mean-one normalization of the cut, and the
previously verified bound on its constant-to-perpendicular block. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.DegreeBounds
open Finset HistoricalGrid Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.Cx Sarkozy.Labellings
open Sarkozy.InfluenceGlue

variable {p : ℕ} [Fact p.Prime]
variable (hn : (injLabellings (ZMod p) Root.LL22.G).Nonempty)

private theorem row_vector : Spectral.cutOp Root.LL22 hn (Spectral.cutOne Root.LL22 hn) =
    l2Map (Root.LL22.halfLaw hn) (row hn) := by
  let μ := Root.LL22.halfLaw hn
  ext x
  change (∑ y, Real.sqrt (μ.weight x)*cutKn Root.LL22 hn x y*Real.sqrt (μ.weight y)*
      (l2Map μ (fun _=>1)).ofLp y) = Real.sqrt (μ.weight x)*∑ y,μ.weight y*cutKn Root.LL22 hn x y
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [l2Map_ofLp,mul_one]
  calc _ = Real.sqrt (μ.weight x)*cutKn Root.LL22 hn x y*(Real.sqrt (μ.weight y)*Real.sqrt (μ.weight y)) := by ring
       _ = _ := by rw [Real.mul_self_sqrt (μ.nonneg y)]; ring

private theorem row_error (i : I) (hp : HistoricalGrid.floor (stage i)≤p) (paid : Paid .layer) (hp3 : p%4=3)
    (W : Target.Weil) (M : Target.MovingRoot) (F : Target.FourCycle) :
    (Root.LL22.halfLaw hn).expect (fun x=>(row hn x-1)^2) ≤ 1/10^10 := by
  have he := mean_error i hp paid hp3 W M F hn
  have e : (Root.LL22.halfLaw hn).expect (fun x=>(row hn x-1)^2) =
      ‖Spectral.cutOp Root.LL22 hn (Spectral.cutOne Root.LL22 hn)-Spectral.cutOne Root.LL22 hn‖^2 := by
    rw [row_vector,Spectral.cutOne,←map_sub,norm_l2Map_sq]
    rfl
  rw [e]
  have hm : 0≤(mixed .layer (stage i):ℝ) := by cases i <;> norm_num [stage,mixed]
  have hu := he.trans (mul_le_mul_of_nonneg_left (rate i hp) hm)
  have hh := (Rat.cast_le (K:=ℝ)).mpr (local_checks i).2.2.1
  push_cast at hh
  exact (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans hh

private theorem young (a b : ℝ) : (a+b)^2≤6/5*a^2+6*b^2 := by nlinarith only [sq_nonneg (a-5*b)]

private theorem row_second (he : (Root.LL22.halfLaw hn).expect (fun x=>(row hn x-1)^2)≤1/10^10) :
    (Root.LL22.halfLaw hn).expect (fun x=>(row hn x)^2)≤5/4 := by
  let μ := Root.LL22.halfLaw hn
  have h := μ.expect_mono (f:=fun x=>(row hn x)^2) (g:=fun x=>6/5 + 6*(row hn x-1)^2)
    (fun x=>by nlinarith only [young 1 (row hn x-1)])
  rw [FiniteLaw.expect_add,FiniteLaw.expect_const,FiniteLaw.expect_const_mul] at h
  change μ.expect (fun x=>(row hn x-1)^2)≤_ at he
  linarith

private theorem model_square (j : Site .layer) (x : Site .layer→ZMod p) :
    (∑ a,(DegreeModel.density .layer j x a)^2)/(p:ℝ)≤1024^2 := by
  rw [div_le_iff₀ (by exact_mod_cast (Fact.out : p.Prime).pos : 0<(p:ℝ))]
  calc _ ≤ ∑ _a : ZMod p,(1024:ℝ)^2 := sum_le_sum fun a _=>by
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (model_abs j x a) 2
       _ = _ := by rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_comm]

/-- If the row mass vanishes, its local conditional probabilities make no
contribution. The denominator of the local variance therefore needs to be
positive only on the supported rows with nonzero mass. -/
private theorem row_trace (i : I) (hp : HistoricalGrid.floor (stage i)≤p) (hw : WeilBound (ZMod p))
    (j : Site .layer) (x : Site .layer→ZMod p)
    (hv : x∈injLabellings (ZMod p) Root.LL22.halfGraph → Root.LL22.Ncount x≠0 → relativeVariance j x≤(localPrice i:ℝ)) :
    (Root.LL22.halfLaw hn).weight x*((p:ℝ)*∑ a,(correction hn j x a)^2) ≤
      (Root.LL22.halfLaw hn).weight x*
        (6/5*(row hn x)^2*(diagonalPrice i:ℝ)+6*(row hn x-1)^2*1024^2) := by
  classical
  let μ := Root.LL22.halfLaw hn
  by_cases hx : x ∈ injLabellings (ZMod p) Root.LL22.halfGraph
  · apply mul_le_mul_of_nonneg_left _ (μ.nonneg x)
    let d := DegreeModel.density .layer j x
    let P := cond hn j x
    let ρ := row hn x
    have hp0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
    have hfirst : ρ^2*((∑ a,((p:ℝ)*P a-d a)^2)/p)≤ρ^2*(diagonalPrice i:ℝ) := by
      by_cases hz : ρ=0
      · rw [hz]; simp only [zero_pow (by decide : 2≠0),zero_mul,le_refl]
      have hN : Root.LL22.Ncount x≠0 := by
        intro he
        apply hz
        change rhoK _ _ x=0
        rw [show rhoK _ _ x=_ from rhoK_eq_rowFun Root.LL22 hn x,Root.LL22.rho_eq hn x,he,Nat.cast_zero,zero_mul,zero_div]
      exact mul_le_mul_of_nonneg_left (local_diagonal i hp hw hn j x hx hN (hv hx hN)) (sq_nonneg _)
    have hb : (p:ℝ)*∑ a,(correction hn j x a)^2 =
        (∑ a,(ρ*((p:ℝ)*P a-d a)+(ρ-1)*d a)^2)/p := by
      rw [eq_div_iff hp0.ne',mul_sum,sum_mul]
      apply sum_congr rfl
      intro a _
      change (p:ℝ)*(ρ*P a-(p:ℝ)⁻¹*d a)^2*p=_
      field_simp
      ring
    rw [hb]
    have hy : (∑ a,(ρ*((p:ℝ)*P a-d a)+(ρ-1)*d a)^2) ≤
        6/5*ρ^2*(∑ a,((p:ℝ)*P a-d a)^2)+6*(ρ-1)^2*(∑ a,(d a)^2) := by
      rw [mul_sum,mul_sum,←sum_add_distrib]
      exact sum_le_sum fun a _=>(young _ _).trans_eq (by ring)
    have hm := mul_le_mul_of_nonneg_left (model_square j x) (sq_nonneg (ρ-1))
    apply (div_le_div_of_nonneg_right hy hp0.le).trans
    change _ ≤ 6/5*ρ^2*(diagonalPrice i:ℝ)+6*(ρ-1)^2*1024^2
    change (ρ-1)^2*((∑ a,(d a)^2)/(p:ℝ))≤_ at hm
    rw [add_div,mul_div_assoc,mul_div_assoc]
    nlinarith only [hfirst,hm]
  · have hz : μ.weight x=0 := halfLaw_weight_off Root.LL22 hn hx
    change μ.weight x*_≤μ.weight x*_
    rw [hz,zero_mul,zero_mul]

/-- The scalar leaf of the physical LL22 estimate. The data are counts
of actual admissible completions with one fixed site. -/
theorem one_test_of_local (i : I) (hp : HistoricalGrid.floor (stage i)≤p) (paid : Paid .layer) (hp3 : p%4=3)
    (W : Target.Weil) (M : Target.MovingRoot) (F : Target.FourCycle)
    (hv : ∀ (j : Site .layer) (x : Site .layer→ZMod p), x∈injLabellings (ZMod p) Root.LL22.halfGraph →
      Root.LL22.Ncount x≠0 → relativeVariance j x≤(localPrice i:ℝ)) : DegreeGram.OneTest Root.LL22 hn (budget i:ℝ) := by
  apply one_test i hp hp3 W hn
  let μ := Root.LL22.halfLaw hn
  have he := row_error hn i hp paid hp3 W M F
  have h2 := row_second hn he
  have hw := weilBound_of_target W p (by have := (floor52 (stage i)).trans hp; omega)
  have hd := (Rat.cast_nonneg (K:=ℝ)).mpr (local_checks i).2.1
  have hr (j : Site .layer) : (∑ x, μ.weight x*((p:ℝ)*∑ a,(correction hn j x a)^2)) ≤
      6/5*(5/4)*(diagonalPrice i:ℝ)+6/10^10*1024^2 := by
    apply (sum_le_sum fun x _=>row_trace hn i hp hw j x (hv j x)).trans
    change μ.expect (fun x=>6/5*(row hn x)^2*(diagonalPrice i:ℝ)+6*(row hn x-1)^2*1024^2)≤_
    rw [FiniteLaw.expect_add,FiniteLaw.expect_mul_const,FiniteLaw.expect_mul_const,FiniteLaw.expect_const_mul,FiniteLaw.expect_const_mul]
    change μ.expect (fun x=>(row hn x-1)^2)≤_ at he
    change μ.expect (fun x=>(row hn x)^2)≤_ at h2
    nlinarith only [mul_le_mul_of_nonneg_right h2 hd,he]
  unfold DegreeTrace.trace
  apply (sum_le_sum fun j _=>hr j).trans
  rw [sum_const,card_univ,show Fintype.card (Site .layer)=36 from Root.LL22_card_half,nsmul_eq_mul]
  have h := (Rat.cast_le (K:=ℝ)).mpr (local_checks i).2.2.2
  push_cast at h
  linarith only [h]

end Sarkozy.RecordInduction.UpperPrime.RootFrame.DegreeBounds
