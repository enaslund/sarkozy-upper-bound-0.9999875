module

public import Supplement.SelectedMiddleL21Cover
public import Supplement.SelectedMiddleL21Scalars

/-! Bound for the entire physical L21 nonstar bilinear form. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L21
open Finset Sarkozy.MiddlePrimeInputs Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.Labellings

private noncomputable def classKernel {p : ℕ} [Fact p.Prime] (i : Fin 66) (x y : Half → ZMod p) : ℝ :=
  ∑ S ∈ box i, ∏ e ∈ S, chiPair cut.sgn e x y

private theorem split_kernel {p : ℕ} [Fact p.Prime] (x y : Half → ZMod p) :
    SpectralD.Cx.nsKer cut x y = ∑ i : Fin 66,classKernel i x y := by
  rw [SpectralD.Cx.nsKer_eq,← exact_cover,sum_biUnion (fun i _ j _ h => boxes_disjoint i j h)]
  rfl

theorem physical_nonstar {p : ℕ} [Fact p.Prime] (hp : 2^24 ≤ p) (w : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) cut.halfGraph).Nonempty) (f g : (Half → ZMod p) → ℝ) :
    let μ := graphLaw cut.halfGraph hne
    |μ.expect (fun x => f x * μ.expect (fun y => SpectralD.Cx.nsKer cut x y * g y))| ≤
      (515/(p:ℝ))*Real.sqrt (μ.expect (fun x => f x^2))*Real.sqrt (μ.expect (fun y => g y^2)) := by
  intro μ
  let Λ := cmpLambda0 cut.halfGraph cut.sgn p 6 (TraceMixing.coarseErr p 2 6) 2
  let γ := cmpGamma p 6 4
  let N := Real.sqrt (μ.expect (fun x => f x^2))*Real.sqrt (μ.expect (fun y => g y^2))
  have hc : Fintype.card Half = 6 := by decide +kernel
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have γ0 : 0 ≤ γ := by dsimp [γ,cmpGamma]; positivity
  have hp0 : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have sig (i : Fin 66) (e : Edge) (he : e ∈ P i) : cut.sgn e.1 e.2 = 1 ∨ cut.sgn e.1 e.2 = -1 := by
    have h : ∀ e ∈ cut.crossPairs,cut.sgn e.1 e.2 = 1 ∨ cut.sgn e.1 e.2 = -1 := by decide +kernel
    exact h e ((valid i).1 he)
  have hi (i : Fin 66) :
      |μ.expect (fun x => f x * μ.expect (fun y => classKernel i x y * g y))| ≤
        (volume i:ℝ) * ((104/100)/p * N) := by
    have hw := witnesses i
    have hk := Sarkozy.ExtractionK.IsWitness.rectKer_opBound_acyclic hw (by omega : p ≠ 2) cut.sgn (sig i) (acyclic i)
    have h := extraction_compressed_class w cut.halfGraph cut.sgn (by decide +kernel) cut.sgn_antisymm
      hne (n := 6) hc.le (fun j => hehat_mid .l21 j) (hehat1_mid .l21 hp) (Δ:=4) (by decide +kernel)
      cut.crossPairs (P i) (A i) (by decide +kernel) (valid i) (witness i) hw (X i) (Z i) (covers i)
      (show (0:ℝ) ≤ 1 by norm_num) (by simpa [ZMod.card,witV,witW] using hk) f g
    have hd : Real.sqrt ((2:ℝ)^(row i).exponent) ≤ volume i := Real.sqrt_le_iff.mpr
      ⟨Nat.cast_nonneg _,by exact_mod_cast volume_sq i⟩
    let C := cmpOc cut.halfGraph (free i) (witV (witness i)) (witW (witness i)) (X i) (Z i)
    have hC : Real.exp (γ*C) ≤ Real.exp (γ*64) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (costs i) γ0)
    have hcE : TraceMixing.coarseErr p 2 6 < 1 := hehat1_mid .l21 hp
    have he (j : Half) : coarseError (rowsDeg0 cut.halfGraph j) p 6 < 1 := by
      have hv := hehat_mid (p:=p) .l21 j
      rw [ZMod.card] at hv
      exact hv.trans_lt hcE
    have Λ₀ : 0 ≤ Λ := by
      unfold Λ cmpLambda0
      exact div_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
        (mul_nonneg (sq_nonneg _) (prod_nonneg fun j _ => (sub_pos.mpr (he j)).le))
    have hF := (mul_le_mul_of_nonneg_left hC Λ₀).trans (factors hp)
    have hprice := mul_le_mul hd hF (mul_nonneg Λ₀ (Real.exp_nonneg _)) (Nat.cast_nonneg _)
    have hr2 : (Real.sqrt (p:ℝ))⁻¹^2 = (p:ℝ)⁻¹ := by rw [inv_pow,Real.sq_sqrt hp0.le]
    rw [ZMod.card] at h
    change |μ.expect (fun x => f x*μ.expect (fun y => classKernel i x y*g y))| ≤
      1 * (Real.sqrt (p:ℝ))⁻¹^2 * Real.sqrt ((2:ℝ)^_) * _ * Real.exp (_*_) *
      Real.sqrt (μ.expect (fun x => f x^2))*Real.sqrt (μ.expect (fun y => g y^2)) at h
    rw [exponents i,hr2] at h
    refine h.trans ?_
    calc _ = ((Real.sqrt (2^(row i).exponent)*(Λ*Real.exp (γ*C)))*(p:ℝ)⁻¹)*N := by
           dsimp only [Λ,γ,C,N,vD0,vN]; ring
         _ ≤ (((volume i:ℝ)*(104/100))*(p:ℝ)⁻¹)*N :=
           mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprice (inv_nonneg.mpr hp0.le)) hN
         _ = _ := by ring
  have split : μ.expect (fun x => f x * μ.expect (fun y => SpectralD.Cx.nsKer cut x y*g y)) =
      ∑ i : Fin 66, μ.expect (fun x => f x*μ.expect (fun y => classKernel i x y*g y)) := by
    simp_rw [split_kernel,sum_mul,FiniteLaw.expect_sum,mul_sum,FiniteLaw.expect_sum]
  rw [split]
  apply (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hi i).trans ?_)
  rw [← sum_mul,← Nat.cast_sum,volume_sum]
  change (495:ℝ)*((104/100)/p*N) ≤ _
  calc _ = ((495*(104/100))/(p:ℝ))*N := by ring
       _ ≤ (515/(p:ℝ))*N := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hp0.le) hN
       _ = _ := by dsimp only [N]; ring

end Sarkozy.RecordInduction.MiddleRoot.L21
