module

public import Supplement.SelectedSignedSkewForm
public import Sarkozy.MiddleRecords.MirrorKernel
public import Sarkozy.TraceMixing.PaleyFeatures3

/-! Size and compressed matrix of the single three-arm star of the signed fold. -/
@[expose] public section
namespace Sarkozy.RecordInduction.VerifiedFold.Leading

open Finset Sarkozy.PrimeGram Sarkozy.MiddleRecords Sarkozy.TraceMixing Sarkozy.SignedEstimates
  Sarkozy.SignedComponents
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "pF" => (Fintype.card F : ℝ)
local notation "T" => Fin 3 → F

private theorem equal_A3 (h : F → ℝ) (a b : F) : A3op h a b = featA3 h a b := by
  unfold A3op featA3
  rw [mul_sum,←sum_neg_distrib]
  congr 1
  apply sum_congr rfl; intro i _
  ring

private theorem scale_P (v : ℝ) (h : F → ℝ) (a : F) :
    paleyOp (fun s => v*h s) a = v*paleyOp h a := by
  unfold paleyOp
  simp only [mul_sum]
  apply sum_congr rfl; intro i _
  ring

private theorem scale_A (v : ℝ) (h : F → ℝ) (a b : F) :
    featA3 (fun s => v*h s) a b = v*featA3 h a b := by
  unfold featA3
  simp only [mul_sub,mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intro i _ <;> ring

theorem norm_arm_sq (hR : ringChar F ≠ 2) (h3 : Fintype.card F%4=3) (t : ℝ)
    (h : F → ℝ) (hh : ∑ s, h s=0) :
    hfSum (fun _ a b => (Atop t h a b)^2) ≤
      fibreSize F*(pF⁻¹*featGammaSq F)*(1+t^2+(1-t)^2)*∑ i,h i^2 := by
  have scale0 (v : ℝ) : ∑ i,v*h i=0 := by rw [←mul_sum,hh,mul_zero]
  have hs := features_norm_bound hR h3 (fun i => t*h i) h (fun i => (1-t)*h i) (scale0 _) hh (scale0 _)
  have e (a b : F) : paleyOp (fun i => t*h i) b + paleyOp h a +
      featA3 (fun i => (1-t)*h i) a b = Atop t h a b := by
    rw [scale_P,scale_A,Atop,equal_A3]
    ring
  simp only [e,mul_pow,←mul_sum] at hs
  convert hs using 1; ring

theorem compressed_arm (hR : ringChar F ≠ 2) (h3 : Fintype.card F%4=3) (t : ℝ)
    (g h : F → ℝ) (hh : ∑ s,h s=0) :
    hfSum (fun s a b => g s*Atop t h a b) = fibreSize F*∑ s,g s*
      ((-t/(pF-1)+1/((pF-1)*(pF-2))+2*(1-t)/(pF*(pF-1)*(pF-2)))*h s +
       (-(1+t)/(pF-1))*paleyOp h s) := by
  have h' := hfSum_V0_Axi hR h3 t 1 (1-t) g h hh
  have e (a b : F) : t*paleyOp h b+1*paleyOp h a+(1-t)*featA3 h a b = Atop t h a b := by
    rw [Atop,equal_A3]; ring
  simpa only [e,add_comm t 1] using h'

theorem centred_arm (hR : ringChar F ≠ 2) (t : ℝ) (h : F → ℝ) {a b : F} (hab : a≠b) :
    Atop t (cen h) a b = Atop t h a b := by
  let c := pF⁻¹*∑ s,h s
  have hP (z : F) : paleyOp (cen h) z = paleyOp h z := by
    have hconst := paleyOp_const (F:=F) hR c z
    unfold paleyOp at hconst ⊢
    unfold cen
    change _ = _
    simp only [mul_sub,sum_sub_distrib,mul_sub]
    dsimp only [c] at hconst
    linarith only [hconst]
  have hA : featA3 (cen h) a b = featA3 h a b := by
    have hconst : featA3 (fun _ : F => c) a b = 0 := by
      have ht := scale_A c (fun _ : F => (1:ℝ)) a b
      simpa only [mul_one,featA3_const hR hab,mul_zero] using ht
    have linear : featA3 (cen h) a b = featA3 h a b - featA3 (fun _ => c) a b := by
      unfold featA3
      change (∑ s, -(pF⁻¹ * (h s - c)) * _) - _ = _
      rw [show (∑ s, -(pF⁻¹ * (h s - c))*((quadraticChar F (s-a):ℝ)*(quadraticChar F (s-b):ℝ))) =
        (∑ s, -(pF⁻¹ * h s)*((quadraticChar F (s-a):ℝ)*(quadraticChar F (s-b):ℝ))) -
        (∑ s, -(pF⁻¹ * c)*((quadraticChar F (s-a):ℝ)*(quadraticChar F (s-b):ℝ))) by
          rw [←sum_sub_distrib]; apply sum_congr rfl; intro i _; ring]
      unfold cen
      rw [sum_sub_distrib]
      dsimp only [c]
      ring
    rw [linear,hconst,sub_zero]
  rw [Atop,Atop,hP,hP,equal_A3,equal_A3,hA]

end Sarkozy.RecordInduction.VerifiedFold.Leading
