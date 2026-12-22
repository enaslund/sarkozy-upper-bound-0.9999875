module

public import Supplement.SelectedMiddleL20TiltCubicStarArms

/-! The private score placement exchanges the two half coordinates. Its diagonal
exception on the private arm pairs with the weighted mean, which vanishes for both
projections in the mixed block. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.L20Cap Sarkozy.Labellings
open Protected.PrivatePin (fullLaw)
open Protected.Features Protected.Features.Schur
open Sarkozy.SpectralC.TwoLabel (fieldLaw)
open Sarkozy.PositiveRoots.CoherentFrame (rectangleStar coreWKernel pairVKernel pairEKernel coreZKernel coreW_norm)
open Coherent Coherent.Expansion

private theorem swapped_transpose {X Y : Type*} [Fintype X] [Fintype Y] (α : FiniteLaw X) (β : FiniteLaw Y)
    (K : Y×X→Y×X→ℝ) (f g : X×Y→ℝ) :
    kernelForm (α.product β) (α.product β) (fun x y=>K (y.2,y.1) (x.2,x.1)) f g=
      kernelForm (β.product α) (β.product α) K (fun x=>g (x.2,x.1)) (fun x=>f (x.2,x.1)) := by
  rw [kernelForm_prodComm]
  exact kernelForm_transpose (β.product α) (β.product α) K (fun x=>g (x.2,x.1)) (fun x=>f (x.2,x.1))

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem mixed_private_star (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (four : Target.FourCycle)
    (f g : Full p→ℝ) (hg : massMean g=0) :
    |kernelForm (fullLaw p) (fullLaw p) (fun x y=>rectangleStar x.1 y.2*rmass y.1*pairScoreK x.2 y.2) f g|≤
      (250*(p:ℝ)⁻¹)*nrm (fullLaw p) f*nrm (fullLaw p) g := by
  let π := fieldLaw p
  let ν := fullLaw p
  let μ := (pairLaw (F:=ZMod p)).product (coreLaw (F:=ZMod p))
  let r := rad p
  let A := armKernel π π privateMark pairVKernel privateMark zCore
  let B := armKernel π π privateMark pairEKernel privateMark coreWKernel
  let F := fun x : PairT (ZMod p)×CoreT (ZMod p)=>f (x.2,x.1)
  let G := fun x : PairT (ZMod p)×CoreT (ZMod p)=>massTimes g (x.2,x.1)
  have r0 := (rad_pos (p:=p)).le
  have small : r≤1/32768 := ProductRange.r_upper hp
  have hw := weilBound_of_target w p (by omega : p≠2)
  have gm : μ.expect G=0 := by
    change (pairLaw.product coreLaw).expect (fun x : PairT (ZMod p)×CoreT (ZMod p)=>massTimes g (x.2,x.1))=0
    rw [FiniteLaw.expect_product,Cuts.expect_comm]
    simpa only [massMean,fullLaw,FiniteLaw.expect_product,massTimes] using hg
  have a := rankfactor_norm pairLaw coreLaw π π (fun b q=>privateMark b q.1*pairVKernel b q.2) privateMark zCore
    (fun _=>0) (show 0≤3*r by positivity) r0 (by norm_num : (0:ℝ)≤1001/1000)
    (fun v=>by simp only [sub_zero];exact ProductRange.pair_free hp univ (by decide) v)
    (mark_pair_op hp) (ProductRange.coreZKernel_norm_full hw h3 hp) G F gm
  have b := rankfactor_norm pairLaw coreLaw π π (fun b q=>privateMark b q.1*pairEKernel b q.2) privateMark coreWKernel
    literalMean (show 0≤4*r by positivity) r0 zero_le_one (ProductRange.rawE_residual hp h3 four)
    (mark_pair_op hp) (fun v=>by rw [one_mul];exact coreW_norm h3 v) G F gm
  have eq (x y : Full p) : rectangleStar x.1 y.2*rmass y.1*pairScoreK x.2 y.2=
      (Real.sqrt 30*A (y.2,y.1) (x.2,x.1)+2*B (y.2,y.1) (x.2,x.1))*rmass y.1 := by
    dsimp only [A,B]
    rw [armKernel_product,armKernel_product]
    simp only [pairScoreK,PairTransform.score_ip,private_mark_eq]
    rw [ip_comm π (PairTransform.kernel y.2),ip_comm π (pairVKernel y.2),ip_comm π (pairEKernel y.2)]
    unfold rectangleStar
    change ((r*Real.sqrt 30)*ip π (zCore x.1) (pairVKernel y.2)+(2*r)*ip π (coreWKernel x.1) (pairEKernel y.2))*_*_ = _
    linear_combination ((Real.sqrt 30*ip π (zCore x.1) (pairVKernel y.2)+2*ip π (coreWKernel x.1) (pairEKernel y.2))*
      (rmass y.1*ip π (PairTransform.kernel x.2) (PairTransform.kernel y.2))) * rad_sqrt (p:=p)
  rw [weighted_sum ν _ (fun x y=>A (y.2,y.1) (x.2,x.1)) (fun x y=>B (y.2,y.1) (x.2,x.1)) (fun y=>rmass y.1) eq]
  change |Real.sqrt 30*kernelForm (coreLaw.product pairLaw) (coreLaw.product pairLaw) (fun x y=>A (y.2,y.1) (x.2,x.1)) f (massTimes g)+
    2*kernelForm (coreLaw.product pairLaw) (coreLaw.product pairLaw) (fun x y=>B (y.2,y.1) (x.2,x.1)) f (massTimes g)|≤_
  rw [swapped_transpose,swapped_transpose,rad_sq]
  have nF : nrm μ F=nrm ν f := nrm_prodComm coreLaw pairLaw f
  have nG : nrm μ G=nrm ν (massTimes g) := nrm_prodComm coreLaw pairLaw (massTimes g)
  change |kernelForm μ μ A G F|≤(3*r*r*(1001/1000))*nrm μ G*nrm μ F at a
  change |kernelForm μ μ B G F|≤(4*r*r*1)*nrm μ G*nrm μ F at b
  rw [nF,nG,mul_right_comm _ (nrm ν (massTimes g))] at a b
  exact sum_price small (nrm_nonneg _ _) (nrm_nonneg _ _) (nrm_nonneg _ _) (mass_test_norm hp h3 w g) a b
    (by nlinarith only [sq_nonneg r]) (by nlinarith only [sq_nonneg r])

private theorem star_arm_bound (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) (f g : Full p→ℝ) (hf : massMean f=0) (hg : massMean g=0) :
    |kernelForm (fullLaw p) (fullLaw p) (oneArm rectangleStar) f g|≤(250*(p:ℝ)⁻¹)*nrm (fullLaw p) f*nrm (fullLaw p) g := by
  let K (j : Fin 3) (x y : Full p) := rectangleStar x.1 y.2*rmass y.1*score j x y
  have eq : oneArm (p:=p) rectangleStar=fun x y=>(1/3:ℝ)*∑ j,K j x y := by
    funext x y; unfold oneArm etaBar K;rw [←mul_sum];ring
  rw [eq];apply average;intro j
  fin_cases j
  · exact mixed_core_star hp h3 w ao four false f g hf
  · exact mixed_private_star hp h3 w four f g hg
  · exact mixed_core_star hp h3 w ao four true f g hf

theorem mixed_form_bound (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) (F : Full p→ℝ) :
    |kernelForm (fullLaw p) (fullLaw p) linearScore (H F) (P F)|≤
      (1196*(p:ℝ)⁻¹)*nrm (fullLaw p) (H F)*nrm (fullLaw p) (P F) := by
  let ν := fullLaw p
  let A := kernelForm ν ν
  have h := massMean_H F
  have m := massMean_P (WeightedRectangle.point_mass (by omega : 1024≤p) h3 w) F
  have a := star_arm_bound hp h3 w ao four (H F) (P F) h m
  have b := star_arm_bound hp h3 w ao four (P F) (H F) m h
  have c := mixed_star_difference hp h3 w ao four F
  have e : A starredScore (H F) (P F)=A (oneArm rectangleStar) (H F) (P F)+A (oneArm rectangleStar) (P F) (H F) := by
    change kernelForm ν ν (fun x y=>oneArm rectangleStar x y+oneArm rectangleStar y x) (H F) (P F)=_
    rw [Layer.kernelForm_add_kernel,kernelForm_transpose ν ν (oneArm rectangleStar) (P F) (H F)]
  have tri := abs_add_le (A (oneArm rectangleStar) (H F) (P F)) (A (oneArm rectangleStar) (P F) (H F))
  rw [←e] at tri
  have tot := abs_add_le (A linearScore (H F) (P F)-A starredScore (H F) (P F)) (A starredScore (H F) (P F))
  rw [sub_add_cancel] at tot
  change |A linearScore (H F) (P F)-A starredScore (H F) (P F)|≤_ at c
  change |A (oneArm rectangleStar) (H F) (P F)|≤_ at a
  change |A (oneArm rectangleStar) (P F) (H F)|≤_ at b
  change |A linearScore (H F) (P F)|≤_
  linarith only [a,b,c,tri,tot]

theorem mixed_verified (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) : MixedError p := by
  intro F
  have h := (abs_le.mp (mixed_form_bound hp h3 w ao four F)).1
  have n : 0≤(p:ℝ)⁻¹*nrm (fullLaw p) (H F)*nrm (fullLaw p) (P F) := by
    positivity [nrm_nonneg (fullLaw p) (H F),nrm_nonneg (fullLaw p) (P F)]
  linarith only [h,n]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
