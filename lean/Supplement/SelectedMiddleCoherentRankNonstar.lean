module

public import Supplement.SelectedMiddleCoherentOneArm

/-! Both orientations of the rank/nonstar term in the physical 39-trace
dictionary. Pure core traces have one free core transform. The other
twenty-six also have a free private transform, saving another square root. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.Labellings Sarkozy.L20Cap
open Sarkozy.SpectralC.TwoLabel Sarkozy.SpectralD Sarkozy.PartV.CoherentDictionary Sarkozy.PositiveRoots.CoherentFrame
open Protected.PrivatePin (fullLaw)
open PairTransform (rowMass_abs)
variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

noncomputable def rankArm (C : CoreT (ZMod p)) (_ : PairT (ZMod p)) := rmass C
noncomputable def rankNonstar (x y : Full p) :=
  swap rectangleRemainder rankArm x y+swap rankArm rectangleRemainder x y

theorem rank_trace (hp : 2^45≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (A : CoreT (ZMod p)→PairT (ZMod p)→ℝ) {a : ℝ} (ha : 0≤a)
    (hA : ∀ g,nrm coreLaw (recOp pairLaw A g) ≤ a*nrm pairLaw g)
    (S : Support) (hS : (coreSupport false S).Nonempty)
    (f g : Full p→ℝ) {c : ℝ} (hc : 0≤c) (hV : ∀ F,nrm pairLaw (recOp (fieldLaw p) (pairFeature (privateSupport true S)) F) ≤ c*nrm (fieldLaw p) F) :
    |kernelForm (fullLaw p) (fullLaw p) (traceTerm (swap A rankArm) S) f g| ≤
      ((9/4)*a*c*(1+23*rad p))*nrm (fullLaw p) f*nrm (fullLaw p) g := by
  let K := fun x y : Full p => A x.1 y.2*chamberTrace S x y
  let G := fun y : Full p => rmass y.1*g y
  have e : kernelForm (fullLaw p) (fullLaw p) (traceTerm (swap A rankArm) S) f g=
      Real.sqrt p*kernelForm (fullLaw p) (fullLaw p) K f G := by
    unfold traceTerm; rw [kernelForm_smul]
    congr 1
    simp only [kernelForm_apply,K,G,swap,rankArm]
    congr 1; funext x; congr 1
    exact (fullLaw p).expect_congr fun y => by ring
  have h := arm_modulation coreLaw pairLaw (fieldLaw p) A (coreFeature (coreSupport true S))
    (coreFeature (coreSupport false S)) (pairFeature (privateSupport true S)) (pairFeature (privateSupport false S))
    (fun x z => abs_prod_chiRe_le (coreSupport true S) x.val z)
    (fun x z => abs_prod_chiRe_le (privateSupport false S) ![x.val.1,x.val.2] z) ha
    (show 0≤(9/4)*rad p by positivity [rad_pos (p:=p)]) hc hA (core_raw hp h3 w _ hS) hV f G
  have H : |kernelForm (fullLaw p) (fullLaw p) K f G| ≤
      (a*((9/4)*rad p)*c)*nrm (fullLaw p) f*nrm (fullLaw p) G := by
    dsimp only [K]; simp_rw [chamberTrace_core]; exact h
  have nn : 0≤1+23*rad p := by positivity [rad_pos (p:=p)]
  have n := nrm_mul_le (fullLaw p) (fun x : Full p => rmass x.1) g nn
    (fun x => rowMass_abs (by omega : 2^30≤p) h3 w x.1)
  rw [e,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (mul_le_mul_of_nonneg_left (H.trans (mul_le_mul_of_nonneg_left n (by positivity [rad_pos (p:=p),nrm_nonneg (fullLaw p) f]))) (Real.sqrt_nonneg _)).trans_eq
  calc _ = (Real.sqrt p*rad p)*(((9/4)*a*c*(1+23*rad p))*nrm (fullLaw p) f*nrm (fullLaw p) g) := by ring
       _ = _ := by rw [rad_sqrt,one_mul]

omit [Nonempty (CoreT (ZMod p))] in
theorem empty_private (F : ZMod p→ℝ) :
    nrm pairLaw (recOp (fieldLaw p) (pairFeature ∅) F) ≤ 1*nrm (fieldLaw p) F := by
  rw [one_mul]
  apply le_of_sq_le_sq _ (nrm_nonneg _ _)
  simp only [nrm_sq_expect,pairFeature,StarMatrix.psi,prod_empty,recOp,one_mul,FiniteLaw.expect_const]
  exact (fieldLaw p).mean_sq_le_second_moment _

theorem rank_nonstar_cost (hp : 2^45≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (four : Target.FourCycle)
    (f g : Full p→ℝ) :
    |kernelForm (fullLaw p) (fullLaw p) (scoreTerm (swap rectangleRemainder rankArm)) f g| ≤
      (553*(p:ℝ)⁻¹)*nrm (fullLaw p) f*nrm (fullLaw p) g := by
  let ν := fullLaw p
  let a := 282*(p:ℝ)⁻¹
  let C := fun S => (if pureCore S then 635 else 1 : ℚ)
  let H := fun S => kernelForm ν ν (traceTerm (swap rectangleRemainder rankArm) S) f g
  have ha : 0≤a := by dsimp [a]; positivity
  have hA := rectangleRemainder_norm w four h3 (show 2^40≤p by omega)
  have price (sc) (hs : sc ∈ dictionary39) : |H sc.1| ≤ (C sc.1:ℝ)*((p:ℝ)⁻¹*nrm ν f*nrm ν g) := by
    obtain ⟨_,h₂,hpr⟩ := support_classes sc hs
    apply LE.le.trans _ (le_of_eq (show ((C sc.1:ℝ)*(p:ℝ)⁻¹)*nrm ν f*nrm ν g=_ by ring))
    by_cases hpure : pureCore sc.1=true
    · rw [ite_eq_left hpure] at hpr
      have hV : ∀ F,nrm pairLaw (recOp (fieldLaw p) (pairFeature (privateSupport true sc.1)) F)≤1*nrm (fieldLaw p) F := by
        rw [hpr.1]; exact empty_private
      apply (rank_trace hp h3 w rectangleRemainder ha hA sc.1 h₂ f g zero_le_one hV).trans
      apply mul_le_mul_of_nonneg_right _ (nrm_nonneg _ _)
      apply mul_le_mul_of_nonneg_right _ (nrm_nonneg _ _)
      simp only [C,ite_eq_left hpure,Rat.cast_ofNat,a,mul_one]
      calc _ = ((9/4)*282*(1+23*rad p))*(p:ℝ)⁻¹ := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [rad_small hp]) (by positivity)
    · rw [ite_eq_right hpure] at hpr
      have r0 := (rad_pos (p:=p)).le
      apply (rank_trace hp h3 w rectangleRemainder ha hA sc.1 h₂ f g
        (show 0≤(1001/1000)*rad p by positivity) (pair_raw hp h3 _ hpr.1)).trans
      apply mul_le_mul_of_nonneg_right _ (nrm_nonneg _ _)
      apply mul_le_mul_of_nonneg_right _ (nrm_nonneg _ _)
      simp only [C,ite_eq_right hpure,Rat.cast_one,a,one_mul]
      have r := rad_small hp
      have r₂ := mul_le_mul r r r0 (by norm_num)
      calc _ = ((9/4)*282*((1001/1000)*rad p)*(1+23*rad p))*(p:ℝ)⁻¹ := by ring
           _ ≤ _ := mul_le_of_le_one_left (by positivity) (by nlinarith only [r,r₂])
  have B := score_price ν (swap rectangleRemainder rankArm) (fun S => (C S:ℝ)) f g price
  have n : (dictionary39.map (fun sc => |sc.2| * C sc.1)).sum=8281/15 := by decide +kernel
  have h := congrArg (fun x : ℚ => (x:ℝ)) n
  simp only [Rat.cast_list_sum,List.map_map,Function.comp_def,Rat.cast_abs,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] at h
  rw [h] at B
  apply B.trans
  change _ ≤ _*nrm ν f*nrm ν g
  have pos : 0 ≤ (p:ℝ)⁻¹*nrm ν f*nrm ν g := by positivity [nrm_nonneg ν f,nrm_nonneg ν g]
  linarith only [pos]

theorem rank_nonstar_bound (hp : 2^45≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (four : Target.FourCycle)
    (f g : Full p→ℝ) :
    |kernelForm (fullLaw p) (fullLaw p) (scoreTerm rankNonstar) f g| ≤
      (1106*(p:ℝ)⁻¹)*nrm (fullLaw p) f*nrm (fullLaw p) g := by
  let A := scoreTerm (swap (p:=p) rectangleRemainder rankArm)
  have e : (scoreTerm rankNonstar : Full p→Full p→ℝ)=fun x y => A x y+A y x := by
    funext x y; dsimp only [scoreTerm,rankNonstar,swap,A]; rw [H_sym y x]; ring
  rw [e,Layer.kernelForm_add_kernel,kernelForm_transpose (fullLaw p) (fullLaw p) A g f]
  apply (abs_add_le _ _).trans
  apply (add_le_add (rank_nonstar_cost hp h3 w four f g) (rank_nonstar_cost hp h3 w four g f)).trans_eq
  ring

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
