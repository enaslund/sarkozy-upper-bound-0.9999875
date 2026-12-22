module

public import Supplement.SelectedMiddleCoherentStarContraction
public import Supplement.SelectedMiddleCoherentStarPairResidual

/-! Complete signed estimate for the coherent chamber. For one trace the
aligned Z–V and W–E terms cost 15 and 35 inverse square roots, and each
mixed term costs at most ten. Their physical coefficients are 30, 4 and
2√30 respectively. Summing the 39 published weights costs 13/5. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.L20Cap Sarkozy.Labellings
open Sarkozy.SpectralC.TwoLabel Sarkozy.PositiveRoots.CoherentFrame Sarkozy.PartV.CoherentDictionary
open Protected.PrivatePin (fullLaw)
variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem starPair_trace_bound (hp : 2^45≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (four : Target.FourCycle)
    (sc) (hs : sc∈dictionary39) (f g : Full p→ℝ) :
    |kernelForm (fullLaw p) (fullLaw p) (traceTerm (swap rectangleStar rectangleStar) sc.1) f g| ≤
      (830*(p:ℝ)⁻¹)*nrm (fullLaw p) f*nrm (fullLaw p) g := by
  let ν := fullLaw p
  let r := rad p
  let N := nrm ν f*nrm ν g
  have r0 : 0≤r := (rad_pos (p:=p)).le
  have N0 : 0≤N := mul_nonneg (nrm_nonneg _ _) (nrm_nonneg _ _)
  have sm : r^2 ≤ (1/5000000)*r := by simpa only [sq] using mul_le_mul_of_nonneg_right (rad_small hp) r0
  let K := fun A => kernelForm ν ν A f g
  have ha : |K (zvPair sc.1)| ≤ 15*r*N := by
    change |kernelForm ν ν (crossKernel _ _) f g| ≤ _
    rw [crossKernel_form]
    have h := crossed_approx ν ν _ _ (by norm_num : (0:ℝ)≤26/100) (by norm_num : (0:ℝ)≤26/100)
      (show 0≤28*rad p by positivity) (show 0≤28*rad p by positivity)
      (zv_approx hp h3 w four sc hs true) (zv_approx hp h3 w four sc hs false) f g
    apply h.trans; rw [rad_sq,mul_assoc]
    apply mul_le_mul_of_nonneg_right _ N0
    change r^2*(26/100)*(26/100)+28*r*(26/100)+(26/100)*(28*r)+28*r*(28*r)≤15*r
    nlinarith only [sm,r0]
  have hd : |K (wePair sc.1)| ≤ 35*r*N := by
    change |kernelForm ν ν (crossKernel _ _) f g| ≤ _
    rw [crossKernel_form]
    have h := crossed_approx ν ν _ _ zero_le_one zero_le_one
      (show 0≤17*rad p by positivity) (show 0≤17*rad p by positivity)
      (we_approx hp h3 w four sc hs true) (we_approx hp h3 w four sc hs false) f g
    apply h.trans; rw [rad_sq,mul_assoc]
    apply mul_le_mul_of_nonneg_right _ N0
    change r^2*1*1+17*r*1+1*(17*r)+17*r*(17*r)≤35*r
    nlinarith only [sm,r0]
  have hb : |K (zeWv sc.1)| ≤ 10*r*N := by
    change |kernelForm ν ν (crossKernel _ _) f g| ≤ _
    rw [crossKernel_form]
    have h := cross_bound ν ν _ _ (by norm_num : (0:ℝ)≤1001/1000) (show 0≤9*rad p by positivity)
      (ze_bound hp h3 w sc.1 true) (wv_bound hp h3 sc hs false) f g
    apply h.trans; rw [mul_assoc]; apply mul_le_mul_of_nonneg_right _ N0; change (1001/1000)*(9*r)≤10*r; linarith only [r0]
  have hc : |K (wvZe sc.1)| ≤ 10*r*N := by
    change |kernelForm ν ν (crossKernel _ _) f g| ≤ _
    rw [crossKernel_form]
    have h := cross_bound ν ν _ _ (show 0≤9*rad p by positivity) (by norm_num : (0:ℝ)≤1001/1000)
      (wv_bound hp h3 sc hs true) (ze_bound hp h3 w sc.1 false) f g
    apply h.trans; rw [mul_assoc]; apply mul_le_mul_of_nonneg_right _ N0; change 9*r*(1001/1000)≤10*r; linarith only [r0]
  have eq : K (traceTerm (swap rectangleStar rectangleStar) sc.1)=
      r*(30*K (zvPair sc.1)+(2*Real.sqrt 30)*K (zeWv sc.1)+(2*Real.sqrt 30)*K (wvZe sc.1)+4*K (wePair sc.1)) := by
    dsimp only [K,r]; simp_rw [funext (fun x => funext (starStar_trace sc.1 x)),kernelForm_smul,Layer.kernelForm_add_kernel,kernelForm_smul]
  change |K (traceTerm (swap rectangleStar rectangleStar) sc.1)| ≤ _
  rw [eq,abs_mul,abs_of_nonneg r0]
  have triangle (a b c d : ℝ) : |a+b+c+d|≤|a|+|b|+|c|+|d| :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  apply (mul_le_mul_of_nonneg_left (triangle ..) r0).trans
  have sr : Real.sqrt 30 ≤ 6 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  simp only [abs_mul,abs_of_nonneg (show 0≤(30:ℝ) by norm_num),abs_of_nonneg (show 0≤(4:ℝ) by norm_num),
    abs_of_nonneg (show 0≤(2:ℝ) by norm_num),abs_of_nonneg (Real.sqrt_nonneg _)]
  have b := mul_le_mul (show 2*Real.sqrt 30≤12 by linarith only [sr]) hb (abs_nonneg _) (by norm_num)
  have c := mul_le_mul (show 2*Real.sqrt 30≤12 by linarith only [sr]) hc (abs_nonneg _) (by norm_num)
  apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ)≤30)) b) c)
    (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ)≤4))) r0).trans_eq
  dsimp only [r,N]; rw [rad_sq]; ring

theorem starPair_score_bound (hp : 2^45≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (four : Target.FourCycle)
    (f g : Full p→ℝ) : |kernelForm (fullLaw p) (fullLaw p) (scoreTerm (swap rectangleStar rectangleStar)) f g| ≤
      (2158*(p:ℝ)⁻¹)*nrm (fullLaw p) f*nrm (fullLaw p) g := by
  let ν := fullLaw p
  have E := score_price ν (swap rectangleStar rectangleStar) (fun _ => (1:ℝ)) f g
    (a:=(830*(p:ℝ)⁻¹)*nrm ν f*nrm ν g) (fun sc hs => by rw [one_mul]; exact starPair_trace_bound hp h3 w four sc hs f g)
  have sum : (dictionary39.map (fun sc => |(sc.2:ℝ)|)).sum=13/5 := by
    have h := congrArg (fun a : ℚ => (a:ℝ)) dictionary39_abs_sum
    simpa only [Rat.cast_list_sum,List.map_map,Function.comp_def,Rat.cast_abs,Rat.cast_div,Rat.cast_ofNat] using h
  simp only [mul_one,sum] at E; exact E.trans_eq (by ring)

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion

namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent
open Sarkozy.Cuts Sarkozy.Recentering Sarkozy.L20Cap Sarkozy.Labellings
open Protected.PrivatePin (fullLaw)

theorem starPair {p : ℕ} [Fact p.Prime] (hp : 2^45≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (four : Target.FourCycle) : StarPairLower p := by
  intro c b f _
  have h := (abs_le.mp (Expansion.starPair_score_bound hp h3 w four f f)).1
  apply LE.le.trans _ h
  nlinarith only [mul_nonneg (show 0≤(p:ℝ)⁻¹ by positivity) (sq_nonneg (nrm (fullLaw p) f))]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent

namespace Sarkozy.RecordInduction.MiddleRoot
open Sarkozy.PartV
open Tilt.Resummed (piece)

/-- The coherent chamber is certified on every selected prime. The middle
inputs still needed are the six individually tilted negative chamber
estimates and the one coherent layer estimate. -/
structure IndividualLowerCoherentLayerEstimates : Prop where
  individual : ∀ (j : Fin 6) (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart (piece j)≤p → p<pieceStop (piece j) →
    L20.Tilted.SelectedPrice.SoftLower j p
  coherentLayer : ∀ (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart 32≤p → p<pieceStop 32 → AtPrime 32 .layer p

theorem starPair_of_individualLowerCoherentLayer (w : Target.Weil) (four : Target.FourCycle) (h : IndividualLowerCoherentLayerEstimates) :
    StarPairCoherentLayerEstimates where
  individual := h.individual
  coherentPair p _ h3 hp _ := L20.Tilted.Coherent.starPair ((show pieceStart 32=2^45 by decide +kernel) ▸ hp) h3
    (Sarkozy.Labellings.weilBound_of_target w p (by omega)) four
  coherentLayer := h.coherentLayer

end Sarkozy.RecordInduction.MiddleRoot
