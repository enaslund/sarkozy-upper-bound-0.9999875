module

public import Supplement.SelectedMiddleL20TiltSquareProtected
public import Supplement.SelectedMiddleL20TiltPhysicalLinear

/-! Full-space bilinear bound for the centered pair-square error before collisions. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.PairSquare
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Labellings Sarkozy.Recentering Sarkozy.PositiveRoots
open Protected.PrivatePin (fullLaw)
open Protected.Features Protected.Features.Schur WeightedRectangle

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

private theorem global_poly {r : ℝ} (h : Small r) :
    16*(1-r^2)^2+256*(1+2*r^2+11*r)^2*(4+2*r^2*(1-r^2)) ≤ 1080*(1-r^2)^2 := by
  tilted_polynomial

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] [Fact p.Prime] in
theorem sigma_close (hp : 2^30≤p) : |1-PairMeans.sigma p| ≤ 4*(p:ℝ)⁻¹ := by
  let r := (Real.sqrt (p:ℝ))⁻¹
  have h : Small r := small_of_prime hp
  have d := Uniform.primeRange (show 2^24≤p by omega)
  have pos : 0<1-r^2 := by dsimp only [r]; linarith only [d.sq_small]
  unfold PairMeans.sigma
  simp only [div_eq_mul_inv,one_mul,d.square]
  change |1-((1-2*r^2)^2+r^2*(1-3*r^2)^2*(1-r^2)⁻¹)| ≤ 4*r^2
  apply abs_le.mpr
  constructor <;> field_simp <;> tilted_polynomial

theorem global (hp : 2^30≤p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) (f g : Full p→ℝ) :
    |kernelForm (fullLaw p) (fullLaw p) errorKernel f g| ≤
      (1100*(p:ℝ)⁻¹)*nrm (fullLaw p) f*nrm (fullLaw p) g := by
  let r := (Real.sqrt (p:ℝ))⁻¹
  let c := rectPrice p
  let ν := fullLaw p
  have d := Uniform.primeRange (show 2^24≤p by omega)
  have h : Small r := small_of_prime hp
  have pos : 0<1-r^2 := by dsimp only [r]; linarith only [d.sq_small]
  have hc0 : 0≤c := Real.sqrt_nonneg _
  have hc : c≤2 := by
    have e := d.rectangle h3 ao
    change c≤r*(Uniform.leading+11200*r^2) at e
    have l : Uniform.leading+11200*r^2≤6 := by unfold Uniform.leading;linarith only [d.sq_small]
    linarith only [e,mul_le_mul_of_nonneg_left l h.1.le,h.2]
  have ha : aNorm p≤2 := by linarith only [d.a h3 w ao,d.sq_small]
  have hm := JointRows.PaleyGauss.chi_neg_one h3
  have R := rectangle_bound (show 2^24≤p by omega) h3 w four
  have S := soft_sq_price hm (by omega : p≠2) (weilBound_of_target w p (by omega)) four hc0 hc R ha f g
  have B := soft_norm_le hm hc0 hc R ha f g
  let D (x y : Full p) := Ksoft x y*sqMean score x y-Ksoft x y
  have eq (x y : Full p) : sqMean score x y=(1/3:ℝ)*(pairScore (x.1.val 0,x.1.val 1) (y.1.val 2,y.1.val 3)^2+
      pairScore x.2.val y.2.val^2+pairScore (x.1.val 2,x.1.val 3) (y.1.val 0,y.1.val 1)^2) := by
    rw [sqMean,Fin.sum_univ_three];rfl
  simp only [← eq,ZMod.card] at S
  let K := 4*(1/(p:ℝ))*2^2+(p:ℝ)*(256*((1+etaL (ZMod p))^2/(1-(p:ℝ)⁻¹))*
    ((4/(1-1/(p:ℝ))+2*(1/(p:ℝ)))*(1/(p:ℝ))^2))
  change |kernelForm ν ν D f g| ≤ K*nrm ν f*nrm ν g at S
  change |kernelForm ν ν Ksoft f g| ≤ 2^2*nrm ν f*nrm ν g at B
  have he : etaL (ZMod p)=2*r^2+11*r := by simpa only [etaL,Protected.Features.eta,ZMod.card] using d.eta_formula
  have pp : (p:ℝ)=(r^2)⁻¹ := by rw [←d.square,inv_inv]
  have scalar : K ≤ 1080*r^2 := by
    have dq : (p:ℝ)⁻¹=r^2 := d.square
    dsimp only [K]; rw [one_div,dq,he,pp]
    change 4*r^2*2^2+(r^2)⁻¹*(256*((1+(2*r^2+11*r))^2/(1-r^2))*((4/(1-r^2)+2*r^2)*(r^2)^2))≤1080*r^2
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right (global_poly h) (sq_nonneg r), h.1.ne']
  have form : errorKernel (p:=p)=fun x y=>D x y+(1-PairMeans.sigma p)*Ksoft x y := by
    funext x y;unfold errorKernel D;ring
  rw [form,Layer.kernelForm_add_kernel,kernelForm_smul]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have bb := mul_le_mul (sigma_close hp) B (abs_nonneg _) (by positivity)
  rw [d.square] at bb ⊢
  nlinarith only [S,bb,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right scalar (nrm_nonneg ν f)) (nrm_nonneg ν g),
    mul_nonneg (mul_nonneg (sq_nonneg r) (nrm_nonneg ν f)) (nrm_nonneg ν g)]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.PairSquare
