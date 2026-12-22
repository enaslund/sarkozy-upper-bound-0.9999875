module

public import Supplement.SelectedMiddleL20TiltNeighbourPrediction

/-! Linear prediction for each physical core orientation. The exact
conditional density differs from its two-mark product by at most 23r
on its support. The pair transform contributes a second factor of r. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.CoreFibre
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.SpectralC.TwoLabel
open Sarkozy.Labellings PairTransform
variable {p : ℕ} [Fact p.Prime]

private theorem lower_poly {r : ℝ} (h : Small r) :
    (1-23*r)*((1-3*r^2)*(1-7*r^2)) ≤ (1-(2*r^2+11*r))^2-16*r^2*(1+(2*r^2+11*r)) := by tilted_polynomial

private theorem upper_poly {r : ℝ} (h : Small r) :
    (1+(2*r^2+11*r))^2 ≤ (1+23*r)*((1-3*r^2)*(1-7*r^2)) := by tilted_polynomial

theorem correction_active (hp : 2^30≤p) (w : WeilBound (ZMod p)) (side : Bool) (b a : PairT (ZMod p))
    (h : Adm (marks side a.val b.val)) :
    |pinCorrection side b a-1| ≤ 23*(Real.sqrt p)⁻¹ := by
  let r := (Real.sqrt (p:ℝ))⁻¹
  let A := Kbar (marks side a.val b.val)
  let E := 2*r^2+11*r
  have d := Protected.Features.Schur.Uniform.primeRange (show 2^24≤p by omega)
  have small : Small r := small_of_prime hp
  have qp : (p:ℝ)⁻¹=r^2 := d.square
  have bounds := abs_le.mp (Kbar_dev (by rw [ZMod.ringChar_zmod_n]; omega) w h.1)
  have e : etaL (ZMod p)=E := by simpa only [etaL,Protected.Features.eta,ZMod.card] using d.eta_formula
  change -etaL (ZMod p) ≤ A-1 ∧ A-1 ≤ etaL (ZMod p) at bounds
  rw [e] at bounds
  have A1 : 1-E ≤ A := by linarith only [bounds.1]
  have A2 : A ≤ 1+E := by linarith only [bounds.2]
  have e0 : 0 ≤ 1-E := by unfold E; linarith only [small.2,d.sq_small]
  have lo := pow_le_pow_left₀ e0 A1 2
  have high := pow_le_pow_left₀ (e0.trans A1) A2 2
  have D : 0<(1-3*r^2)*(1-7*r^2) := mul_pos (by linarith only [d.sq_small]) (by linarith only [d.sq_small])
  have term := mul_le_mul_of_nonneg_left A2 (show 0 ≤ 16*r^2 by positivity)
  have negterm := mul_nonneg (show 0 ≤ 16*r^2 by positivity) (e0.trans A1)
  have low' : 1-23*r ≤ (A^2-16*r^2*A)/((1-3*r^2)*(1-7*r^2)) := by
    rw [le_div_iff₀ D]
    exact (lower_poly small).trans (by dsimp only [E] at lo term; linarith only [lo,term])
  have high' : (A^2-16*r^2*A)/((1-3*r^2)*(1-7*r^2)) ≤ 1+23*r := by
    rw [div_le_iff₀ D]
    exact (show A^2-16*r^2*A ≤ (1+E)^2 by linarith only [high,negterm]).trans (upper_poly small)
  rw [pinCorrection,qp,abs_le]
  change -_ ≤ (A^2-16*r^2*A)/_-1 ∧ (A^2-16*r^2*A)/_-1 ≤ _
  constructor <;> linarith only [low',high']

variable [Nonempty (PairT (ZMod p))]

theorem product_second {m : ZMod p→ℝ} (hm : ∀ u,m u^2=4*m u)
    (m0 : ∀ u,0 ≤ m u) (hM : (fieldLaw p).expect m ≤ 1) :
    nrm pairLaw (productWeight m)^2 ≤ 16/(1-(p:ℝ)⁻¹) := by
  have p1 : (1:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have p0 : (0:ℝ)<p := by linarith
  have D : 0<(p:ℝ)*(p-1) := mul_pos p0 (by linarith)
  have M0 := (fieldLaw p).expect_nonneg m0
  have M := pow_le_pow_left₀ M0 hM 2
  rw [one_pow,fieldLaw,FiniteLaw.expect_uniform,ZMod.card,div_pow,div_le_one (sq_pos_of_pos p0)] at M
  have e (b : PairT (ZMod p)) : productWeight m b^2=16*(m b.val.1*m b.val.2) := by
    rw [productWeight,mul_pow,hm,hm]; ring
  rw [nrm_sq_expect,funext e,FiniteLaw.expect_const_mul,pairLaw_expect (fun b => m b.1*m b.2)]
  simp only [←mul_sum,←sum_mul,←sq,ZMod.card]
  have e' : 16/(1-(p:ℝ)⁻¹)=16*((p:ℝ)^2/((p:ℝ)*(p-1))) := by field_simp
  rw [e']
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply div_le_div_of_nonneg_right _ D.le
  have N := sum_nonneg (s:=univ) (fun u _ => sq_nonneg (m u))
  linarith only [M,N]

theorem density_error (hp : 2^30≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (side : Bool) (b : PairT (ZMod p)) :
    nrm pairLaw (fun a => density side b a-productWeight (neighbour side b) a) ≤ 93*(Real.sqrt p)⁻¹ := by
  let r := (Real.sqrt (p:ℝ))⁻¹
  let m := neighbour side b
  let W := productWeight m
  have d := Protected.Features.Schur.Uniform.primeRange (show 2^24≤p by omega)
  have r0 : 0<r := d.radius.pos
  have neg (a : PairT (ZMod p)) : 0 ≤ W a := mul_nonneg (neighbour_range ..).1 (neighbour_range ..).1
  have e (a : PairT (ZMod p)) : |density side b a-W a| ≤ (23*r)*W a := by
    dsimp only [density]
    change |W a*pinCorrection side b a-W a| ≤ _
    rw [←mul_sub_one,abs_mul,abs_of_nonneg (neg a),mul_comm (23*r)]
    by_cases h : Adm (marks side a.val b.val)
    · exact mul_le_mul_of_nonneg_left (correction_active hp w side b a h) (neg a)
    · have Wzero : W a=0 := (gate h3 side b a).trans (ite_eq_right h)
      rw [Wzero,zero_mul,zero_mul]
  have E (a : PairT (ZMod p)) : (density side b a-W a)^2 ≤ (23*r)^2*W a^2 := by
    have he := pow_le_pow_left₀ (abs_nonneg _) (e a) 2
    rwa [sq_abs,mul_pow] at he
  have h2 := pairLaw.expect_mono E
  rw [FiniteLaw.expect_const_mul,←nrm_sq_expect,←nrm_sq_expect] at h2
  have H := product_second (fun u => (neighbour_range side b u).2.2) (fun u => (neighbour_range side b u).1)
    (neighbour_mean (by omega) side b)
  change nrm pairLaw W^2 ≤ _ at H
  rw [d.square] at H
  have bound : 16/(1-r^2) ≤ (93/23:ℝ)^2 := by
    rw [div_le_iff₀ (show 0<1-r^2 by linarith only [d.sq_small])]
    linarith only [d.sq_small]
  have A := mul_le_mul_of_nonneg_left (H.trans bound) (sq_nonneg (23*r))
  apply (abs_le_of_sq_le_sq' (h2.trans (A.trans_eq _)) (show 0 ≤ 93*r by positivity)).2
  ring

theorem core_prediction (hp : 2^30≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (side : Bool) (b : PairT (ZMod p)) :
    nrm pairLaw (predict (density side b)) ≤ (Real.sqrt p)⁻¹*(14142136/10000000+94*(Real.sqrt p)⁻¹) := by
  let r := (Real.sqrt (p:ℝ))⁻¹
  let W := productWeight (neighbour side b)
  let M := density side b
  have e (a : PairT (ZMod p)) : predict M a=predict W a+predict (fun v => M v-W v) a := by
    simp only [predict,mul_sub,FiniteLaw.expect_sub]; ring
  rw [funext e]
  apply (nrm_add_le pairLaw _ _).trans
  have H := (predict_norm (by omega) (fun v => M v-W v)).trans
    (mul_le_mul_of_nonneg_left (density_error hp h3 w side b) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
  apply (add_le_add (neighbour_prediction hp h3 w side b) H).trans_eq
  ring

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.CoreFibre
