module

public import Supplement.SelectedUpperRowTwinFoldFeatures
public import Supplement.SelectedUpperRowTwinFoldPrices

/-! The weighted three-block matrix of the physical twenty-edge folded
row bounds the pure star kernel on the independent site laws. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.Fold
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.JointRows
  Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss
open LayerFold (Flat)
variable {p : ℕ} [Fact p.Prime]

private theorem weighted_ip (a d : ℝ) (u v : ZMod p→ℝ) :
    ip (FiniteLaw.uniform (ZMod p)) (fun t=>a*u t) (fun t=>d*v t) =
    (a*d)*ip (FiniteLaw.uniform (ZMod p)) u v := by
  unfold ip
  rw [←FiniteLaw.expect_const_mul]
  exact FiniteLaw.expect_congr _ fun t=>by ring

private theorem reweight (ν : Fin 6→FiniteLaw (ZMod p)) (f g : Flat p→ℝ) :
    mForm D J (rowParityCoef (p:=p) D) J (coefB D) (featU ν 1 f) (featW ν 1 f) (featU ν 1 g) (featW ν 1 g) =
    c^2*mForm dR J (aR p) J bR (fun i=>featU ν ((ws i)^2) f i) (fun T=>featW ν ((wa T)^2) f T)
      (fun i=>featU ν ((ws i)^2) g i) (fun T=>featW ν ((wa T)^2) g T) := by
  have U (h : Flat p→ℝ) (i : Fin 6) : featU ν 1 h i=(fun t=>ws i*featU ν ((ws i)^2) h i t) := by
    funext t
    simp only [featU,Real.sqrt_one,inv_one,one_mul,Real.sqrt_sq (ws_pos i).le,←mul_assoc,mul_inv_cancel₀ (ws_pos i).ne']
  have V (h : Flat p→ℝ) (T : Finset (Fin 6)) : featW ν 1 h T=(fun t=>wa T*featW ν ((wa T)^2) h T t) := by
    funext t
    have scale (a v z : ℝ) (nz : a≠0) : v*z=a*((a*v⁻¹)⁻¹*z) := by
      rw [mul_inv,inv_inv,←mul_assoc,←mul_assoc,mul_inv_cancel₀ nz,one_mul]
    simp only [featW,Real.sqrt_one,one_mul,Real.sqrt_sq (wa_pos T).le,inv_inv]
    exact scale _ _ _ (wa_pos T).ne'
  have hpal (j : Fin 6) : paley p (featU ν 1 g j)=(fun t=>ws j*paley p (featU ν ((ws j)^2) g j) t) := by
    rw [U];funext t;exact paley_const_mul .. 
  unfold mForm
  rw [mul_add,mul_add]
  congr 1
  · congr 1
    · rw [mul_sum]
      apply sum_congr rfl;intro i _
      rw [mul_sum]
      apply sum_congr rfl;intro j _
      rw [hpal,U,weighted_ip]
      unfold dR ws;ring
    · rw [mul_sum]
      apply sum_congr rfl;intro i _
      rw [mul_sum]
      apply sum_congr rfl;intro T _
      rw [U,V,weighted_ip]
      unfold aR ws wa;ring
  · rw [mul_sum]
    apply sum_congr rfl;intro j _
    rw [mul_sum]
    apply sum_congr rfl;intro T _
    rw [V,U,weighted_ip]
    unfold bR ws wa;ring

theorem pure (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (f g : Flat p→ℝ) (hf : (blockLaw (sites hp W hb)).expect f=0) (hg : (blockLaw (sites hp W hb)).expect g=0) :
    let ν := sites hp W hb
    |bform ν ν (pureKernel ν ν D J (rowParityCoef (p:=p) D) J (coefB D)) f g|≤
      (195/10)*(√(p:ℝ))⁻¹*nrm (blockLaw ν) f*nrm (blockLaw ν) g := by
  intro ν
  let r := (√(p:ℝ))⁻¹
  have hr : 0≤r := by positivity
  let uf (h : Flat p→ℝ) (i : Fin 6) := featU ν ((ws i)^2) h i
  let wf (h : Flat p→ℝ) (T : Finset (Fin 6)) := featW ν ((wa T)^2) h T
  have contraction (h : Flat p→ℝ) (hz : (blockLaw ν).expect h=0) :
      √(vectorNrm univ (uf h)^2+vectorNrm J (wf h)^2)≤nrm (blockLaw ν) h := by
    apply Real.sqrt_le_sqrt
    simp only [vectorNrm_sq]
    exact features (by omega : p≠2) ν _ _ (fun i=>sq_pos_of_pos (ws_pos i)) (fun T=>sq_pos_of_pos (wa_pos T))
      (site_density hp W hb) J (fun _ z=>mem_sets2.mp z) (arm_density hp W hb) hz
  have H := scalar h3 (uf f) (uf g) (wf f) (wf g)
  have price := H.trans (mul_le_mul (mul_le_mul_of_nonneg_left (contraction f hf) (by norm_num : (0:ℝ)≤1943/100))
    (contraction g hg) (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (FiveType.nrm_nonneg ..)))
  rw [pure_block_identity ν ν D J (rowParityCoef (p:=p) D) J (coefB D) (by norm_num : (0:ℝ)<1) f g hf hg,
    one_mul,reweight,abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg (sq_nonneg _)]
  have pd := mul_le_mul_of_nonneg_left price (mul_nonneg hr (sq_nonneg c))
  have nn := mul_nonneg hr (mul_nonneg (FiveType.nrm_nonneg (blockLaw ν) f) (FiveType.nrm_nonneg (blockLaw ν) g))
  change r*(c^2*_)≤(195/10)*r*_ * _
  unfold c at pd ⊢
  linarith only [pd,nn]

end Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.Fold
