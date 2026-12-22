module

public import Supplement.SelectedUpperRowOrdinaryLayerFeatures

/-! Contraction of the physical twelve-site star on the independent conditional site laws. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.JointRows
  Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss
variable {p : ℕ} [Fact p.Prime]

private theorem weighted_ip (a d : ℝ) (u v : ZMod p→ℝ) :
    ip (FiniteLaw.uniform (ZMod p)) (fun t=>a*u t) (fun t=>d*v t) =
    (a*d)*ip (FiniteLaw.uniform (ZMod p)) u v := by
  unfold ip
  rw [←FiniteLaw.expect_const_mul]
  exact FiniteLaw.expect_congr _ fun t=>by ring

private theorem reweight (s : Bool) (ν : I→FiniteLaw (ZMod p)) (f g : Flat p→ℝ) :
    mForm (coeff s) J (rowParityCoef (p:=p) (coeff s)) J (coefB (coeff s)) (featU ν 1 f) (featW ν 1 f) (featU ν 1 g) (featW ν 1 g) =
    c^2*mForm (dR s) J (aR p s) J (bR s) (fun i=>featU ν ((ws)^2) f i) (fun T=>featW ν ((wa T)^2) f T)
      (fun i=>featU ν ((ws)^2) g i) (fun T=>featW ν ((wa T)^2) g T) := by
  have U (h : Flat p→ℝ) (i : I) : featU ν 1 h i=(fun t=>ws*featU ν ((ws)^2) h i t) := by
    funext t
    simp only [featU,Real.sqrt_one,inv_one,one_mul,Real.sqrt_sq ws_pos.le,←mul_assoc,mul_inv_cancel₀ ws_pos.ne']
  have V (h : Flat p→ℝ) (T : Finset (I)) : featW ν 1 h T=(fun t=>wa T*featW ν ((wa T)^2) h T t) := by
    funext t
    have scale (a v z : ℝ) (nz : a≠0) : v*z=a*((a*v⁻¹)⁻¹*z) := by
      rw [mul_inv,inv_inv,←mul_assoc,←mul_assoc,mul_inv_cancel₀ nz,one_mul]
    simp only [featW,Real.sqrt_one,one_mul,Real.sqrt_sq (wa_pos T).le,inv_inv]
    exact scale _ _ _ (wa_pos T).ne'
  have hpal (j : I) : paley p (featU ν 1 g j)=(fun t=>ws*paley p (featU ν ((ws)^2) g j) t) := by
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

noncomputable abbrev lead (s : Bool) : ℝ := if s then 174 else 84

def ScalarFrame (p : ℕ) [Fact p.Prime] (s : Bool) : Prop :=
  ∀ (u v : I→ZMod p→ℝ) (U V : Finset I→ZMod p→ℝ),
    (∀i j,¬overlap i j→∀t,u i t*u j t=0) → (∀i j,¬overlap i j→∀t,v i t*v j t=0) →
    |mForm (dR s) J (aR p s) J (bR s) u U v V|≤
      lead s*Real.sqrt (vectorNrm univ u^2+vectorNrm J U^2)*Real.sqrt (vectorNrm univ v^2+vectorNrm J V^2)

theorem pure_of_arms (odd : p≠2) (ν : I→FiniteLaw (ZMod p)) (s : Bool) (frame : ScalarFrame p s)
    (dens : ∀i t,(ν i).weight t≤κ/(p:ℝ))
    (energy : ∀T∈J,∀g:ZMod p→ℝ,ip (blockLaw ν) (wOp ν T g) (wOp ν T g)≤
      (wa T)^2*(p:ℝ)⁻¹*ip (FiniteLaw.uniform (ZMod p)) g g)
    (disj : ∀f:Flat p→ℝ,∀i j,¬overlap i j → ∀t,featU ν (ws^2) f i t*featU ν (ws^2) f j t=0)
    (f g : Flat p→ℝ) (hf : (blockLaw ν).expect f=0) (hg : (blockLaw ν).expect g=0) :
    |bform ν ν (pureKernel ν ν (coeff s) J (rowParityCoef (p:=p) (coeff s)) J (coefB (coeff s))) f g|≤
      (lead s+2/5)*(√(p:ℝ))⁻¹*nrm (blockLaw ν) f*nrm (blockLaw ν) g := by
  let r := (√(p:ℝ))⁻¹
  have hr : 0≤r := by positivity
  let uf (h : Flat p→ℝ) (i : I) := featU ν (ws^2) h i
  let wf (h : Flat p→ℝ) (T : Finset I) := featW ν ((wa T)^2) h T
  have contraction (h : Flat p→ℝ) (hz : (blockLaw ν).expect h=0) :
      √(vectorNrm univ (uf h)^2+vectorNrm J (wf h)^2)≤nrm (blockLaw ν) h := by
    apply Real.sqrt_le_sqrt
    simp only [vectorNrm_sq]
    exact Twin.Fold.features_of_arms odd ν _ _ (fun _=>sq_pos_of_pos ws_pos)
      (fun T=>sq_pos_of_pos (wa_pos T)) dens J (fun _ z=>mem_sets2.mp z)
      energy hz
  have H := frame (uf f) (uf g) (wf f) (wf g) (disj f) (disj g)
  have l0 : 0≤lead s := by cases s <;> norm_num [lead]
  have price := H.trans (mul_le_mul (mul_le_mul_of_nonneg_left (contraction f hf) l0)
    (contraction g hg) (Real.sqrt_nonneg _) (mul_nonneg l0 (FiveType.nrm_nonneg ..)))
  rw [pure_block_identity ν ν (coeff s) J (rowParityCoef (p:=p) (coeff s)) J (coefB (coeff s))
    (by norm_num : (0:ℝ)<1) f g hf hg,one_mul,reweight,abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg (sq_nonneg _)]
  have pd := mul_le_mul_of_nonneg_left price (mul_nonneg hr (sq_nonneg c))
  have nn := mul_nonneg hr (mul_nonneg (FiveType.nrm_nonneg (blockLaw ν) f) (FiveType.nrm_nonneg (blockLaw ν) g))
  change r*(c^2*_)≤(lead s+2/5)*r*_ * _
  change r*(c^2*|mForm (dR s) J (aR p s) J (bR s) (uf f) (wf f) (uf g) (wf g)|)≤_
  cases s <;> norm_num only [lead,c,Bool.false_eq_true,ite_false,ite_true] at pd ⊢ <;> linarith only [pd,nn]

theorem pure_of_frame (hp : cutoff≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p}
    (hb : Function.Injective b) (s : Bool) (frame : ScalarFrame p s)
    (f g : Flat p→ℝ) (hf : (blockLaw (sites hp W hb)).expect f=0) (hg : (blockLaw (sites hp W hb)).expect g=0) :
    let ν := sites hp W hb
    |bform ν ν (pureKernel ν ν (coeff s) J (rowParityCoef (p:=p) (coeff s)) J (coefB (coeff s))) f g|≤
      (lead s+2/5)*(√(p:ℝ))⁻¹*nrm (blockLaw ν) f*nrm (blockLaw ν) g := by
  exact pure_of_arms (by omega) (sites hp W hb) s frame (density hp W hb) (arm_energy hp h3 W hb)
    (feature_disjoint hp h3 W hb) f g hf hg

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer
