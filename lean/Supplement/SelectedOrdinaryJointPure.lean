module

public import Supplement.SelectedOrdinaryJointMaskedEnergy

/-! Contraction of the physical twelve-site star on the independent conditional site laws. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Joint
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
    c^2*mForm (OrdinaryLayer.dR s) J (aR p s) J (bR s) (fun i=>featU ν ((ws)^2) f i) (fun T=>featW ν ((wa T)^2) f T)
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
      unfold OrdinaryLayer.dR ws;ring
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

private theorem masked_ip (ν : I→FiniteLaw (ZMod p)) (Ω : Finset (ZMod p)) (f : Flat p→ℝ) (T : Finset I)
    (u : ZMod p→ℝ) (hu : (FiniteLaw.uniform (ZMod p)).expect u=0) (hs : ∀t,t∉Ω→u t=0) :
    ip (FiniteLaw.uniform (ZMod p)) u (featW ν (wa T^2) f T)=ip (FiniteLaw.uniform (ZMod p)) u (armCoord ν Ω f T) := by
  let μ := FiniteLaw.uniform (ZMod p)
  let a := (wa T*(√(p:ℝ))⁻¹)⁻¹*μ.expect (wStar ν T f)
  have pt (t : ZMod p) : u t*featW ν (wa T^2) f T t=u t*armCoord ν Ω f T t-a*u t := by
    by_cases yes : t∈Ω
    · simp only [featW,Real.sqrt_sq (wa_pos T).le,cen,armCoord,ite_eq_left yes,a,μ];ring
    · rw [hs t yes,zero_mul,zero_mul,mul_zero,sub_zero]
  unfold ip
  rw [show (fun t=>u t*featW ν (wa T^2) f T t)=(fun t=>u t*armCoord ν Ω f T t-a*u t) from funext pt,
    FiniteLaw.expect_sub,FiniteLaw.expect_const_mul,hu,mul_zero,sub_zero]

theorem masked_pure_base (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (s : Bool) (f g : Flat p→ℝ) (hf : (blockLaw (Base.sites hp W hb)).expect f=0) (hg : (blockLaw (Base.sites hp W hb)).expect g=0) :
    let ν := Base.sites hp W hb
    let r := (√(p:ℝ))⁻¹
    bform ν ν (pureKernel ν ν (coeff s) J (rowParityCoef (p:=p) (coeff s)) J (coefB (coeff s))) f g=
      r*c^2*form s (featU ν κ f) (armCoord ν (Mask.region b) f) (featU ν κ g) (armCoord ν (Mask.region b) g) := by
  intro ν r
  have supp (h : Flat p→ℝ) (i : I) (t : ZMod p) (no : t∉Mask.region b) : featU ν κ h i t=0 := by
    apply feature_zero
    exact ite_eq_right (fun m=>no (Mask.mem_region m))
  have mask (h k : Flat p→ℝ) (q : (blockLaw ν).expect h=0) (i : I) (T : Finset I) :=
    masked_ip ν (Mask.region b) k T (featU ν κ h i) (expect_featU ν κ q i) (supp h i)
  rw [pure_block_identity ν ν (coeff s) J (rowParityCoef (p:=p) (coeff s)) J (coefB (coeff s))
    (by norm_num : (0:ℝ)<1) f g hf hg,one_mul,reweight,←mul_assoc]
  congr 1
  unfold form mForm
  apply congrArg₂ (·+·)
  · apply congrArg₂ (·+·) rfl
    exact sum_congr rfl fun i _=>sum_congr rfl fun T _=>congrArg (_*·) (mask f g hf i T)
  · apply sum_congr rfl;intro j _
    apply sum_congr rfl;intro T _
    congr 1
    rw [ip_comm _ (featW ν (wa T^2) f T),mask g f hg j T,ip_comm]

theorem masked_pure (hp : cutoff≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (s : Bool) (f g : Flat p→ℝ) (hf : (blockLaw (sites hp W hb)).expect f=0) (hg : (blockLaw (sites hp W hb)).expect g=0) :
    let ν := sites hp W hb
    let r := (√(p:ℝ))⁻¹
    bform ν ν (pureKernel ν ν (coeff s) J (rowParityCoef (p:=p) (coeff s)) J (coefB (coeff s))) f g=
      r*c^2*form s (featU ν κ f) (armCoord ν (Mask.region b) f) (featU ν κ g) (armCoord ν (Mask.region b) g) := by

  exact masked_pure_base (small hp) W hb s f g hf hg

theorem energy_base (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (moving : Target.MovingRoot)
    {b : Flat p} (hb : Function.Injective b) (f : Flat p→ℝ) (hf : (blockLaw (Base.sites hp W hb)).expect f=0) :
    let ν := Base.sites hp W hb
    vectorNrm univ (featU ν κ f)^2+vectorNrm J (armCoord ν (Mask.region b) f)^2≤nrm (blockLaw ν) f^2 := by
  intro ν
  rw [vectorNrm_sq,vectorNrm_sq,←ip_self_eq]
  exact energy_one ν (Base.density hp W hb) (Mask.region b) (arm_bound_base hp h3 W moving hb) f hf

theorem energy (hp : cutoff≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (moving : Target.MovingRoot)
    {b : Flat p} (hb : Function.Injective b) (f : Flat p→ℝ) (hf : (blockLaw (sites hp W hb)).expect f=0) :
    let ν := sites hp W hb
    vectorNrm univ (featU ν κ f)^2+vectorNrm J (armCoord ν (Mask.region b) f)^2≤nrm (blockLaw ν) f^2 := by

  exact energy_base (small hp) h3 W moving hb f hf

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Joint
