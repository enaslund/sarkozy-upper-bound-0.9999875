module

public import Supplement.SelectedFoldLowEnergy

/-! The six-site matching star on the product of the physical pin laws. Only a charged singleton can meet a quadratic arm. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.MatchLow
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.JointRows
  Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss
open LayerFold (Flat)
open MatchTail (J)
variable {p : ℕ} [Fact p.Prime]

private theorem weighted_ip (a d : ℝ) (u v : ZMod p→ℝ) :
    ip (FiniteLaw.uniform (ZMod p)) (fun t=>a*u t) (fun t=>d*v t) =
    (a*d)*ip (FiniteLaw.uniform (ZMod p)) u v := by
  unfold ip
  rw [←FiniteLaw.expect_const_mul]
  exact FiniteLaw.expect_congr _ fun t=>by ring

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

def charged (i : I) : Prop := ∃s k,i=site s k

theorem absent : ∀i,¬charged i → ∀T∈J,(∏j∈T,matchSign i j)=0 ∧ (∏j∈T,matchSign j i)=0 := by
  unfold charged
  decide +kernel

theorem feature_zero (ν : I→FiniteLaw (ZMod p)) (v : ℝ) (f : Flat p→ℝ) (i : I) (t : ZMod p)
    (h : (ν i).weight t=0) : featU ν v f i t=0 := by
  unfold featU uStar FiniteLaw.expect
  rw [sum_eq_zero,mul_zero]
  intro x _
  by_cases q : x i=t
  · have z : (blockLaw ν).weight x=0 := by
      change (∏k,(ν k).weight (x k))=0
      exact prod_eq_zero (mem_univ i) (q ▸ h)
    rw [z,zero_mul]
  · simp [q]

theorem masked_pure (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    (f g : Flat p→ℝ) (hf : (blockLaw (sites hp W hb)).expect f=0) (hg : (blockLaw (sites hp W hb)).expect g=0) :
    let ν := sites hp W hb
    bform ν ν (pureKernel ν ν D J (rowParityCoef (p:=p) D) J (coefB D)) f g=
      (κ*(√(p:ℝ))⁻¹)*mForm D J (aR p) J bR (featU ν κ f) (armCoord ν (region b) f) (featU ν κ g) (armCoord ν (region b) g) := by
  classical
  intro ν
  have supp (h : Flat p→ℝ) (i : I) (yes : charged i) (t : ZMod p) (no : t∉region b) : featU ν κ h i t=0 := by
    obtain ⟨s,k,rfl⟩ := yes
    apply feature_zero
    apply ite_eq_right
    rw [same b hb s k]
    intro m
    cases s
    · exact no (mem_union_left _ m)
    · exact no (mem_union_right _ m)
  have V (h : Flat p→ℝ) (T : Finset I) :
      featW ν κ h T=fun t=>scale*featW ν (wa T^2) h T t := by
    funext t
    simp only [featW,κ,Real.sqrt_sq ws_pos.le,Real.sqrt_sq (wa_pos T).le,wa,mul_inv]
    have pp : (0:ℝ)<p := Nat.cast_pos.mpr (Fact.out:p.Prime).pos
    field_simp [ws_pos.ne',show scale≠0 by norm_num [scale],(Real.sqrt_pos.mpr pp).ne']
  have mask (h k : Flat p→ℝ) (q : (blockLaw ν).expect h=0) (i : I) (yes : charged i) (T : Finset I) :
      ip (FiniteLaw.uniform (ZMod p)) (featU ν κ h i) (featW ν κ k T)=
        scale*ip (FiniteLaw.uniform (ZMod p)) (featU ν κ h i) (armCoord ν (region b) k T) := by
    rw [V,←masked_ip ν (region b) k T (featU ν κ h i) (expect_featU ν κ q i) (supp h i yes)]
    have hh := weighted_ip 1 scale (featU ν κ h i) (featW ν (wa T^2) k T)
    simpa only [one_mul] using hh
  rw [pure_block_identity ν ν D J (rowParityCoef (p:=p) D) J (coefB D) (by norm_num [κ,ws] : 0<κ) f g hf hg]
  congr 1
  unfold mForm
  apply congrArg₂ (·+·)
  · apply congrArg₂ (·+·) rfl
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro T ht
    by_cases yes : charged i
    · rw [mask f g hf i yes T];unfold aR;ring
    · have e : (∏j∈T,D i j)=0 := by exact_mod_cast (absent i yes T ht).1
      simp only [aR,rowParityCoef,e,mul_zero,zero_mul]
  · apply sum_congr rfl;intro j _
    apply sum_congr rfl;intro T ht
    by_cases yes : charged j
    · rw [ip_comm _ (featW ν κ f T),mask g f hg j yes T,ip_comm _ (featU ν κ g j)];unfold bR;ring
    · have e : (∏i∈T,D i j)=0 := by exact_mod_cast (absent j yes T ht).2
      simp only [bR,coefB,e,mul_zero,zero_mul]

theorem pure (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (moving : Target.MovingRoot)
    {b : Flat p} (hb : Function.Injective b) (f g : Flat p→ℝ) (hf : (blockLaw (sites hp W hb)).expect f=0)
    (hg : (blockLaw (sites hp W hb)).expect g=0) :
    let ν := sites hp W hb
    |bform ν ν (pureKernel ν ν D J (rowParityCoef (p:=p) D) J (coefB D)) f g|≤
      (21/2)*(√(p:ℝ))⁻¹*nrm (blockLaw ν) f*nrm (blockLaw ν) g := by
  intro ν
  let r := (√(p:ℝ))⁻¹
  have hr : 0≤r := by positivity
  have N (h : Flat p→ℝ) (hc : (blockLaw ν).expect h=0) :
      √(vectorNrm univ (featU ν κ h)^2+vectorNrm J (armCoord ν (region b) h)^2) ≤ nrm (blockLaw ν) h := by
    apply Real.sqrt_le_sqrt
    simp only [vectorNrm_sq]
    exact energy_one ν (dens hp W hb) (region b) (arm_bound hp h3 W moving hb) h hc
  have h := scalar h3 (featU ν κ f) (featU ν κ g) (armCoord ν (region b) f) (armCoord ν (region b) g)
  have m := mul_le_mul (mul_le_mul_of_nonneg_left (N f hf) (by norm_num : (0:ℝ)≤262/100))
    (N g hg) (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (FiveType.nrm_nonneg _ _))
  rw [masked_pure hp W hb f g hf hg,abs_mul,abs_of_nonneg (mul_nonneg (by norm_num [κ,ws]) hr)]
  have H := mul_le_mul_of_nonneg_left (h.trans m) (mul_nonneg (by norm_num [κ,ws] : 0≤κ) hr)
  have nn := mul_nonneg hr (mul_nonneg (FiveType.nrm_nonneg (blockLaw ν) f) (FiveType.nrm_nonneg (blockLaw ν) g))
  dsimp only [κ,ws] at H
  change _≤21/2*r*nrm (blockLaw ν) f*nrm (blockLaw ν) g
  linarith only [H,nn]

end Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.MatchLow
