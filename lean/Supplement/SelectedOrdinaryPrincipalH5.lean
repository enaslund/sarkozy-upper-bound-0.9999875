module

public import Supplement.SelectedOrdinaryPrincipalData
public import Supplement.SelectedOrdinaryMarginalFibres

/-! One- and two-leaf support traces have moving rank at most five. Their
conditional H5 quadratic error costs at most 2,833 times the squared absolute
coefficient mass, before the extra inverse square root. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Principal
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.ExtractionK Sarkozy.JointRows Sarkozy.Labellings Sarkozy.Target Sarkozy.SecondOrder
variable {p : ℕ} [Fact p.Prime]

noncomputable abbrev normalization (b : Flat p) (j : I) : ℝ := (p:ℝ)/(16*(A b j).card)

theorem normalized (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) (j : I) :
    |normalization b j-1|≤11*(√(p:ℝ))⁻¹ := by
  let n : ℝ := (A b j).card
  let R := √(p:ℝ)
  have n0 : 0<n := Nat.cast_pos.mpr (Base.positive hp W hb j).card_pos
  have R0 : 0<R := (by norm_num : (0:ℝ)<10^7).trans_le (Base.sqrt_floor hp)
  have big := mul_le_mul_of_nonneg_right (Base.sqrt_floor hp) R0.le
  have old := old_counts W hb j
  change |16*n-p|≤10*R+199 at old
  have sz := Base.size hp W hb j
  change (p:ℝ)≤κ*n at sz
  have sq : R*R=(p:ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have u := mul_le_mul_of_nonneg_right old R0.le
  change |(p:ℝ)/(16*n)-1|≤11*R⁻¹
  rw [div_sub_one (by positivity : (16*n)≠0),abs_div,abs_of_pos (by positivity : 0<16*n),abs_sub_comm,
    div_le_iff₀ (by positivity : 0<16*n),←div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ R0]
  norm_num only [κ,c] at sz
  nlinarith only [sz,sq,big,u]

theorem rank_error {ι : Type*} [Fintype ι] (a : ι→ℝ) (s : ι→ℕ) (size : ∀i,2≤ s i ∧ s i≤5)
    {r : ℝ} (r0 : 0≤r) (r1 : r≤1/10^7) : pivE r 4 a s≤2833*(pivL a)^2 := by
  have ga (i : ι) : (Sarkozy.Target.gam (s i):ℝ)≤4 := by
    exact_mod_cast (show Sarkozy.Target.gam (s i)≤4 by unfold Sarkozy.Target.gam;have h:=size i;omega)
  have sn (i : ι) : (s i:ℝ)≤5 := by exact_mod_cast (size i).2
  have L0 := pivL_nonneg a
  have U : pivU a s≤4*pivL a := by
    unfold pivU pivL;rw [mul_comm (4:ℝ),sum_mul]
    exact sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (ga i) (abs_nonneg _))
  have V : pivV a s≤16*pivL a := by
    unfold pivV pivL;rw [mul_comm (16:ℝ),sum_mul]
    apply sum_le_sum;intro i _
    rw [mul_assoc]
    have ht := mul_le_mul (show (s i:ℝ)-1≤4 by linarith only [sn i]) (ga i) (Nat.cast_nonneg _) (by norm_num)
    exact mul_le_mul_of_nonneg_left (by linarith only [ht]) (abs_nonneg _)
  have W : pivW a s≤5*pivL a := by
    unfold pivW pivL;rw [mul_comm (5:ℝ),sum_mul]
    exact sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (sn i) (abs_nonneg _))
  have X : pivX a s≤25*pivL a := by
    unfold pivX pivL;rw [mul_comm (25:ℝ),sum_mul]
    exact sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (Nat.cast_nonneg _) (sn i) 2).trans_eq (by norm_num)) (abs_nonneg _))
  have E := mul_le_mul U V (pivV_nonneg a (fun i=>by have h:=size i;omega)) (by positivity)
  have U2 := pow_le_pow_left₀ (pivU_nonneg ..) U 2
  have F := mul_le_mul W X (pivX_nonneg ..) (by positivity)
  have W2 := pow_le_pow_left₀ (pivW_nonneg ..) W 2
  have tail : 2*pivW a s*pivX a s+2*(pivW a s)^2≤300*(pivL a)^2 := by nlinarith only [F,W2]
  have fin := (mul_le_mul_of_nonneg_left tail r0).trans (mul_le_mul_of_nonneg_right r1 (by positivity))
  unfold pivE
  norm_num only [Nat.cast_ofNat]
  nlinarith only [E,U2,fin,sq_nonneg (pivL a)]

theorem priced {ι : Type*} [Fintype ι] (a : ι→ℝ) (s : ι→ℕ) (sizes : ∀k,2 ≤ s k ∧ s k≤5)
    {r v : ℝ} (r0 : 0≤r) (r1 : r≤1/10^7) (vol : v≤1+11*r) :
    v*(r^2*pivA a+r^3*pivE r 4 a s)≤(1+11*r)*r^2*((∑k,a k^2)+2833*r*(pivL a)^2) := by
  have qa : 0≤∑k,a k^2 := sum_nonneg fun _ _=>sq_nonneg _
  have ex := rank_error a s sizes r0 r1
  have posE := pivE_nonneg (s:=s) r0 4 a (fun k=>by have h:=sizes k;omega)
  have e : r^2*(∑k,a k^2)+r^3*pivE r 4 a s≤r^2*((∑k,a k^2)+2833*r*(pivL a)^2) := by
    nlinarith only [mul_le_mul_of_nonneg_left ex (pow_nonneg r0 3)]
  have nn : 0≤r^2*(∑k,a k^2)+r^3*pivE r 4 a s := by positivity
  exact (mul_le_mul vol e nn (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 400000 in
theorem h5 {ι : Type*} [Fintype ι] [DecidableEq ι] (hp : 10^14≤p) (W : WeilBound (ZMod p))
    (moving : MovingRoot) {b : Flat p} (hb : Function.Injective b) (i : I)
    (R : ι→Finset (ZMod p)) (inj : Function.Injective R) (sizes : ∀k,2≤(R k).card ∧ (R k).card≤5) (a : ι→ℝ) :
    let r := (√(p:ℝ))⁻¹
    (Base.sites hp W hb i).expect (fun x=>(∑k,a k*tau p (R k) x)^2)≤
      (1+11*r)*r^2*((∑k,a k^2)+2833*r*(pivL a)^2) := by
  classical
  intro r
  have r0 : 0≤r := by positivity
  have γ := (abs_le.mp (normalized hp W hb i)).2
  have odd : p≠2 := by omega
  have q := fibre_second_moment (p:=p) (κ:=Fin 4) (ι:=ι) moving odd (Trace.root hb i) (Trace.root_inj hb i)
    (fun k=>(Trace.orient hb i k:ZMod p)) (M b) R inj (fun k=>(sizes k).1) a (A b i)
    (by ext z : 1;rw [Trace.cell_cond hb i];simp only [mem_filter]) (Base.positive hp W hb i)
  simp only [Fintype.card_fin,one_div] at q
  have n : (p:ℝ)/(2:ℝ)^4/(A b i).card=normalization b i := by unfold normalization;rw [show (2:ℝ)^4=16 by norm_num];ring
  rw [n] at q
  change (Coll.unifOn (A b i) (Base.positive hp W hb i)).expect _ ≤ _
  rw [PinCoordinate.expect_unifOn,div_eq_inv_mul]
  exact q.trans (priced a (fun k=>(R k).card) sizes r0 (Base.rate hp) (show normalization b i≤1+11*r by change normalization b i-1≤11*r at γ;linarith only [γ]))

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Principal
