module

public import Supplement.SelectedMiddleL20TiltLinearRow
public import Supplement.SelectedMiddleCoherentFibre

/-! Exact distinct-pair character moments. A star containing both free
marks has order p⁻¹ away from the fixed four marks. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.PositiveRoots Sarkozy.SpectralC.TwoLabel Sarkozy.Labellings
open Sarkozy.Recentering Sarkozy.SpectralD CoreFibre PairTransform
variable {p : ℕ} [Fact p.Prime]

abbrev Mode := Bool×Bool

def twoMode (S : Finset (Fin 2)) : Mode := (decide (0∈S),decide (1∈S))
def fourMode (side : Bool) (S : Finset (Fin 4)) : Mode :=
  if side then (decide (2∈S),decide (3∈S)) else (decide (0∈S),decide (1∈S))

noncomputable def factors (m : Mode) (a : ZMod p×ZMod p) (z : ZMod p) : ℝ :=
  (if m.1 then chi (z-a.1) else 1)*(if m.2 then chi (z-a.2) else 1)

theorem factors_abs (m : Mode) (a : ZMod p×ZMod p) (z : ZMod p) : |factors m a z| ≤ 1 := by
  obtain ⟨u,v⟩ := m
  cases u <;> cases v <;> simp only [factors,ite_true,ite_false,Bool.false_eq_true,one_mul,mul_one,abs_one,le_refl]
  · exact abs_chi_le_one _
  · exact abs_chi_le_one _
  · rw [abs_mul]; exact (mul_le_mul (abs_chi_le_one _) (abs_chi_le_one _) (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1)

theorem two_factors (S : Finset (Fin 2)) (s : ZMod p×ZMod p) (z : ZMod p) :
    StarMatrix.psi S z ![s.1,s.2]=factors (twoMode S) s z := by
  unfold StarMatrix.psi
  rw [←prod_ite_mem_eq,Fin.prod_univ_two]
  simp only [factors,twoMode,decide_eq_true_eq]
  rfl

theorem four_factors (side : Bool) (S : Finset (Fin 4)) (a s : ZMod p×ZMod p) (z : ZMod p) :
    StarMatrix.psi S z (fill side a s)=factors (fourMode side S) a z*factors (fourMode (!side) S) s z := by
  unfold StarMatrix.psi
  rw [←prod_ite_mem_eq,Fin.prod_univ_four]
  let slot (i : Fin 4) (v : ZMod p) : ℝ := if i∈S then chi (z-v) else 1
  cases side
  · simp only [fourMode,factors,Bool.false_eq_true,ite_false,Bool.not_false,ite_true,decide_eq_true_eq]
    change slot 0 a.1*slot 1 a.2*slot 2 s.1*slot 3 s.2 = (slot 0 a.1*slot 1 a.2)*(slot 2 s.1*slot 3 s.2)
    ring
  · simp only [fourMode,factors,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,decide_eq_true_eq]
    change slot 0 s.1*slot 1 s.2*slot 2 a.1*slot 3 a.2 = (slot 2 a.1*slot 3 a.2)*(slot 0 s.1*slot 1 s.2)
    ring

noncomputable def rad (p : ℕ) := (Real.sqrt (p:ℝ))⁻¹
theorem rad_pos : 0 < rad p := by unfold rad; exact inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos))
omit [Fact p.Prime] in
theorem rad_sq : (p:ℝ)⁻¹=rad p^2 := by unfold rad; rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
omit [Fact p.Prime] in
theorem rad_small (hp : 2^45 ≤ p) : rad p ≤ 1/5000000 := by
  have h : (5000000:ℝ) ≤ Real.sqrt p := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by exact_mod_cast (show 5000000^2 ≤ p by omega))
  exact (inv_anti₀ (by norm_num) h).trans_eq (by norm_num)
theorem rad_sqrt : Real.sqrt p*rad p=1 := by unfold rad; apply mul_inv_cancel₀; exact ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos))

variable [Nonempty (PairT (ZMod p))]
noncomputable def privateMoment (m : Mode) (C : CoreT (ZMod p)) (z : ZMod p) :=
  pairLaw.expect (fun s => Rk C s*factors m s.val z)

theorem private_abs (hp : 2^45 ≤ p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (m : Mode) (C : CoreT (ZMod p)) (z : ZMod p) : |privateMoment m C z| ≤ 101/100 := by
  have R (s : PairT (ZMod p)) := CoherentFrame.Rk_nonneg_actual h3 C s
  apply (pairLaw.abs_expect_le _).trans
  have A := pairLaw.expect_mono (fun s => show |Rk C s*factors m s.val z| ≤ Rk C s by
    rw [abs_mul,abs_of_nonneg (R s)]
    exact mul_le_of_le_one_right (R s) (factors_abs ..))
  have B := rowMass_abs (by omega : 2^30 ≤ p) h3 w C
  change |rmass C| ≤ 1+23*rad p at B
  exact A.trans ((le_abs_self (rmass C)).trans (B.trans (by linarith only [rad_small hp])))

theorem private_single (h3 : p%4=3) (right : Bool) (C : CoreT (ZMod p)) (z : ZMod p) :
    privateMoment (!right,right) C z =
      ((Kbar C.val-16*(p:ℝ)⁻¹)/(1-(p:ℝ)⁻¹))*firstMoment (fun u => Kz u C.val) z := by
  let k := fun u => Kz u C.val
  let f := fun u => k u*chi (z-u)
  have sq (u : ZMod p) : k u^2=16*k u := by
    rcases Kz_dichotomy (JointRows.PaleyGauss.chi_neg_one h3) C.property u with h|h <;> norm_num [k,h.2]
  have d (u : ZMod p) : f u*k u=16*f u := by dsimp only [f]; nlinarith only [congrArg (fun x : ℝ => x*chi (z-u)) (sq u)]
  have F (a : PairT (ZMod p)) : Rk C a*factors (!right,right) a.val z =
      (if right then k a.val.1*f a.val.2 else f a.val.1*k a.val.2) := by cases right <;> simp [Rk,factors,k,f] <;> ring
  unfold privateMoment
  simp only [F]
  have p1 : (1:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have p0 : (p:ℝ)≠0 := by linarith
  have hp1 : (p:ℝ)-1≠0 := by linarith
  have d' (u : ZMod p) : k u*f u=16*f u := by rw [mul_comm,d]
  have E : Kbar C.val = (∑ u,k u)/p := by rw [Kbar,ZMod.card]
  have G : firstMoment k z=(∑ u,f u)/p := by rw [firstMoment,fieldLaw,FiniteLaw.expect_uniform,ZMod.card]
  rw [E,G]
  cases right
  · change pairLaw.expect (fun a : PairT (ZMod p) => f a.val.1*k a.val.2)=_
    rw [pairLaw_expect (fun a => f a.1*k a.2)]
    simp only [d,←mul_sum,←sum_mul,ZMod.card]
    field_simp
  · change pairLaw.expect (fun a : PairT (ZMod p) => k a.val.1*f a.val.2)=_
    rw [pairLaw_expect (fun a => k a.1*f a.2)]
    simp only [d',←mul_sum,←sum_mul,ZMod.card]
    field_simp

theorem private_double (C : CoreT (ZMod p)) (z : ZMod p) :
    privateMoment (true,true) C z=feature (fun u => Kz u C.val) z := by
  rw [←product_feature]
  unfold privateMoment recAdj
  apply pairLaw.expect_congr; intro a
  change _ * (chi _*chi _)= (chi _*chi _)*_
  rw [mul_comm]; rfl

def strength (m : Mode) : ℕ := (if m.1 then 1 else 0)+(if m.2 then 1 else 0)

noncomputable def privatePrice (m : Mode) (p : ℕ) : ℝ :=
  if strength m=2 then 1100*rad p^2 else 33*rad p

theorem private_off (hp : 2^45 ≤ p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (m : Mode)
    (hm : 0<strength m) (C : CoreT (ZMod p)) (z : ZMod p) (hz : z∉univ.image C.val) :
    |privateMoment m C z| ≤ privatePrice m p := by
  let r := rad p
  let k := fun u => Kz u C.val
  have rs : r ≤ 1/5000000 := rad_small hp
  have r0 : 0<r := rad_pos
  have q : (p:ℝ)⁻¹=r^2 := rad_sq
  have Q : r^2 ≤ r := by nlinarith only [mul_nonneg r0.le (show 0 ≤ 1-r by linarith only [rs])]
  have hK := (abs_le.mp (Kbar_dev (by rw [ZMod.ringChar_zmod_n]; omega) w C.property.1)).2
  have e : etaL (ZMod p)=2*r^2+11*r := by
    simp only [etaL,ZMod.card,div_eq_mul_inv,q]; rfl
  change Kbar C.val-1 ≤ etaL (ZMod p) at hK
  rw [e] at hK
  have M : (fieldLaw p).expect k=Kbar C.val := by rw [fieldLaw,FiniteLaw.expect_uniform,Kbar,ZMod.card]
  have k0 (u : ZMod p) : 0 ≤ k u := Kz_nonneg (JointRows.PaleyGauss.chi_neg_one h3) C.property u
  have k16 (u : ZMod p) : k u ≤ 16 := Kz_le (JointRows.PaleyGauss.chi_neg_one h3) C.property u
  have K0 : 0 ≤ Kbar C.val := by rw [←M]; exact (fieldLaw p).expect_nonneg k0
  have K1 : Kbar C.val ≤ 1+13*r := by linarith only [hK,Q]
  have D : 0<1-r^2 := by linarith only [Q,rs]
  have first : |firstMoment k z| ≤ 32*r := core_first_off w h3 C z hz
  have singles (right : Bool) : |privateMoment (!right,right) C z| ≤ 33*r := by
    rw [private_single h3,abs_mul,abs_div,q,abs_of_pos D]
    have n : |Kbar C.val-16*r^2| ≤ (33/32)*(1-r^2) := by rw [abs_le]; constructor <;> linarith only [Q,rs,K0,K1,sq_nonneg r]
    have replace := mul_le_mul ((div_le_iff₀ D).mpr n) first (abs_nonneg _) (by norm_num)
    exact replace.trans_eq (by ring)
  obtain ⟨u,v⟩ := m
  cases u <;> cases v
  · contradiction
  · exact singles true
  · exact singles false
  · rw [private_double]
    have H := second_bounds k0 k16 z
    have HB : secondMoment k z ≤ 17 := H.2.trans (by rw [M]; linarith only [K1,rs])
    have B := feature_abs z first H.1 HB
    rw [q] at B
    change _ ≤ 1100*r^2
    apply B.trans; rw [div_le_iff₀ D]
    have X := mul_nonneg (sq_nonneg r) (show 0 ≤ 1/100-r^2 by linarith only [Q,rs])
    nlinarith only [X,sq_nonneg r]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent
