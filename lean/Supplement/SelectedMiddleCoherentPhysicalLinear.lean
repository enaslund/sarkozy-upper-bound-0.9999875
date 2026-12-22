module

public import Supplement.SelectedMiddleCoherentLinear

/-! Compression of the 39-term linear kernel to the actual chamber half.
Both copies of the conditioning indicator are accounted for. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.Labellings
open Protected.PrivatePin (fullLaw)
variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem physical_one (hp : 2^45 ≤ p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (h6 : 6 ≤ Fintype.card (ZMod p)) (f : Full p→ℝ) :
    |kernelForm (halfLaw h6) (halfLaw h6) linearK f (fun _ => 1)| ≤ (10*rad p)*nrm (halfLaw h6) f := by
  let μ := fullLaw p
  let ν := halfLaw (F:=ZMod p) h6
  let P := prob μ Avoid
  let F := Conditioning.lift Avoid f
  let B (x : Full p) : ℝ := if Avoid x then 0 else 1
  let r := rad p
  have rs : r ≤ 1/5000000 := rad_small hp
  have r0 : 0<r := rad_pos
  have Q : r^2 ≤ r/5000000 := by nlinarith only [mul_le_mul_of_nonneg_left rs r0.le]
  have PP : 1-9*r^2 ≤ P := by simpa only [rad_sq] using avoid_floor (show 2^30 ≤ p by omega) (p:=p)
  have hP : 999/1000 ≤ P := by linarith only [PP,rs,Q]
  have D : 0<P := hP_pos h6
  have N : nrm μ B ≤ 3*r := by
    apply (abs_le_of_sq_le_sq' _ (by positivity)).2
    rw [show nrm μ B^2=1-P from Conditioning.bad_norm μ Avoid]
    nlinarith only [PP]
  have split : Conditioning.lift Avoid (fun _ : Full p => 1)=(fun _ => 1)-B := by
    funext x; dsimp [Conditioning.lift,B]; split <;> norm_num
  have one := supported_one hp h3 w F (fun x hx => by simp [F,Conditioning.lift,hx])
  have rem := (independent_full hp h3 w F B).trans (mul_le_mul_of_nonneg_left N (mul_nonneg (by positivity) (nrm_nonneg _ _)))
  rw [show kernelForm ν ν linearK f (fun _ => 1)=_ from Conditioning.form μ Avoid (hP_pos h6) linearK f (fun _ => 1),split,map_sub,abs_div,abs_of_nonneg (sq_nonneg (prob μ Avoid))]
  apply (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add one rem)) (sq_nonneg _)).trans
  change (9*r*nrm μ F+12000*r*nrm μ F*(3*r))/P^2 ≤ 10*r*nrm ν f
  have coeff : (9*r+36000*r^2)/P^2 ≤ 10*r := by
    rw [div_le_iff₀ (sq_pos_of_pos D)]
    have H := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 999/1000) hP 2) (show 0 ≤ 10*r by positivity)
    nlinarith only [H,Q,r0.le]
  calc _ = ((9*r+36000*r^2)/P^2)*nrm μ F := by ring
       _ ≤ _ := mul_le_mul coeff (Conditioning.lift_norm μ Avoid (hP_pos h6) f) (nrm_nonneg _ _) (by positivity)

theorem physical_full (hp : 2^45 ≤ p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (h6 : 6 ≤ Fintype.card (ZMod p)) (f : Full p→ℝ) :
    |kernelForm (halfLaw h6) (halfLaw h6) linearK f f| ≤ (12100*rad p)*nrm (halfLaw h6) f^2 := by
  let P := prob (fullLaw p) Avoid
  have r0 : 0<rad p := rad_pos
  have rs := rad_small hp
  have Q : rad p^2 ≤ rad p := by nlinarith only [mul_nonneg r0.le (show 0 ≤ 1-rad p by linarith only [rs])]
  have PP : 1-9*rad p^2 ≤ P := by simpa only [rad_sq] using avoid_floor (show 2^30 ≤ p by omega) (p:=p)
  have hP : 999/1000 ≤ P := by linarith only [PP,rs,Q]
  have C := condLaw_abs (fullLaw p) Avoid (hP_pos h6) linearK (c:=12000*rad p)
    (fun v => by simpa only [pow_two,mul_assoc] using independent_full hp h3 w v v) f
  apply C.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  change (12000*rad p)/P ≤ 12100*rad p
  rw [div_le_iff₀ (show 0<P from hP_pos h6)]
  nlinarith only [mul_le_mul_of_nonneg_left hP r0.le,r0.le]

/-- Polarization for a symmetric finite-law kernel, including vectors of seminorm zero. -/
theorem bilinear {X : Type*} [Fintype X] (μ : FiniteLaw X) (K : X→X→ℝ) (hs : ∀ x y,K x y=K y x) {c : ℝ}
    (diag : ∀ f,|kernelForm μ μ K f f| ≤ c*nrm μ f^2) (f g : X→ℝ) :
    |kernelForm μ μ K f g| ≤ c*nrm μ f*nrm μ g := by
  let B := kernelForm μ μ K
  let a := nrm μ g
  let b := nrm μ f
  have sym := kernelForm_symm μ K (fun x y => hs y x)
  have ez (F G : X→ℝ) (e : nrm μ F=0) : B F G=0 := by
    have h := abs_ip_le μ F (recOp μ K G)
    rw [e,zero_mul] at h
    change kernelForm μ μ K F G=0
    rw [kernelForm_apply]
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  change |kernelForm μ μ K f g| ≤ c*b*a
  by_cases hb : b=0
  · rw [show kernelForm μ μ K f g=0 from ez f g hb,hb,mul_zero,zero_mul,abs_zero]
  by_cases ha : a=0
  · rw [sym f g,show kernelForm μ μ K g f=0 from ez g f ha,ha,mul_zero,abs_zero]
  let v (t : ℝ) : X→ℝ := a • f+t • g
  have form (t : ℝ) : B (v t) (v t)=a^2*B f f+2*a*t*B f g+t^2*B g g := by
    simp only [v,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    rw [show B g f=B f g from sym g f]; ring
  have nn : nrm μ (v b)^2+nrm μ (v (-b))^2=4*a^2*b^2 := by
    rw [nrm_sq_expect,nrm_sq_expect,←FiniteLaw.expect_add]
    have e (x : X) : v b x^2+v (-b) x^2=(2*a^2)*f x^2+(2*b^2)*g x^2 := by dsimp [v]; ring
    simp only [e,FiniteLaw.expect_add,FiniteLaw.expect_const_mul,←nrm_sq_expect]
    change 2*a^2*b^2+2*b^2*a^2=4*a^2*b^2
    ring
  have u := abs_le.mp (diag (v b))
  have t := abs_le.mp (diag (v (-b)))
  change -_ ≤ B _ _ ∧ B _ _ ≤ _ at u t
  rw [form] at u t
  have pos : 0<a*b := mul_pos ((nrm_nonneg μ g).lt_of_ne (Ne.symm ha)) ((nrm_nonneg μ f).lt_of_ne (Ne.symm hb))
  change |B f g| ≤ c*b*a
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left (a:=a*b) _ pos
    nlinarith only [u.1,t.2,congrArg (fun z : ℝ => c*z) nn]
  · apply le_of_mul_le_mul_left (a:=a*b) _ pos
    nlinarith only [u.2,t.1,congrArg (fun z : ℝ => c*z) nn]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent
