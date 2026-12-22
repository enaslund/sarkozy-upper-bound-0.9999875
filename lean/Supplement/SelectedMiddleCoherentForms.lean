module

public import Supplement.SelectedMiddleCoherentNumerator

/-! The actual normalized coherent operator has a constant-to-centered
row of norm at most 29/√p and centered upper quadratic form at most 1/100. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.Labellings
open Sarkozy.PartV Sarkozy.PartV.CoherentDictionary
open Completions.Midpoint (amplitude)
variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
theorem numerator_abs (μ : FiniteLaw (Full p)) (f g : Full p→ℝ) {a b c : ℝ}
    (A : |kernelForm μ μ K0 f g| ≤ a) (B : |kernelForm μ μ linearK f g| ≤ b)
    (C : |kernelForm μ μ remainderK f g| ≤ c) :
    |kernelForm μ μ num f g| ≤ mainMass*a+(2*t)*b+c := by
  rw [numerator_form]
  apply ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ mainMass by norm_num [mainMass,eta,t,sigma]),
    abs_of_nonneg (show 0 ≤ 2*t by norm_num [t])]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left A (by norm_num [mainMass,eta,t,sigma]))
    (mul_le_mul_of_nonneg_left B (by norm_num [t]))) C

noncomputable def normalizedK (h6 : 6 ≤ Fintype.card (ZMod p)) (x y : Full p) := num x y/M h6

theorem mixed (hp : 2^45 ≤ p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno) (four : Target.FourCycle)
    (h6 : 6 ≤ Fintype.card (ZMod p)) (f : Full p→ℝ) (hf : (halfLaw h6).expect f=0) :
    |kernelForm (halfLaw h6) (halfLaw h6) (normalizedK h6) f (fun _ => 1)| ≤ (29*rad p)*nrm (halfLaw h6) f := by
  let μ := halfLaw (F:=ZMod p) h6
  let Z := Z0 (F:=ZMod p) h6
  let r := rad p
  let n := nrm μ f
  have n0 : 0 ≤ n := nrm_nonneg .. 
  have r0 : 0<r := rad_pos
  have rs : r ≤ 1/5000000 := rad_small hp
  have Wl := weilBound_of_target w p (by omega)
  have hm := mass_lower hp h3 Wl ao four h6
  have hZ := old_mass hp h3 Wl ao h6
  have Zp : 0<Z := lt_of_lt_of_le (by norm_num : (0:ℝ)<999/1000) hZ.1
  have Mp : 0<M (p:=p) h6 := lt_of_lt_of_le (by norm_num : (0:ℝ)<148/100) hm
  have coef : (amplitude (1/5000000:ℝ)/(1-23*(1/5000000))) ≤ 9/2 := by norm_num [amplitude]
  have A := Positive.old_one (show 2^30 ≤ p by omega) h3 w ao h6 rs (by norm_num) Zp f hf
  have Ap : |kernelForm μ μ K0 f (fun _ => 1)| ≤ ((11/10)*(r*(9/2)))*n := by
    apply A.trans; apply mul_le_mul_of_nonneg_right _ n0
    apply mul_le_mul hZ.2 (mul_le_mul_of_nonneg_left coef r0.le) (by norm_num [amplitude]; positivity) (by norm_num)
  have B := physical_one hp h3 Wl h6 f
  have C := remainder hp h3 Wl four h6 f (fun _ => 1)
  rw [nrm_one,mul_one,rad_sq] at C
  have E := numerator_abs μ f (fun _ => 1) Ap B C
  have Q : r^2 ≤ r/5000000 := by nlinarith only [mul_le_mul_of_nonneg_left rs r0.le]
  have gate : mainMass*((11/10)*(r*(9/2)))+2*t*(10*r)+140000*r^2 ≤ (29*r)*M (p:=p) h6 := by
    have low := mul_le_mul_of_nonneg_left hm (show 0 ≤ 29*r by positivity)
    norm_num [mainMass,eta,t,sigma] at low ⊢
    linarith only [low,Q,r0.le]
  unfold normalizedK
  rw [Layer.kernelForm_div_const,abs_div,abs_of_pos Mp,div_le_iff₀ Mp]
  apply E.trans
  change mainMass*(_*n)+2*t*((10*r)*n)+(140000*r^2)*n ≤ (29*r*n)*M (p:=p) h6
  linarith only [mul_le_mul_of_nonneg_right gate n0]

theorem centered (hp : 2^45 ≤ p) (h3 : p%4=3) (w : Target.Weil) (ao : Target.AhlgrenOno) (four : Target.FourCycle)
    (h6 : 6 ≤ Fintype.card (ZMod p)) (f : Full p→ℝ) (hf : (halfLaw h6).expect f=0) :
    kernelForm (halfLaw h6) (halfLaw h6) (normalizedK h6) f f ≤ (1/100)*nrm (halfLaw h6) f^2 := by
  let μ := halfLaw (F:=ZMod p) h6
  let r := rad p
  let n := nrm μ f
  have r0 : 0<r := rad_pos
  have rs : r ≤ 1/5000000 := rad_small hp
  have Wl := weilBound_of_target w p (by omega)
  have hm := mass_lower hp h3 Wl ao four h6
  have Mp : 0<M (p:=p) h6 := lt_of_lt_of_le (by norm_num : (0:ℝ)<148/100) hm
  have A := Positive.old_centered (show 2^30 ≤ p by omega) h3 w ao four h6 f hf
  have B := physical_full hp h3 Wl h6 f
  have C := remainder hp h3 Wl four h6 f f
  rw [rad_sq,mul_assoc,←sq] at C
  have E := numerator_abs μ f f A B C
  have Q : r^2 ≤ r/5000000 := by nlinarith only [mul_le_mul_of_nonneg_left rs r0.le]
  have gate : mainMass*(17*r)+2*t*(12100*r)+140000*r^2 ≤ (1/100)*M (p:=p) h6 := by
    norm_num [mainMass,eta,t,sigma]
    linarith only [hm,Q,rs]
  unfold normalizedK
  rw [Layer.kernelForm_div_const,div_le_iff₀ Mp]
  apply ((le_abs_self _).trans E).trans
  change mainMass*((17*r)*n^2)+2*t*((12100*r)*n^2)+(140000*r^2)*n^2 ≤ ((1/100)*n^2)*M (p:=p) h6
  linarith only [mul_le_mul_of_nonneg_right gate (sq_nonneg n)]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent
